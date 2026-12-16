import ShellAnalysis.Paper2Edges
import ShellAnalysis.Paper2Average
import ShellAnalysis.Paper2OffDiag
import ShellAnalysis.Paper2DivisorLimit

/-! # Paper 2 §3.1. One heavy modulus for all three estimates

For any dense set A of distinct products, this argument selects
representatives and a single q₀ ∈ B. No small tripling hypothesis is
needed until §3.2. The selection here is uniform in the two factor sets.
-/
noncomputable section
namespace ShellAnalysis.Paper2
open Finset Real Filter

/-- This is the unnormalized moment used in collision_from_lifts. -/
def gcdSum (S : Finset ℕ) (l : ℝ) (q : ℕ) : ℝ :=
  ∑ p ∈ S ×ˢ S, (Nat.gcd q (gapNat p):ℝ)^l

/-- Ordered pairs in the same residue class, including the diagonal. -/
def residueCount (S : Finset ℕ) (q : ℕ) : ℝ :=
  ((S ×ˢ S).filter fun p => p.1 % q = p.2 % q).card

theorem residueCount_eq (S : Finset ℕ) (q : ℕ) :
    residueCount S q = ∑ p ∈ S ×ˢ S, if q ∣ gapNat p then (1:ℝ) else 0 := by
  have hi (p : ℕ × ℕ) : q ∣ gapNat p ↔ p.1 % q = p.2 % q := by
    change q ∣ (p.1-p.2)+(p.2-p.1) ↔ p.1 ≡ p.2 [MOD q]
    rcases le_total p.1 p.2 with h|h
    · rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.modEq_iff_dvd' h]
    · rw [Nat.sub_eq_zero_of_le h, add_zero, ← Nat.modEq_iff_dvd' h]
      exact ⟨Nat.ModEq.symm, Nat.ModEq.symm⟩
  simp only [hi, ← sum_filter, sum_const, nsmul_eq_mul, mul_one, residueCount]

variable {A B C S : Finset ℕ} {M N H R l : ℝ}

theorem gcdSum_total (hn : 0 < N) (hb : (B.card:ℝ) = N) (hr : 1 ≤ R)
    (hS : ∀ x ∈ S, (x:ℝ) ≤ M)
    (hd : ∀ q ∈ B, (q:ℝ)^l ≤ S.card)
    (htau : ∀ t : ℕ, 0 < t → (t:ℝ) ≤ M → (t.divisors.card:ℝ) ≤ R)
    (hmul : ∀ d : ℕ, 1 ≤ d → (d:ℝ) ≤ M →
      ((B.filter fun b => d ∣ b).card:ℝ) ≤ N*R*(d:ℝ)^(-l)) :
    ∑ q ∈ B, gcdSum S l q ≤ 2*N*R^2 * (S.card:ℝ)^2 := by
  have hr0 := zero_lt_one.trans_le hr
  have hdiag : (∑ q ∈ B, (Nat.gcd q 0:ℝ)^l) ≤ N*S.card := by
    simp only [Nat.gcd_zero_right]
    exact (sum_le_sum hd).trans (by rw [sum_const, nsmul_eq_mul, hb])
  have h := pair_total_le B S (fun q t => (Nat.gcd q t:ℝ)^l) hS
    (by positivity : 0 ≤ N*R*R) hdiag
    (fun t ht hm => gcd_offdiag ht hm (htau t ht hm) (by positivity) hmul)
  apply h.trans
  have hr2 := one_le_pow₀ hr (n := 2)
  linarith only [mul_le_mul_of_nonneg_left hr2 (show 0 ≤ N*(S.card:ℝ)^2 by positivity)]

theorem residue_total (hb : (B.card:ℝ) = N) (hr : 1 ≤ R)
    (hB : ∀ x ∈ B, 1 ≤ x ∧ (x:ℝ) ≤ M)
    (htau : ∀ t : ℕ, 0 < t → (t:ℝ) ≤ M → (t.divisors.card:ℝ) ≤ R) :
    ∑ q ∈ B, residueCount B q ≤ 2*N*R^2 * N := by
  have hdiag : (∑ q ∈ B, if q ∣ 0 then (1:ℝ) else 0) ≤ N := by simp [hb]
  have h := pair_total_le B B (fun q t => if q ∣ t then (1:ℝ) else 0)
    (fun x hx => (hB x hx).2) (zero_le_one.trans hr) hdiag
    (fun t ht hm => div_offdiag (fun x hx => (hB x hx).1) ht (htau t ht hm))
  simp only [residueCount_eq]
  apply h.trans
  rw [hb]
  have h1 := mul_le_mul_of_nonneg_left hr (sq_nonneg N)
  have h2 := mul_le_mul_of_nonneg_left (le_self_pow₀ hr (by decide : 2 ≠ 0)) (sq_nonneg N)
  linarith only [h1,h2]

/-- The same edge system and the same modulus work in all four bounds.
D q lists the neighbours of q. W is the common loss in the three scores. -/
def GoodModulus (A B C : Finset ℕ) (l W : ℝ) : Prop :=
  ∃ D : ℕ → Finset ℕ, (∀ q ∈ B, D q ⊆ C) ∧ (∀ q ∈ B, ∀ c ∈ D q, q*c ∈ A) ∧
    (∑ q ∈ B, ((D q).card:ℝ)) = A.card ∧
    (∀ q ∈ B, ∀ c ∈ D q, ∀ r ∈ B, ∀ d ∈ D r, q*c = r*d → q = r ∧ c = d) ∧
    ∃ q ∈ B, (A.card:ℝ) ≤ 2*B.card*((D q).card:ℝ) ∧
      gcdSum B l q ≤ W * (B.card:ℝ)^2 ∧
      gcdSum C l q ≤ W * (C.card:ℝ)^2 ∧ residueCount B q ≤ W * B.card

private theorem gcdSum_nonneg (S : Finset ℕ) (l : ℝ) (q : ℕ) : 0 ≤ gcdSum S l q :=
  sum_nonneg fun _ _ => rpow_nonneg (Nat.cast_nonneg _) _

/-- Finite form of §3.1, with loss 12 R³. A single R dominates the
divisor count, the loss in the multiples bound and the edge-density loss. -/
theorem finite_modulus (hn : 0 < N) (hh : 0 < H) (hb : (B.card:ℝ) = N)
    (hc : (C.card:ℝ) = H) (hr : 1 ≤ R)
    (hB : ∀ x ∈ B, 1 ≤ x ∧ (x:ℝ) ≤ M) (hC : ∀ x ∈ C, (x:ℝ) ≤ M)
    (hd : ∀ q ∈ B, (q:ℝ)^l ≤ min N H)
    (htau : ∀ t : ℕ, 0 < t → (t:ℝ) ≤ M → (t.divisors.card:ℝ) ≤ R)
    (hmul : ∀ d : ℕ, 1 ≤ d → (d:ℝ) ≤ M →
      ((B.filter fun b => d ∣ b).card:ℝ) ≤ N*R*(d:ℝ)^(-l))
    (hA : A ⊆ products B C) (ha : N*H ≤ A.card*R) : GoodModulus A B C l (12*R^3) := by
  obtain ⟨D,hsub,hprod,hsum,hinj⟩ := edge_selection hA
  have h₁ := gcdSum_total hn hb hr (fun x hx => (hB x hx).2)
    (fun q hq => (hd q hq).trans ((min_le_left _ _).trans hb.symm.le)) htau hmul
  have h₂ := gcdSum_total hn hb hr hC
    (fun q hq => (hd q hq).trans ((min_le_right _ _).trans hc.symm.le)) htau hmul
  have h₃ := residue_total hb hr hB htau
  rw [hb] at h₁
  rw [hc] at h₂
  let s (q : ℕ) := gcdSum B l q / N^2 + gcdSum C l q / H^2 + residueCount B q / N
  have hscore : ∑ q ∈ B, s q ≤ 6*N*R^2 := by
    unfold s
    rw [sum_add_distrib, sum_add_distrib, ← sum_div, ← sum_div, ← sum_div]
    have h₁' := (div_le_iff₀ (pow_pos hn 2)).mpr h₁
    have h₂' := (div_le_iff₀ (pow_pos hh 2)).mpr h₂
    have h₃' := (div_le_iff₀ hn).mpr h₃
    linarith only [h₁',h₂',h₃']
  have p₁ (q : ℕ) := div_nonneg (gcdSum_nonneg B l q) (sq_nonneg N)
  have p₂ (q : ℕ) := div_nonneg (gcdSum_nonneg C l q) (sq_nonneg H)
  have p₃ (q : ℕ) : 0 ≤ residueCount B q / N := div_nonneg (Nat.cast_nonneg _) hn.le
  obtain ⟨q,hq,hdeg,hgood⟩ := heavy_choice (fun q => ((D q).card:ℝ)) s hb hn hh
    (zero_lt_one.trans_le hr) ha
    (fun q hq => (Nat.cast_le.mpr (card_le_card (hsub q hq))).trans hc.le)
    (fun q _ => add_nonneg (add_nonneg (p₁ q) (p₂ q)) (p₃ q)) hsum hscore
  refine ⟨D,hsub,hprod,hsum,hinj,q,hq,?_⟩
  rw [hb,hc]
  unfold s at hgood
  refine ⟨hdeg,(div_le_iff₀ (pow_pos hn 2)).mp ?_,(div_le_iff₀ (pow_pos hh 2)).mp ?_,
    (div_le_iff₀ hn).mp ?_⟩ <;> linarith only [hgood,p₁ q,p₂ q,p₃ q]

theorem GoodModulus.mono {W V : ℝ} (h : GoodModulus A B C l W) (hWV : W ≤ V) :
    GoodModulus A B C l V := by
  obtain ⟨D,h₁,h₂,h₃,h₄,q,hq,hd,hb,hc,hr⟩ := h
  exact ⟨D,h₁,h₂,h₃,h₄,q,hq,hd,
    hb.trans (mul_le_mul_of_nonneg_right hWV (by positivity)),
    hc.trans (mul_le_mul_of_nonneg_right hWV (by positivity)),
    hr.trans (mul_le_mul_of_nonneg_right hWV (by positivity))⟩

/-- Uniform form of the modulus selection for every σ,K,β of Theorem 1.
The loss N^ε is obtained from input losses of N^(ε/4), with the same
threshold for all A, B and C. -/
theorem modulus_selection {σ K β ε : ℝ} (hs : 0 < σ) (hs' : σ < 1)
    (hK : 1+σ < K) (hb : 0 < β) (he : 0 < ε) :
    ∀ᶠ N : ℝ in atTop, ∀ A B C : Finset ℕ, (B.card:ℝ) = N →
      (∀ x ∈ B, N^(1+σ) ≤ (x:ℝ) ∧ (x:ℝ) ≤ N^K) →
      N^σ ≤ (C.card:ℝ) → (∀ x ∈ C, (x:ℝ) ≤ N^K) →
      (∀ d : ℕ, 1 ≤ d → (d:ℝ) ≤ N^K →
        ((B.filter fun b => d ∣ b).card:ℝ) ≤ N^(1+ε/4) * (d:ℝ)^(-β)) →
      A ⊆ products B C → N * C.card ≤ A.card * N^(ε/4) →
      GoodModulus A B C (min β (σ/(2*K))) (N^ε) := by
  have hk : 0 < K := by linarith
  have he' : 0 < ε/4 := by positivity
  let l := min β (σ/(2*K))
  have hl : 0 < l := by unfold l; positivity
  have hkl : K*l ≤ σ := by
    have hh : l ≤ σ/(2*K) := min_le_right _ _
    linarith only [hs,(le_div_iff₀ (by positivity : 0 < 2*K)).mp hh]
  filter_upwards [eventually_ge_atTop (1:ℝ), divisor_limit hk he',
    (tendsto_rpow_atTop he').eventually_ge_atTop 12] with N hN htau h12
  intro A B C hBN hB hH hC hmul hA ha
  have hn := zero_lt_one.trans_le hN
  have hh : 0 < (C.card:ℝ) := (rpow_pos_of_pos hn σ).trans_le hH
  have hB' (x : ℕ) (hx : x ∈ B) : 1 ≤ x ∧ (x:ℝ) ≤ N^K := by
    refine ⟨?_,(hB x hx).2⟩
    have h : 1 ≤ (x:ℝ) := (one_le_rpow hN (by positivity : 0 ≤ 1+σ)).trans (hB x hx).1
    exact_mod_cast h
  have hd (q : ℕ) (hq : q ∈ B) : (q:ℝ)^l ≤ min N (C.card:ℝ) := by
    have h := rpow_le_rpow (Nat.cast_nonneg _) (hB q hq).2 hl.le
    rw [← rpow_mul hn.le] at h
    have hsN : N^σ ≤ N := (rpow_le_rpow_of_exponent_le hN hs'.le).trans_eq (rpow_one N)
    exact h.trans ((rpow_le_rpow_of_exponent_le hN hkl).trans (le_min hsN hH))
  have hw : 12*(N^(ε/4))^3 ≤ N^ε := by
    refine (mul_le_mul_of_nonneg_right h12 (by positivity : 0 ≤ (N^(ε/4))^3)).trans_eq ?_
    rw [← rpow_mul_natCast hn.le, ← rpow_add hn]
    push_cast
    ring_nf
  apply GoodModulus.mono _ hw
  refine finite_modulus hn hh hBN rfl (one_le_rpow hN he'.le) hB' hC hd htau ?_ hA ha
  intro d hd1 hdK
  have hd' : 1 ≤ (d:ℝ) := by exact_mod_cast hd1
  refine (hmul d hd1 hdK).trans ?_
  rw [rpow_add hn, rpow_one]
  exact mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_exponent_le hd' (neg_le_neg (min_le_left _ _))) (by positivity)

end ShellAnalysis.Paper2
