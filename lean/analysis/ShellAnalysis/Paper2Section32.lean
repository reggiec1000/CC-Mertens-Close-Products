import ShellAnalysis.Paper2Construction
import ShellAnalysis.Paper2Selection

/-! # Paper 2 §3.2. From high energy to simultaneous bounds for E, F and D

Losses are chosen in reverse order. The output scale is W = N^(ε/2),
so even W times the upper bound WN for |E| is at most N^(1+ε).
For the inputs to §3.1 we take R = N^α, small enough that
R^11 ≤ X^l with X^75 = W. This pays for the common gcd.
-/
noncomputable section
namespace ShellAnalysis.Paper2
open Finset Real Filter
open scoped Pointwise

private theorem loss_scales {N ε l α : ℝ}
    (hN : 1 ≤ N) (ha : α ≤ ε/150) (ha' : α ≤ (ε/150)*l/11) :
    N^α ≤ N^(ε/150) ∧ (N^α)^11 ≤ (N^(ε/150))^l ∧ (N^(ε/150))^75 = N^(ε/2) := by
  have hn := zero_le_one.trans hN
  refine ⟨rpow_le_rpow_of_exponent_le hN ha,?_,?_⟩
  · rw [← rpow_mul_natCast hn, ← rpow_mul hn]
    apply rpow_le_rpow_of_exponent_le hN
    push_cast
    linarith only [ha']
  · rw [← rpow_mul_natCast hn]
    push_cast
    ring_nf

/-- All the data needed at the start of §3.3, with simultaneous bounds on
the quotient, the initial dilations, the overlaps and every projection.
No outside expansion theorem is needed for this construction. -/
theorem high_energy_sets {σ K β ε : ℝ} (hs : 0 < σ) (hs' : σ < 1)
    (hK : 1+σ < K) (hb : 0 < β) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ N : ℝ in atTop, ∀ B C : Finset ℕ, (B.card:ℝ) = N →
      (∀ x ∈ B, N^(1+σ) ≤ (x:ℝ) ∧ (x:ℝ) ≤ N^K) →
      N^σ ≤ (C.card:ℝ) → (∀ x ∈ C, 1 ≤ x ∧ (x:ℝ) ≤ N^K) →
      (∀ d : ℕ, 1 ≤ d → (d:ℝ) ≤ N^K →
        ((B.filter fun b => d ∣ b).card:ℝ) ≤ N^(1+δ) * (d:ℝ)^(-β)) →
      (N*C.card)^3 * N^(-δ) ≤ V07.energy (products B C) →
      ∃ (q₀ q : ℕ) (u : (ZMod q)ˣ) (E F D : Finset (ZMod q)),
        InitialSets B N (min β (σ/(2*K))) (N^(ε/2)) q₀ q u E F D ∧
        N^(1+σ-ε/2) ≤ (q:ℝ) ∧ (q:ℝ) ≤ N^K ∧
        (∀ d ∈ D, dilationSize E d ≤ N^(1+ε)) := by
  have hk : 0 < K := by linarith
  let l := min β (σ/(2*K))
  have hl : 0 < l := by unfold l; positivity
  let α := min (ε/150) ((ε/150)*l/11)
  have ha : 0 < α := by unfold α; positivity
  obtain ⟨δ,hd,hmod⟩ := high_energy_modulus hs hs' hK hb ha
  refine ⟨δ,hd,?_⟩
  filter_upwards [hmod,divisor_limit hk ha,eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop ha).eventually_ge_atTop 2] with N hN htau h1 h2
  intro B C hBN hB hH hC hmul hE
  have hn := zero_lt_one.trans_le h1
  have hh : 0 < (C.card:ℝ) := (rpow_pos_of_pos hn σ).trans_le hH
  obtain ⟨A,_,_,hsize,_,htr,hgood⟩ := hN B C hBN hB hH hC hmul hE
  have hbase (b : ℕ) (h : b ∈ B) : 0 < b ∧ (b.divisors.card:ℝ) ≤ N^α := by
    have hp : 0 < (b:ℝ) := (rpow_pos_of_pos hn (1+σ)).trans_le (hB b h).1
    exact ⟨Nat.cast_pos.mp hp,htau b (Nat.cast_pos.mp hp) (hB b h).2⟩
  have has : N*C.card ≤ A.card*N^α := hsize.trans (mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_exponent_le h1 (by linarith only [ha])) (Nat.cast_nonneg _))
  obtain ⟨hx,hw,hw'⟩ := loss_scales (l := l) (α := α) (ε := ε) h1
    (min_le_left _ _) (min_le_right _ _)
  obtain ⟨q₀,q,u,E,F,D,data⟩ :=
    finite_construction hn hh hBN rfl h2 hx hl hw hbase has htr hgood
  rw [hw'] at data
  refine ⟨q₀,q,u,E,F,D,data,?_,?_,?_⟩
  · rw [rpow_sub hn, div_le_iff₀ (by positivity : 0 < N^(ε/2)), mul_comm (q:ℝ)]
    exact (hB q₀ data.base).1.trans data.scale
  · exact (Nat.cast_le.mpr (Nat.le_of_dvd data.base_pos data.divides)).trans
      (hB q₀ data.base).2
  · intro d hdD
    refine (data.small_dilations d hdD).trans
      ((mul_le_mul_of_nonneg_left data.upper (by positivity)).trans_eq ?_)
    rw [← mul_assoc, ← rpow_add hn, add_halves, add_comm (1:ℝ), rpow_add hn, rpow_one]

end ShellAnalysis.Paper2
