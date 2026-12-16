import ShellAnalysis.Paper2BSG
import ShellAnalysis.Paper2Modulus
import ShellAnalysis.Paper2Triple

/-! # Paper 2, Theorem 1, §3.1 from high product energy

The theorem starts with the hypotheses of the paper and the reverse
energy inequality at a small fixed exponent. It gives the data used at
the start of §3.2, with an arbitrary prescribed error ε. The
Balog–Szemerédi–Gowers step is supplied by bsg72, and Plünnecke–Ruzsa
by Mathlib. Neither is a hypothesis of the conclusion.
-/
noncomputable section
namespace ShellAnalysis.Paper2
open Finset Filter Real
open scoped Pointwise

/-- The modulus, the heavy vertex and the two small sumset bounds use
the very same A. The exponent δ is chosen before N and the factor sets. -/
theorem high_energy_modulus {σ K β ε : ℝ} (hs : 0 < σ) (hs' : σ < 1)
    (hK : 1+σ < K) (hb : 0 < β) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ N : ℝ in atTop, ∀ B C : Finset ℕ, (B.card:ℝ) = N →
      (∀ x ∈ B, N^(1+σ) ≤ (x:ℝ) ∧ (x:ℝ) ≤ N^K) →
      N^σ ≤ (C.card:ℝ) → (∀ x ∈ C, 1 ≤ x ∧ (x:ℝ) ≤ N^K) →
      (∀ d : ℕ, 1 ≤ d → (d:ℝ) ≤ N^K →
        ((B.filter fun b => d ∣ b).card:ℝ) ≤ N^(1+δ) * (d:ℝ)^(-β)) →
      (N*C.card)^3 * N^(-δ) ≤ V07.energy (products B C) →
      ∃ A ⊆ products B C, A.Nonempty ∧ N*C.card ≤ A.card * N^(ε/4) ∧
        ((A+A).card:ℝ) ≤ A.card * N^ε ∧
        (((A+A)+A).card:ℝ) ≤ (N*C.card) * N^ε ∧
        GoodModulus A B C (min β (σ/(2*K))) (N^ε) := by
  let c : ℝ := 72
  let δ := ε/(4*(c+1))
  have hc : 1 ≤ c := by unfold c; norm_num
  have hc0 := zero_lt_one.trans_le hc
  have hd : 0 < δ := by unfold δ; positivity
  refine ⟨δ,hd,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ), (tendsto_rpow_atTop hd).eventually_ge_atTop 2,
    modulus_selection hs hs' hK hb he] with N hN hL hmod
  intro B C hBN hB hH hC hmul hE
  have hn := zero_lt_one.trans_le hN
  have hh : 0 < (C.card:ℝ) := (rpow_pos_of_pos hn σ).trans_le hH
  have hp : ((products B C).card:ℝ) ≤ N*C.card := by
    rw [← hBN, ← Nat.cast_mul, ← card_product]
    exact Nat.cast_le.mpr card_image_le
  rw [rpow_neg hn.le, ← div_eq_mul_inv, div_le_iff₀ (rpow_pos_of_pos hn δ)] at hE
  obtain ⟨A,hA,hne,ha,hadd⟩ := dense_doubling (show BSGAt c from bsg72) (mul_pos hn hh) hL hp hE
  obtain ⟨_,hd',hpow,hpow'⟩ := dense_exponents hc he hN (show δ = ε/(4*(c+1)) from rfl)
  rw [hpow] at ha
  have hT : (N^δ)^c ≤ N^ε :=
    (le_self_pow₀ (one_le_rpow (one_le_rpow hN hd.le) hc0.le)
      (by decide : 3 ≠ 0)).trans hpow'
  have hcard := (Nat.cast_le.mpr (card_le_card hA)).trans hp
  refine ⟨A,hA,hne,ha,hadd.trans (mul_le_mul_of_nonneg_left hT (Nat.cast_nonneg _)),
    (triple_le hne hadd).trans (mul_le_mul hcard hpow' (by positivity) (by positivity)),?_⟩
  refine hmod A B C hBN hB hH (fun x hx => (hC x hx).2) ?_ hA ha
  intro d hd1 hdK
  exact (hmul d hd1 hdK).trans (mul_le_mul_of_nonneg_right
    (rpow_le_rpow_of_exponent_le hN (add_le_add_right hd' _)) (by positivity))

end ShellAnalysis.Paper2
