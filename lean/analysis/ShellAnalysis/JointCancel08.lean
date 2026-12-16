import ShellAnalysis.JointResidues08

/-! # Paper 1, §6.2. From a uniform residue estimate to nearby products

The signed offsets cost at most 2D. After cancellation of the gcd, the
binomial theorem bounds the total cost of the deleted prime positions.
-/

namespace ShellAnalysis.V08
open Finset Real V07

theorem coprime_residue (ps M : Finset ℕ) (k : ℕ) {D L : ℝ}
    (hD : 0 ≤ D) (hl : 0 ≤ L) (hc : ∀ y ∈ bandProducts ps k, ∃ d ∈ M, d ∣ y)
    (hr : ∀ t ∈ signedOffsets D, jointResidue ps M k t ≤ L) :
    coprimeWeight ps k D ≤ 2*D*L := by
  let Q (t : ℤ) (d b : ℕ) :=
    if (b:ZMod d) = (t:ZMod d) ∧ Nat.Coprime b d then bandCoefficient ps 1 k b else 0
  have hrow (b : ℕ) :
      bandCoefficient ps 1 k b * ((coprimeNeighbours ps k D b).card:ℝ) ≤
      ∑ t ∈ signedOffsets D, ∑ d ∈ M, Q t d b := by
    refine (mul_le_mul_of_nonneg_left (coprime_row ps k D M hc b)
      (bandCoefficient_nonneg ps zero_le_one k b)).trans_eq ?_
    simp only [Q, mul_sum, mul_ite, mul_one, mul_zero]
  calc
    _ ≤ ∑ b ∈ bandProducts ps k, ∑ t ∈ signedOffsets D, ∑ d ∈ M, Q t d b :=
      sum_le_sum fun b _ => hrow b
    _ ≤ ∑ _ ∈ signedOffsets D, L := by
      rw [sum_comm]
      refine sum_le_sum fun t ht => ?_
      rw [sum_comm]
      exact hr t ht
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (offsets_card hD) hl

theorem joint_cancel (ps : Finset ℕ) (r : ℕ) {a K U E L : ℝ}
    (hk : 0 < K) (hu : 0 < U) (hl : 0 ≤ L)
    (hp : ∀ p ∈ ps, Nat.Prime p ∧ exp (a*(1-K/U)) ≤ (p:ℝ) ∧ (p:ℝ) ≤ exp a)
    (hc : ∀ c ∈ cancelLengths r (a*(1-K/U)) E, coprimeWeight ps (r-c) (exp E) ≤ L) :
    nearbyWeight ps r (exp E) ≤ (1+∑ p ∈ ps, 1/(p:ℝ))^r * L := by
  have he : 4/(4*U/K) = K/U := by field_simp
  have hh := cancel_weight ps r (a := a) (E := E) (J := 4*U/K) (by rw [he]; exact hp)
  rw [he] at hh
  let ω := ∑ p ∈ ps, 1/(p:ℝ)
  have hw : 0 ≤ ω := sum_nonneg fun _ _ => by positivity
  have hi : cancelLengths r (a*(1-K/U)) E ⊆ range (r+1) := filter_subset _ _
  refine hh.trans ?_
  change _ ≤ (1+ω)^r * L
  rw [add_comm 1 ω,add_pow,sum_mul]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hi (by intros; positivity))
  refine sum_le_sum fun c h => ?_
  refine (mul_le_mul_of_nonneg_left (hc c h)
    (by positivity : 0 ≤ (r.choose c:ℝ)*ω^c)).trans_eq ?_
  rw [one_pow,mul_one,mul_comm (r.choose c:ℝ)]

end ShellAnalysis.V08
