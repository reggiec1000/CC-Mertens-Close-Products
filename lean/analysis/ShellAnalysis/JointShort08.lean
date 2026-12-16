import ShellAnalysis.JointDiagonal08

/-! # Paper 1, §6.2. Joint moments at length at most T

Distinct integer products in this range have logarithmic gap strictly
larger than 1/T. The Fourier sum therefore reduces to the diagonal
without any estimate for residue classes.
-/
namespace ShellAnalysis.V08
open Finset MeasureTheory

theorem joint_short {μ : Measure ℝ} [IsFiniteMeasure μ] {A T : ℝ}
    {n : ℕ} {ps : Fin n → Finset ℕ} {r : Fin n → ℕ} (β : ℕ → ℂ)
    (ha : 0 < A) (ht : 0 < T) (h : Majorant μ A T)
    (hp : ∀ i, ∀ p ∈ ps i, Nat.Prime p)
    (hd : Pairwise (fun i j => Disjoint (ps i) (ps j)))
    (hlen : ∀ N ∈ jointSupport ps r, 0 < (N:ℝ) ∧ (N:ℝ) ≤ T) :
    (∫ t in Set.Icc T (2*T), ∏ i, ‖∑ p ∈ ps i, scaled β p * wave p t‖^(2*r i)) / T ≤
      A * ∏ i, ((r i).factorial:ℝ)*(∑ p ∈ ps i, ‖β p‖^2/(p:ℝ))^(r i) := by
  have he (t : ℝ) :
      (∏ i, ‖∑ p ∈ ps i, scaled β p * wave p t‖^(2*r i)) =
        ‖∑ N ∈ jointSupport ps r, jointAmplitude ps r β N * wave N t‖^2 := by
    rw [← joint_expand ps r β t hp, norm_prod, ← prod_pow]
    exact prod_congr rfl fun i _ => by rw [norm_pow, ← pow_mul, Nat.mul_comm]
  have hs (N : ℕ) (hN : N ∈ jointSupport ps r) : 0 < N ∧ (N:ℝ) ≤ T :=
    ⟨Nat.cast_pos.mp (hlen N hN).1, (hlen N hN).2⟩
  simp_rw [he]
  refine (localized_sum _ _ ht h).trans (mul_le_mul_of_nonneg_left
    (le_trans ?_ (joint_diagonal r β hp hd)) ha.le)
  refine sum_le_sum fun N hN => ?_
  rw [sum_eq_single_of_mem N hN]
  · rw [sub_self, abs_zero, ite_eq_left (by positivity), sq]
  · intro M hM hne
    exact ite_eq_right (short_gap (hs N hN) (hs M hM) hne.symm).not_ge

end ShellAnalysis.V08
