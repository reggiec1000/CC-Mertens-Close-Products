import ShellAnalysis.BandExpand08
import ShellAnalysis.BandOrder08
import ShellAnalysis.BandPairs08

/-! # Paper 1, §4.1. Reciprocal weights in the localized integral

Bound the amplitude of each ordered representation and then apply
the arithmetic mean inequality to the two products. The bound by r!
is applied only to the multiplicity of the second integer.
-/
noncomputable section
namespace ShellAnalysis.V08
open Finset Real ShellAnalysis.V07

private theorem scaled_sq {b : ℕ → ℂ} {p : ℕ} (hb : ‖b p‖ ≤ 1) :
    ‖scaled b p‖ ^ 2 ≤ 1 / (p : ℝ) := by
  rw [scaled, norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      div_pow, Real.sq_sqrt (Nat.cast_nonneg p)]
  exact div_le_div_of_nonneg_right
    ((pow_le_pow_left₀ (norm_nonneg _) hb 2).trans_eq (one_pow _)) (Nat.cast_nonneg _)

theorem amplitude_bound (ps : Finset ℕ) (r : ℕ) (b : ℕ → ℂ)
    (hb : ∀ p ∈ ps, ‖b p‖ ≤ 1) (n : ℕ) :
    ‖bandAmplitude ps r b n‖ ≤ (bandOrders ps r n:ℝ) * √(1 / (n:ℝ)) := by
  unfold bandAmplitude bandOrders
  rw [← nsmul_eq_mul, ← sum_const]
  refine (norm_sum_le _ _).trans (sum_le_sum fun p h => ?_)
  obtain ⟨h,he⟩ := mem_filter.mp h
  apply Real.le_sqrt_of_sq_le
  have hu : (1:ℝ) / n = ∏ i, 1 / (p i:ℝ) := by
    rw [prod_div_distrib, prod_const_one, ← Nat.cast_prod, he]
  rw [norm_prod, ← prod_pow, hu]
  exact prod_le_prod₀ (fun _ _ => sq_nonneg _) fun i _ =>
    scaled_sq (hb _ (Fintype.mem_piFinset.mp h i))

private theorem am_geometric {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    √x * √y ≤ (x+y)/2 := by
  nlinarith only [sq_nonneg (√x - √y), Real.sq_sqrt hx, Real.sq_sqrt hy]

theorem amplitude_pair {ps : Finset ℕ} {r n m : ℕ} {b : ℕ → ℂ}
    (hp : ∀ p ∈ ps, Nat.Prime p) (hb : ∀ p ∈ ps, ‖b p‖ ≤ 1)
    (hn : n ∈ bandProducts ps r) (hm : m ∈ bandProducts ps r) :
    ‖bandAmplitude ps r b n‖ * ‖bandAmplitude ps r b m‖ ≤
      ((r.factorial:ℝ) * bandCoefficient ps 1 r n +
       (r.factorial:ℝ) * bandCoefficient ps 1 r m) / 2 := by
  have hn' : (bandOrders ps r n:ℝ) ≤ r.factorial := Nat.cast_le.mpr (band_orderings hp hn)
  have hm' : (bandOrders ps r m:ℝ) ≤ r.factorial := Nat.cast_le.mpr (band_orderings hp hm)
  refine (mul_le_mul (amplitude_bound ps r b hb n) (amplitude_bound ps r b hb m)
    (norm_nonneg _) (by positivity)).trans ?_
  rw [mul_mul_mul_comm, reciprocal_coefficient, reciprocal_coefficient]
  refine (mul_le_mul_of_nonneg_left (am_geometric (by positivity) (by positivity))
    (by positivity)).trans ?_
  have h₁ := mul_le_mul_of_nonneg_right hm'
    (show 0 ≤ (bandOrders ps r n:ℝ) * (1/(n:ℝ)) by positivity)
  have h₂ := mul_le_mul_of_nonneg_right hn'
    (show 0 ≤ (bandOrders ps r m:ℝ) * (1/(m:ℝ)) by positivity)
  linarith only [h₁,h₂]

end ShellAnalysis.V08
