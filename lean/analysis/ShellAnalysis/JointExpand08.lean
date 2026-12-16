import ShellAnalysis.JointData08

/-! # Paper 1, §6.2. Expansion of a mixed moment

First retain all ordered tuples, then group the complex amplitudes by
integer product. The squared mass identity concerns the ordered tuples,
before grouping. No disjointness between bands is needed here.
-/
noncomputable section
namespace ShellAnalysis.V08
open Finset V07

private theorem joint_sum_product {n : ℕ} {R : Type*} [CommSemiring R]
    (ps : Fin n → Finset ℕ) (r : Fin n → ℕ) (f : ℕ → R) :
    (∏ i, (∑ p ∈ ps i, f p)^(r i)) =
      ∑ p ∈ jointTuples ps r, ∏ i, ∏ j, f (p i j) := by
  simp_rw [sum_pow']
  exact prod_univ_sum (κ := fun i => Fin (r i) → ℕ)
    (fun i => bandTuples (ps i) (r i)) (fun _ p => ∏ j, f (p j))

private theorem joint_wave_product {ι : Type*} (p : ι → ℕ) (t : ℝ)
    (hp : ∀ i, 0 < p i) (s : Finset ι) :
    (∏ i ∈ s, wave (p i) t) = wave (∏ i ∈ s, p i) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [wave]
  | @insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi, ih, wave_mul (hp i) (prod_pos fun j _ => hp j)]

theorem joint_expand {n : ℕ} (ps : Fin n → Finset ℕ) (r : Fin n → ℕ) (β : ℕ → ℂ)
    (t : ℝ) (hp : ∀ i, ∀ p ∈ ps i, Nat.Prime p) :
    (∏ i, (∑ p ∈ ps i, scaled β p * wave p t)^(r i)) =
      ∑ N ∈ jointSupport ps r, jointAmplitude ps r β N * wave N t := by
  have hmem : ∀ p ∈ jointTuples ps r, jointProd p ∈ jointSupport ps r :=
    fun _ h => mem_image_of_mem jointProd h
  rw [joint_sum_product ps r (fun p => scaled β p * wave p t), ← sum_fiberwise_of_maps_to hmem]
  refine sum_congr rfl fun N _ => ?_
  rw [jointAmplitude, sum_mul]
  refine sum_congr rfl fun p h => ?_
  obtain ⟨hpt,he⟩ := mem_filter.mp h
  have hpos (i : Fin n) (j : Fin (r i)) : 0 < p i j :=
    (hp i (p i j) (Fintype.mem_piFinset.mp (Fintype.mem_piFinset.mp hpt i) j)).pos
  calc
    _ = ∏ i, (∏ j, scaled β (p i j)) * wave (∏ j, p i j) t := by
      refine prod_congr rfl fun i _ => ?_
      rw [prod_mul_distrib, joint_wave_product (p i) t (hpos i)]
    _ = jointWeight β p * wave N t := by
      rw [prod_mul_distrib, joint_wave_product (fun i => ∏ j, p i j) t
        (fun i => prod_pos fun j _ => hpos i j), ← he]
      rfl

theorem joint_mass {n : ℕ} (ps : Fin n → Finset ℕ) (r : Fin n → ℕ) (β : ℕ → ℂ) :
    (∑ p ∈ jointTuples ps r, ‖jointWeight β p‖ ^ 2) =
      ∏ i, (∑ p ∈ ps i, ‖β p‖^2 / (p:ℝ))^(r i) := by
  have hβ (p : ℕ) : ‖scaled β p‖^2 = ‖β p‖^2 / (p:ℝ) := by
    rw [scaled, norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      div_pow, Real.sq_sqrt (Nat.cast_nonneg p)]
  rw [joint_sum_product ps r (fun p => ‖β p‖^2 / (p:ℝ))]
  refine sum_congr rfl fun p _ => ?_
  simp only [jointWeight, norm_prod, ← prod_pow, hβ]

end ShellAnalysis.V08
