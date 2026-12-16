import ShellAnalysis.PasData08

/-! # Paper 1, §6.1. Summing the dyadic estimates

Separate each of the three supports before applying the triangle
inequality. The fourth partition is exact because the modulus sum
is already outside the absolute value.
-/
noncomputable section
namespace ShellAnalysis.V08
open Finset

private theorem pas_parts {G : Type} [AddCommMonoid G] (S : Finset ℕ) (f : ℕ → G) :
    (∑ n ∈ S, f n) = ∑ i ∈ pasBins S, ∑ n ∈ pasPart S i, f n :=
  (sum_fiberwise_of_maps_to (g := pasIndex) (s := S) (t := pasBins S)
    (fun _ h => mem_image_of_mem _ h) f).symm

private def pasInner (A B C : Finset ℕ) (α β γ : ℕ → ℂ) (L : ℝ) (t : ℤ) (d : ℕ) : ℂ :=
  ∑ m ∈ A, ∑ n ∈ B, ∑ l ∈ C, α m * β n * γ l * shiftKernel d L t (m*n*l)

private theorem pas_triangle (D I : Finset ℕ) (f : ℕ → ℂ) (g : ℕ → ℕ → ℂ)
    (hf : ∀ d, f d = ∑ i ∈ I, g i d) :
    (∑ d ∈ D, ‖f d‖) ≤ ∑ i ∈ I, ∑ d ∈ D, ‖g i d‖ := by
  rw [sum_comm]
  refine sum_le_sum fun d _ => ?_
  rw [hf d]
  exact norm_sum_le _ _

variable (A B C D : Finset ℕ) (α β γ : ℕ → ℂ) (L : ℝ) (t : ℤ)

private theorem pas_first :
    pasSum A B C D α β γ L t ≤
      ∑ i ∈ pasBins A, pasSum (pasPart A i) B C D α β γ L t := by
  refine pas_triangle D (pasBins A) (pasInner A B C α β γ L t)
    (fun i => pasInner (pasPart A i) B C α β γ L t) fun d => ?_
  unfold pasInner
  rw [pas_parts A]

private theorem pas_second :
    pasSum A B C D α β γ L t ≤
      ∑ j ∈ pasBins B, pasSum A (pasPart B j) C D α β γ L t := by
  refine pas_triangle D (pasBins B) (pasInner A B C α β γ L t)
    (fun j => pasInner A (pasPart B j) C α β γ L t) fun d => ?_
  unfold pasInner
  simp_rw [pas_parts B]
  rw [sum_comm]

private theorem pas_third :
    pasSum A B C D α β γ L t ≤
      ∑ k ∈ pasBins C, pasSum A B (pasPart C k) D α β γ L t := by
  refine pas_triangle D (pasBins C) (pasInner A B C α β γ L t)
    (fun k => pasInner A B (pasPart C k) α β γ L t) fun d => ?_
  unfold pasInner
  simp_rw [pas_parts C, sum_comm (s := B) (t := pasBins C)]
  rw [sum_comm]

theorem pas_bins {X : ℝ}
    (h : ∀ i ∈ pasBins A, ∀ j ∈ pasBins B, ∀ k ∈ pasBins C, ∀ r ∈ pasBins D,
      pasSum (pasPart A i) (pasPart B j) (pasPart C k) (pasPart D r) α β γ L t ≤ X) :
    pasSum A B C D α β γ L t ≤
      ((pasBins A).card:ℝ) * (pasBins B).card * (pasBins C).card * (pasBins D).card * X := by
  have hc : ((pasBins A).card:ℝ) * (pasBins B).card * (pasBins C).card * (pasBins D).card * X =
      ∑ _i ∈ pasBins A, ∑ _j ∈ pasBins B, ∑ _k ∈ pasBins C, ∑ _r ∈ pasBins D, X := by
    simp only [sum_const, nsmul_eq_mul, mul_assoc]
  rw [hc]
  refine (pas_first A B C D α β γ L t).trans (sum_le_sum fun i hi => ?_)
  refine (pas_second _ B C D α β γ L t).trans (sum_le_sum fun j hj => ?_)
  refine (pas_third _ _ C D α β γ L t).trans (sum_le_sum fun k hk => ?_)
  unfold pasSum
  rw [pas_parts D]
  exact sum_le_sum (h i hi j hj k hk)

end ShellAnalysis.V08
