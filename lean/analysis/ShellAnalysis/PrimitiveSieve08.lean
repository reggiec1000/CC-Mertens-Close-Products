import ShellAnalysis.BandOrder08

/-! # Paper 1, §4.3. Primitive moments on one conductor interval

The external input is the multiplicative large sieve for primitive
characters with an arbitrary finitely supported coefficient sequence.
All grouping and coefficient estimates below apply at v = 0 as well.
-/
noncomputable section
namespace ShellAnalysis.V08
open Finset Real V07

/-- The dyadic multiplicative large sieve with a fixed constant C. -/
def LargeSieveAt (C : ℝ) : Prop :=
  ∀ F N : ℕ, 0 < F → 0 < N → ∀ S : Finset ℕ, (∀ n ∈ S, 1 ≤ n ∧ n ≤ N) →
    ∀ b : ℕ → ℂ,
      (∑ f ∈ Ico F (2*F), ∑ χ ∈ primitives f, ‖∑ n ∈ S, b n * χ (n:ZMod f)‖ ^ 2) ≤
        C * ((N:ℝ)+(F:ℝ)^2) * ∑ n ∈ S, ‖b n‖^2

private theorem sieve_max {H J R : ℝ} {ps : Finset ℕ} {v : ℕ}
    (hj : 0 < J) (hr : 0 < R) (hp : ∀ p ∈ ps, Nat.Prime p ∧ R ≤ (p:ℝ))
    (hv : (v:ℝ)*J ≤ H) (n : ℕ) (hn : n ∈ bandProducts ps v) :
    bandCoefficient ps J v n ≤ (H/R)^v := by
  let S := (bandTuples ps v).filter fun p => (∏ i, p i) = n
  have hord : S.card ≤ v^v :=
    (band_orderings (fun p h => (hp p h).1) hn).trans (Nat.factorial_le_pow v)
  calc
    _ ≤ ∑ _p ∈ S, (J/R)^v := by
      refine sum_le_sum fun p h => ?_
      have hm := Fintype.mem_piFinset.mp (mem_filter.mp h).1
      simpa only [prod_const, card_univ, Fintype.card_fin] using
        (prod_le_prod₀ (s := univ) (f := fun i => J / (p i : ℝ))
          (g := fun _ => J/R) (fun _ _ => by positivity)
          (fun i _ => div_le_div_of_nonneg_left hj.le hr (hp _ (hm i)).2))
    _ ≤ (v:ℝ)^v * (J/R)^v := by
      rw [sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast hord
    _ ≤ _ := by
      rw [← mul_pow, ← mul_div_assoc]
      exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hv hr.le) v

private theorem sieve_squares {H J R : ℝ} {ps : Finset ℕ} {v : ℕ}
    (hj : 0 < J) (hr : 0 < R) (hp : ∀ p ∈ ps, Nat.Prime p ∧ R ≤ (p:ℝ))
    (hm : (∑ p ∈ ps, J / (p:ℝ)) ≤ 100) (hv : (v:ℝ)*J ≤ H) :
    (∑ n ∈ bandProducts ps v, ‖(bandCoefficient ps J v n:ℂ)‖^2) ≤ (100*H/R)^v := by
  have hh : 0 ≤ H := (by positivity : 0 ≤ (v:ℝ)*J).trans hv
  calc
    _ ≤ ∑ n ∈ bandProducts ps v, bandCoefficient ps J v n * (H/R)^v := by
      refine sum_le_sum fun n hn => ?_
      have hn₀ := bandCoefficient_nonneg ps hj.le v n
      rw [Complex.norm_real, Real.norm_of_nonneg hn₀, sq]
      exact mul_le_mul_of_nonneg_left (sieve_max hj hr hp hv n hn) hn₀
    _ ≤ (100:ℝ)^v * (H/R)^v := by
      rw [← sum_mul, bandCoefficient_mass]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀
        (sum_nonneg (fun _ _ => by positivity)) hm v) (by positivity)
    _ = _ := by rw [← mul_pow, ← mul_div_assoc]

theorem primitive_sieve {C H J R P : ℝ} {ps : Finset ℕ} {F v : ℕ}
    (hc : 0 < C) (hs : LargeSieveAt C) (hf : 0 < F) (hj : 0 < J) (hr : 0 < R)
    (hp : ∀ p ∈ ps, Nat.Prime p ∧ R ≤ (p:ℝ) ∧ (p:ℝ) ≤ P)
    (hm : (∑ p ∈ ps, J / (p:ℝ)) ≤ 100) (hv : (v:ℝ)*J ≤ H) (hlen : P^v ≤ (F:ℝ)^2) :
    (∑ f ∈ Ico F (2*F), ∑ χ ∈ primitives f, ‖bandSum ps J χ‖^(2*v)) ≤
      2*C*(F:ℝ)^2 * (100*H/R)^v := by
  have hsize (n : ℕ) (hn : n ∈ bandProducts ps v) : 1 ≤ n ∧ n ≤ F^2 := by
    obtain ⟨p,hp',rfl⟩ := mem_image.mp hn
    have hi (i : Fin v) := hp _ (Fintype.mem_piFinset.mp hp' i)
    refine ⟨prod_pos (fun i _ => (hi i).1.pos),?_⟩
    have hu : ((∏ i, p i : ℕ):ℝ) ≤ P^v := by
      rw [Nat.cast_prod]
      simpa only [prod_const, card_univ, Fintype.card_fin] using
        (prod_le_prod₀ (s := univ) (f := fun i => (p i : ℝ)) (g := fun _ => P)
          (fun _ _ => Nat.cast_nonneg _) (fun i _ => (hi i).2.2))
    exact_mod_cast hu.trans hlen
  have h := hs F (F^2) hf (pow_pos hf _) (bandProducts ps v) hsize
    (fun n => (bandCoefficient ps J v n:ℂ))
  have hsq := sieve_squares hj hr (fun p h => ⟨(hp p h).1,(hp p h).2.1⟩) hm hv
  refine le_trans (le_of_eq ?_) (h.trans ?_)
  · refine sum_congr rfl fun f _ => sum_congr rfl fun χ _ => ?_
    rw [← bandSum_pow, norm_pow, ← pow_mul, mul_comm v 2]
  · rw [Nat.cast_pow, show C * ((F:ℝ)^2+(F:ℝ)^2) = 2*C*(F:ℝ)^2 by ring]
    exact mul_le_mul_of_nonneg_left hsq (by positivity)

end ShellAnalysis.V08
