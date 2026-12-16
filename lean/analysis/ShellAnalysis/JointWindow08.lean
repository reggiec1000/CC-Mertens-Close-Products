import ShellAnalysis.JointDiagonal08
import ShellAnalysis.JointFlatten08

/-! # Paper 1, §6.2. Bound the unequal products by a single integer sum

Use the separate band ceilings to localize first. Only then enlarge
the set of primes and drop the restrictions on the ordered slots. -/
noncomputable section
namespace ShellAnalysis.V08
open Finset V07 Real MeasureTheory

variable {n : ℕ} {ps : Fin n → Finset ℕ} {S : Finset ℕ} {r : Fin n → ℕ}
  {β : ℕ → ℂ} {B T D : ℝ}

theorem joint_weight_le (hb : ∀ i, ∀ p ∈ ps i, ‖β p‖ ≤ B)
    {p : ∀ i, Fin (r i) → ℕ} (hp : p ∈ jointTuples ps r) :
    ‖jointWeight β p‖^2 ≤ (B^2)^(∑ i, r i) * (1 / (jointProd p:ℝ)) := by
  have hslot (i) (j : Fin (r i)) : ‖scaled β (p i j)‖^2 ≤ B^2 * (1/(p i j:ℝ)) := by
    have h := hb i (p i j) (Fintype.mem_piFinset.mp (Fintype.mem_piFinset.mp hp i) j)
    rw [scaled,norm_div,Complex.norm_real,Real.norm_of_nonneg (sqrt_nonneg _),
      div_pow,sq_sqrt (Nat.cast_nonneg _),← mul_div_assoc,mul_one]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h 2) (Nat.cast_nonneg _)
  calc
    _ = ∏ i, ∏ j, ‖scaled β (p i j)‖^2 := by simp only [jointWeight,norm_prod,← prod_pow]
    _ ≤ ∏ i, ∏ j, B^2 * (1/(p i j:ℝ)) := prod_le_prod₀
      (fun _ _ => prod_nonneg fun _ _ => sq_nonneg _)
      (fun i _ => prod_le_prod₀ (fun _ _ => sq_nonneg _) (fun j _ => hslot i j))
    _ = _ := by
      simp only [prod_mul_distrib, prod_const,card_univ,Fintype.card_fin,Finset.prod_pow_eq_pow_sum,
        prod_div_distrib,one_pow,jointProd,Nat.cast_prod]

theorem joint_unequal (hp : ∀ i, ∀ p ∈ ps i, Nat.Prime p)
    (hd : Pairwise (fun i j => Disjoint (ps i) (ps j)))
    (hs : ∀ i, ps i ⊆ S) (hb : ∀ i, ∀ p ∈ ps i, ‖β p‖ ≤ B) (r : Fin n → ℕ) (D : ℝ) :
    (∑ N ∈ jointSupport ps r, ‖jointAmplitude ps r β N‖^2 *
      ((neighbours (jointSupport ps r) D N).card:ℝ)) ≤
      (∏ i, ((r i).factorial:ℝ)) * ((B^2)^(∑ i, r i) * nearbyWeight S (∑ i, r i) D) := by
  let R := ∑ i, r i
  let card (N : ℕ) : ℝ := (neighbours (bandProducts S R) D N).card
  let w (N : ℕ) := (1/(N:ℝ))*card N
  have hs' (N : ℕ) : ((neighbours (jointSupport ps r) D N).card:ℝ) ≤ card N :=
    Nat.cast_le.mpr (card_le_card fun _ h =>
      mem_filter.mpr ⟨joint_subset r hs (mem_filter.mp h).1,(mem_filter.mp h).2⟩)
  have hn (N) : 0 ≤ card N := Nat.cast_nonneg _
  have he : nearbyWeight S R D = ∑ p ∈ bandTuples S R, w (∏ i, p i) := by
    rw [nearbyWeight_tuples]
    refine sum_congr rfl fun p _ => ?_
    rw [prod_div_distrib,prod_const_one,← Nat.cast_prod]
  refine (joint_charged r β hp hd (fun N => ((neighbours (jointSupport ps r) D N).card:ℝ))
    (fun _ => Nat.cast_nonneg _)).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [he]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (joint_flat_sum r hs w (fun N => mul_nonneg (by positivity) (hn N))) (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun p h => ?_
  unfold w
  rw [← mul_assoc]
  exact mul_le_mul (joint_weight_le hb h) (hs' _) (Nat.cast_nonneg _) (by positivity)

theorem joint_integral {μ : Measure ℝ} [IsFiniteMeasure μ] {A : ℝ}
    (ha : 0 < A) (ht : 0 < T) (h : Majorant μ A T)
    (hp : ∀ i, ∀ p ∈ ps i, Nat.Prime p)
    (hd : Pairwise (fun i j => Disjoint (ps i) (ps j)))
    (hs : ∀ i, ps i ⊆ S) (hb : ∀ i, ∀ p ∈ ps i, ‖β p‖ ≤ B)
    (hnear : ∀ N ∈ jointSupport ps r, ∀ M ∈ jointSupport ps r,
      |log (N:ℝ)-log (M:ℝ)| ≤ 1/T → |(N:ℝ)-M| ≤ D) :
    (∫ t in Set.Icc T (2*T), ∏ i, ‖∑ p ∈ ps i, scaled β p * wave p t‖^(2*r i)) / T ≤
      A * ((∏ i, ((r i).factorial:ℝ)) *
        ((∏ i, (∑ p ∈ ps i, ‖β p‖^2/(p:ℝ))^(r i)) +
          (B^2)^(∑ i, r i) * nearbyWeight S (∑ i, r i) D)) := by
  have he (t : ℝ) :
      (∏ i, ‖∑ p ∈ ps i, scaled β p * wave p t‖^(2*r i)) =
      ‖∑ N ∈ jointSupport ps r, jointAmplitude ps r β N * wave N t‖^2 := by
    rw [← joint_expand ps r β t hp, norm_prod, ← prod_pow]
    exact prod_congr rfl fun i _ => by rw [norm_pow, ← pow_mul, Nat.mul_comm]
  simp_rw [he]
  refine (localized_sum _ _ ht h).trans (mul_le_mul_of_nonneg_left
    ((joint_window _ _ hnear).trans ?_) ha.le)
  rw [mul_add]
  exact add_le_add (by rw [← prod_mul_distrib]; exact joint_diagonal r β hp hd)
    (joint_unequal hp hd hs hb r D)

end ShellAnalysis.V08
