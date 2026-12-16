import ShellAnalysis.PasData08
import ShellAnalysis.BandOrder08
import Mathlib.Data.Nat.Choose.Basic

/-! # Paper 1, §6.1. Normalizing the three sequences

Inside a bin (M, 2M] each product has at most i! representations
and each has weight at most 1/M. Scaling the three sequences before
taking absolute values keeps the cancellation within each modulus.
-/
noncomputable section
namespace ShellAnalysis.V08
open Finset V07 Real

private theorem pas_unit {ps A : Finset ℕ} {k : ℕ} {M : ℝ}
    (hp : ∀ p ∈ ps, Nat.Prime p) (hm : 0 < M)
    (ha : PasInterval A M) (hsub : A ⊆ bandProducts ps k) :
    ∀ n ∈ A, ‖pasBand ps k n / (((k.factorial:ℝ)/M : ℝ):ℂ)‖ ≤ 1 := by
  intro n hn
  have hk : (0:ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hmn := (ha n hn).1
  have hcount := band_orderings hp (hsub hn)
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    div_le_one (by positivity), pasBand, Complex.norm_real,
    Real.norm_of_nonneg (bandCoefficient_nonneg ps zero_le_one k n)]
  let S := (bandTuples ps k).filter fun p => (∏ i, p i) = n
  calc
    bandCoefficient ps 1 k n ≤ ∑ _p ∈ S, 1/M := by
      refine sum_le_sum fun p h => ?_
      have he : (∏ i, p i) = n := (mem_filter.mp h).2
      rw [prod_div_distrib, prod_const_one, ← Nat.cast_prod, he]
      exact div_le_div_of_nonneg_left zero_le_one hm hmn.le
    _ = S.card / M := by rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]
    _ ≤ _ := div_le_div_of_nonneg_right (Nat.cast_le.mpr hcount) hm.le

private theorem pas_entry (m n l z : ℂ) {a b c : ℂ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    m * n * l * z = a * b * c * (m/a * (n/b) * (l/c) * z) := by
  calc
    _ = (a * (m/a)) * (b * (n/b)) * (c * (l/c)) * z := by
      rw [mul_div_cancel₀ _ ha, mul_div_cancel₀ _ hb, mul_div_cancel₀ _ hc]
    _ = _ := by ring

private theorem pas_scale (A B C D : Finset ℕ) (α β γ : ℕ → ℂ)
    (L : ℝ) (t : ℤ) {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    pasSum A B C D α β γ L t =
      (a*b*c) * pasSum A B C D (fun n => α n / (a:ℂ))
        (fun n => β n / (b:ℂ)) (fun n => γ n / (c:ℂ)) L t := by
  have ha' : (a:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hb' : (b:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
  have hc' : (c:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  unfold pasSum
  rw [mul_sum]
  refine sum_congr rfl fun d _ => ?_
  rw [← Real.norm_of_nonneg (by positivity : 0 ≤ a*b*c), ← Complex.norm_real,
    ← norm_mul, Complex.ofReal_mul, Complex.ofReal_mul]
  apply congrArg (fun z : ℂ => ‖z‖)
  rw [mul_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun l _ => pas_entry _ _ _ _ ha' hb' hc'

private theorem pas_factorials (i j k : ℕ) :
    (i.factorial:ℝ)*j.factorial*k.factorial ≤ (i+j+k).factorial := by
  have h (a b : ℕ) : a.factorial * b.factorial ≤ (a+b).factorial :=
    Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add a b)
  exact_mod_cast (Nat.mul_le_mul_right k.factorial (h i j)).trans (h (i+j) k)

theorem pas_coefficients {ps A B C D : Finset ℕ} {i j k : ℕ} {M N P X : ℝ} {L : ℝ} {t : ℤ}
    (hp : ∀ p ∈ ps, Nat.Prime p) (hm : 0 < M) (hn : 0 < N) (ho : 0 < P)
    (ha : PasInterval A M) (hb : PasInterval B N) (hc : PasInterval C P)
    (ha' : A ⊆ bandProducts ps i) (hb' : B ⊆ bandProducts ps j) (hc' : C ⊆ bandProducts ps k)
    (hx : 0 ≤ X)
    (h : ∀ α β γ : ℕ → ℂ, (∀ n ∈ A, ‖α n‖ ≤ 1) → (∀ n ∈ B, ‖β n‖ ≤ 1) →
      (∀ n ∈ C, ‖γ n‖ ≤ 1) → pasSum A B C D α β γ L t ≤ (M*N*P)*X) :
    pasSum A B C D (pasBand ps i) (pasBand ps j) (pasBand ps k) L t ≤
      ((i+j+k).factorial:ℝ) * X := by
  have hpos (r : ℕ) : (0:ℝ) < r.factorial := Nat.cast_pos.mpr (Nat.factorial_pos r)
  have hA := div_pos (hpos i) hm
  have hB := div_pos (hpos j) hn
  have hC := div_pos (hpos k) ho
  rw [pas_scale A B C D _ _ _ L t hA hB hC]
  refine (mul_le_mul_of_nonneg_left
    (h _ _ _ (pas_unit hp hm ha ha') (pas_unit hp hn hb hb') (pas_unit hp ho hc hc'))
    (mul_nonneg (mul_nonneg hA.le hB.le) hC.le)).trans ?_
  rw [← mul_assoc, div_mul_div_comm, div_mul_div_comm,
    div_mul_cancel₀ _ (show M*N*P ≠ 0 by positivity)]
  exact mul_le_mul_of_nonneg_right (pas_factorials i j k) hx

end ShellAnalysis.V08
