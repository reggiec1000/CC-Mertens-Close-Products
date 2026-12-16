import ShellAnalysis.PerronKernel
import Mathlib.Analysis.PSeries

/-!
# A bounded truncation error on the line c = 21/20

At height x², a bounded error suffices. Away from x use a convergent
p-series. In [x/2,2x] the half-integer convention gives distance ≥ 1/2.
This permits a constant bound even without summing a harmonic progression.
-/
noncomputable section
namespace ShellAnalysis.Truncation
open Real

def right : ℝ := 21/20

def major (x : ℝ) (n : ℕ) : ℝ :=
  20 * (n:ℝ)^(-right) + if n ∈ Finset.range (⌊2*x⌋₊ + 1) then 160 / x else 0

theorem major_nonneg {x : ℝ} (hx : 1 < x) (n : ℕ) : 0 ≤ major x n := by
  have : 0 < x := by linarith
  unfold major
  split <;> positivity

theorem sum_major {x : ℝ} (hx : 1 < x) :
    ∃ B : ℝ, HasSum (major x) B ∧
      B ≤ (∑' n : ℕ, 20 * (n:ℝ)^(-right)) + 480 := by
  have h : Summable (fun n : ℕ => 20 * (n:ℝ)^(-right)) :=
    (Real.summable_nat_rpow.mpr (show -right < -1 by norm_num [right])).mul_left _
  let s := Finset.range (⌊2*x⌋₊ + 1)
  let a := fun n : ℕ => if n ∈ s then (160:ℝ)/x else 0
  have hi : HasSum a (∑ n ∈ s, a n) :=
    hasSum_sum_of_ne_finset_zero fun n hn => by simp [a, hn]
  refine ⟨_, h.hasSum.add hi, add_le_add le_rfl ?_⟩
  have hx' := zero_lt_one.trans hx
  rw [Finset.sum_congr rfl (show ∀ n ∈ s, a n = 160/x from fun n hn => by simp [a, hn]),
    Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc, div_le_iff₀ hx']
  unfold s
  rw [Finset.card_range, Nat.cast_add, Nat.cast_one]
  linarith [Nat.floor_le (show 0 ≤ 2*x by positivity)]

theorem half_gap {x : ℝ} (hh : ∃ j : ℕ, x = (j:ℝ)+1/2) (n : ℕ) :
    1/2 ≤ |x - n| := by
  obtain ⟨j, rfl⟩ := hh
  rcases le_or_gt n j with h|h
  · exact le_trans (by linarith [show (n:ℝ) ≤ j from Nat.cast_le.mpr h]) (le_abs_self _)
  · have h' : (j:ℝ)+1 ≤ n := by exact_mod_cast (Nat.succ_le_of_lt h)
    exact le_trans (by linarith) (neg_le_abs _)

theorem far {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : 2*y ≤ x ∨ 2*x ≤ y) :
    1/2 ≤ |log (x/y)| := by
  have aux {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hle : 2*b ≤ a) :
      1/2 ≤ log a - log b := by
    have h' := log_le_sub_one_of_pos (div_pos hb ha)
    rw [log_div hb.ne' ha.ne'] at h'
    have h'' : b/a ≤ 1/2 := (div_le_iff₀ ha).mpr (by linarith)
    linarith
  rw [log_div hx.ne' hy.ne']
  rcases h with h|h
  · exact (aux hx hy h).trans (le_abs_self _)
  exact le_trans (by linarith [aux hy hx h]) (neg_le_abs _)

theorem error_major {x : ℝ} (hx : 1 < x) (hh : ∃ j : ℕ, x = (j:ℝ)+1/2)
    {n : ℕ} (hn : 0 < n) :
    10 * exp (right * log (x/n)) / (x^2 * |log (x/n)|) ≤ major x n := by
  have hx' := zero_lt_one.trans hx
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hc : 0 < right := by norm_num [right]
  rw [mul_comm right, ← Real.rpow_def_of_pos (div_pos hx' hn')]
  by_cases hfar : 2*(n:ℝ) ≤ x ∨ 2*x ≤ (n:ℝ)
  · have hlog := far hx' hn' hfar
    have h₁ : x^right ≤ x^2 := by
      rw [← Real.rpow_two]; exact Real.rpow_le_rpow_of_exponent_le hx.le (by norm_num [right])
    have h₂ : 0 ≤ (if n ∈ Finset.range (⌊2*x⌋₊ + 1) then 160/x else 0) := by
      split <;> positivity
    apply le_trans _ (le_add_of_nonneg_right h₂)
    rw [Real.div_rpow hx'.le hn'.le, Real.rpow_neg hn'.le, div_eq_mul_inv (x ^ right)]
    rw [div_le_iff₀ (mul_pos (by positivity) (by linarith : 0 < |log (x/n)|))]
    have h₃ := mul_le_mul (show x^right ≤ x^2 from h₁) hlog (by norm_num) (by positivity)
    linarith only [mul_le_mul_of_nonneg_right h₃ (inv_nonneg.mpr
      (Real.rpow_nonneg hn'.le right))]
  push Not at hfar
  have hl := abs_log_div_ge hx' hn' hfar.2.le
  have hsmall := (div_le_iff₀ (by positivity)).mp hl
  have hlog : 1/2 ≤ |log (x/n)| * (2*x) := (half_gap hh n).trans hsmall
  have hp : 0 < |log (x/n)| := pos_of_mul_pos_left (by linarith : 0 < |log (x/n)| * (2*x))
    (by positivity)
  have hpow : (x/n)^right ≤ 4 := calc
    _ ≤ (2:ℝ)^right := Real.rpow_le_rpow (by positivity)
      ((div_le_iff₀ hn').mpr hfar.1.le) hc.le
    _ ≤ (2:ℝ)^(2:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num [right])
    _ = _ := by norm_num
  have hmem : n ∈ Finset.range (⌊2*x⌋₊+1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hfar.2.le))
  rw [major, ite_eq_left hmem]
  apply le_trans _ (le_add_of_nonneg_left (by positivity))
  rw [div_le_div_iff₀ (by positivity) hx']
  linarith only [mul_le_mul_of_nonneg_right hpow hx'.le, mul_le_mul_of_nonneg_right hlog hx'.le]

end ShellAnalysis.Truncation
