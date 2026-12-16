import ShellAnalysis.Endpoint
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Paper v0.7, Corollary B.3 — dyadic Shell form

The endpoint contribution is included, and all windows are half-open on
the left. Summation by parts uses Mathlib's Möbius function and the same
Mertens function as the contour argument.
-/

noncomputable section
namespace ShellAnalysis.V07

open Real Finset Filter

def shellWeight (n : ℕ) : ℝ := √(n : ℝ) * log n

/-- The partial sum S_a(t) for integer a ≤ t ≤ b. -/
def shellSum (a t : ℕ) : ℝ :=
  ∑ n ∈ Ico (a+1) (t+1), shellWeight n * (ArithmeticFunction.moebius n : ℝ)

/-- The positive quadratic form on (a,b], written with telescoping weights. -/
def shellQ (a b : ℕ) : ℝ :=
  shellSum a b ^ 2 * (1 / (b : ℝ)^2) +
    ∑ n ∈ Ico (a+1) b, shellSum a n ^ 2 * (1 / (n : ℝ)^2 - 1 / ((n : ℝ)+1)^2)

def shellDyadic (N : ℕ) : ℝ := shellQ (N/2) N

theorem shell_weight_identity {n : ℕ} (hn : 0 < n) :
    1 / (n : ℝ)^2 - 1 / ((n : ℝ)+1)^2 =
      (2*(n : ℝ)+1) / ((n : ℝ)^2 * ((n : ℝ)+1)^2) := by
  have : 0 < (n : ℝ) := by exact_mod_cast hn
  field_simp
  ring

private theorem shellWeight_nonneg (n : ℕ) : 0 ≤ shellWeight n :=
  mul_nonneg (sqrt_nonneg _) (Real.log_natCast_nonneg _)

private theorem shellWeight_mono {n m : ℕ} (hn : 0 < n) (hnm : n ≤ m) :
    shellWeight n ≤ shellWeight m := by
  have hl : (n : ℝ) ≤ m := by exact_mod_cast hnm
  exact mul_le_mul (Real.sqrt_le_sqrt hl)
    (Real.log_le_log (by exact_mod_cast hn) hl) (Real.log_natCast_nonneg _) (sqrt_nonneg _)

private theorem prefix_mertens (n : ℕ) :
    (∑ i ∈ range (n+1), (ArithmeticFunction.moebius i : ℝ)) = mertens n := by
  unfold mertens
  rw [Nat.floor_natCast, range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < n+1),
    Finset.Ico_add_one_right_eq_Icc]
  simp

/-- Partial summation on (a,t], including the lower endpoint M(a). -/
theorem shellSum_by_parts {a t : ℕ} (hat : a < t) :
    shellSum a t = shellWeight t * mertens t - shellWeight (a+1) * mertens a -
      ∑ n ∈ Ico (a+1) t, (shellWeight (n+1) - shellWeight n) * mertens n := by
  simpa only [smul_eq_mul, Nat.succ_eq_add_one, Nat.add_sub_cancel, prefix_mertens, shellSum] using
    Finset.sum_Ico_by_parts shellWeight (fun i => (ArithmeticFunction.moebius i : ℝ))
      (Nat.succ_lt_succ hat)

theorem shellSum_le {a t : ℕ} {M : ℝ} (hat : a < t) (hM : ∀ n : ℕ,
    a ≤ n → n ≤ t → |mertens n| ≤ M) :
    |shellSum a t| ≤ 2 * shellWeight t * M := by
  have hterm (n : ℕ) (hn : a ≤ n) (hn' : n ≤ t) (w : ℝ) (hw : 0 ≤ w) :
      |w * mertens n| ≤ w * M := by
    rw [abs_mul, abs_of_nonneg hw]
    exact mul_le_mul_of_nonneg_left (hM n hn hn') hw
  have htail : |∑ n ∈ Ico (a+1) t, (shellWeight (n+1) - shellWeight n) * mertens n| ≤
      (shellWeight t - shellWeight (a+1))*M := by
    rw [← Finset.sum_Ico_sub shellWeight (show a+1 ≤ t from hat), Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
    intro n hn
    obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hn
    exact hterm n (by omega) hu.le _ (sub_nonneg.mpr (shellWeight_mono (by omega) (by omega)))
  rw [shellSum_by_parts hat]
  refine (abs_sub _ _).trans ?_
  refine (add_le_add ((abs_sub _ _).trans (add_le_add
    (hterm t hat.le le_rfl _ (shellWeight_nonneg _))
    (hterm a le_rfl hat.le _ (shellWeight_nonneg _)))) htail).trans_eq ?_
  ring

/-- The endpoint and all the interior weights add to 1/(a+1)^2. -/
theorem shellQ_le {a b : ℕ} {S : ℝ} (hab : a < b)
    (hs : ∀ t : ℕ, a < t → t ≤ b → |shellSum a t| ≤ S) :
    shellQ a b ≤ S^2 * (1/((a : ℝ)+1)^2) := by
  have hsq (t : ℕ) (h : a < t) (h' : t ≤ b) : shellSum a t ^ 2 ≤ S^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hs t h h') 2
  have hsum : (∑ n ∈ Ico (a+1) b, (1 / (n : ℝ)^2 - 1 / ((n : ℝ)+1)^2)) =
      1 / ((a : ℝ)+1)^2 - 1 / (b : ℝ)^2 := by
    have ht := Finset.sum_Ico_sub (fun n : ℕ => 1 / (n : ℝ)^2) (show a+1 ≤ b from hab)
    simp only [Nat.cast_add, Nat.cast_one, Finset.sum_sub_distrib] at ht
    rw [Finset.sum_sub_distrib]
    linarith only [ht]
  unfold shellQ
  calc
    _ ≤ S^2 * (1 / (b : ℝ)^2) +
        ∑ n ∈ Ico (a+1) b, S^2 * (1 / (n : ℝ)^2 - 1 / ((n : ℝ)+1)^2) := by
      refine add_le_add (mul_le_mul_of_nonneg_right (hsq b hab le_rfl) (by positivity))
        (Finset.sum_le_sum ?_)
      intro n hn
      obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hn
      apply mul_le_mul_of_nonneg_right (hsq n hl hu.le)
      rw [shell_weight_identity (by omega : 0 < n)]
      positivity
    _ = _ := by rw [← Finset.mul_sum, hsum]; ring

/-- Finite dyadic estimate for a uniform bound on M over the window. -/
theorem shellQ_of_mertens {N : ℕ} {W : ℝ} (hN : 2 ≤ N)
    (hM : ∀ n : ℕ, N/2 ≤ n → n ≤ N → |mertens n| ≤ √(N : ℝ) * W) :
    shellDyadic N ≤ 16 * (log N)^2 * W^2 := by
  have hp : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hnonneg := (abs_nonneg _).trans (hM N (by omega) le_rfl)
  have hsum (t : ℕ) (ht : N/2 < t) (ht' : t ≤ N) :
      |shellSum (N/2) t| ≤ 2 * shellWeight N * (√(N : ℝ) * W) := by
    refine (shellSum_le ht (fun n hn hn' => hM n hn (hn'.trans ht'))).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (shellWeight_mono (by omega) ht') (by norm_num)) hnonneg
  refine (shellQ_le (by omega : N/2 < N) hsum).trans ?_
  have hhalf : (N : ℝ) ≤ 2 * (((N/2 : ℕ) : ℝ) + 1) := by
    exact_mod_cast (show N ≤ 2*(N/2+1) by omega)
  have hs : 2 * shellWeight N * (√(N : ℝ) * W) = 2 * N * log N * W := by
    unfold shellWeight
    linear_combination 2 * log N * W * (Real.sq_sqrt hp.le)
  rw [hs, ← mul_div_assoc, mul_one, div_le_iff₀ (by positivity)]
  have hsq := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le hhalf 2)
    (by positivity : 0 ≤ 4 * (log N)^2 * W^2)
  linarith only [hsq]

/-- The logarithmic scale is increasing once log log x is at least three. -/
theorem shell_scale_mono {x y : ℝ} (hx : 1 < x) (hx' : 3 ≤ log (log x)) (hxy : x ≤ y) :
    scale (1/2) x ≤ scale (1/2) y := by
  have lx := log_pos hx
  have ly := log_pos (hx.trans_le hxy)
  have hl := log_le_log lx (log_le_log (zero_lt_one.trans hx) hxy)
  have zx : 0 < log (log x) := by linarith
  have zy := zx.trans_le hl
  have hd := Real.log_le_sub_one_of_pos (div_pos zy zx)
  rw [Real.log_div zy.ne' zx.ne', le_sub_iff_add_le, le_div_iff₀ zx] at hd
  have hdz := sub_nonneg.mpr (log_le_log zx hl)
  have hg := mul_le_mul_of_nonneg_right hx' hdz
  unfold scale
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_div (by positivity) (by positivity), Real.log_sqrt lx.le,
    Real.log_rpow zx, Real.log_div (by positivity) (by positivity), Real.log_sqrt ly.le,
    Real.log_rpow zy]
  linarith only [hd, hg]

/-- The polynomial loss in the finite estimate is absorbed by any
positive increase in the coefficient of the scale. -/
theorem shell_transfer {K C ε : ℝ} (hK : 0 < K) (hC : 0 ≤ C) (hε : 0 < ε)
    (h : ∀ᶠ x : ℝ in atTop, |mertens x| ≤ K * √x * exp (C * scale (1/2) x)) :
    ∀ᶠ N : ℕ in atTop, shellDyadic N ≤ exp ((2*C+ε) * scale (1/2) N) := by
  have hz : Tendsto (fun x : ℝ => log (log x)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hall : ∀ᶠ x : ℝ in atTop,
      1 < x ∧ 3 ≤ log (log x) ∧ log (16*K^2) ≤ log (log x) ∧
      3*log (log x) ≤ ε * scale (1/2) x ∧
      |mertens x| ≤ K * √x * exp (C * scale (1/2) x) := by
    filter_upwards [eventually_gt_atTop (1:ℝ), hz.eventually_ge_atTop 3,
      hz.eventually_ge_atTop (log (16*K^2)), h,
      (isLittleO_loglog_scale (1/2)).def (show 0 < ε/3 by positivity),
      eventually_scale_pos (1/2)] with x hx h1 h2 h3 h4 h5
    change ‖log (log x)‖ ≤ ε/3 * ‖scale (1/2) x‖ at h4
    rw [Real.norm_of_nonneg (by linarith : 0 ≤ log (log x)), Real.norm_of_nonneg h5.le] at h4
    exact ⟨hx,h1,h2,by linarith only [h4],h3⟩
  obtain ⟨n₀,hn⟩ := eventually_atTop.mp (tendsto_natCast_atTop_atTop.eventually hall)
  filter_upwards [eventually_ge_atTop (2*n₀), eventually_ge_atTop 2] with N hn₀ hN
  obtain ⟨hp,_,hc₁,hc₂,_⟩ := hn N (by omega)
  have hlog := log_pos hp
  have hm (n : ℕ) (hl : N/2 ≤ n) (hu : n ≤ N) :
      |mertens n| ≤ √(N : ℝ) * (K * exp (C * scale (1/2) N)) := by
    obtain ⟨hn1,hn2,_,_,hm⟩ := hn n (by omega)
    have hnm : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hu
    rw [mul_left_comm]
    exact hm.trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (Real.sqrt_le_sqrt hnm) (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left (shell_scale_mono hn1 hn2 hnm) hC))
          (by positivity) (by positivity)) hK.le)
  refine (shellQ_of_mertens hN hm).trans ?_
  calc
    _ = exp (log (16*K^2) + 2*log (log N) + 2*(C*scale (1/2) N)) := by
      rw [exp_add, exp_add, exp_log (by positivity), two_mul, exp_add, exp_log hlog,
        two_mul, exp_add]
      ring
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith only [hc₁, hc₂])

/-- Corollary B.3, retaining the leading constant, expressed with eventual
bounds for every positive error in place of asymptotic notation. -/
theorem shell_corollary {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop,
      |mertens x| ≤ √x * exp ((C+ε)*scale (1/2) x)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      shellDyadic N ≤ exp ((2*C+ε)*scale (1/2) N) := by
  intro ε hε
  rw [show 2*C+ε = 2*(C+ε/4)+ε/2 by ring]
  apply shell_transfer (K := 1) (by norm_num) (by positivity) (by positivity)
  simpa only [one_mul] using h (ε/4) (by positivity)

/-- The same implication at the level of an unspecified coefficient. -/
theorem shell_order (h : ∃ B K : ℝ, 0 < B ∧ 0 < K ∧ ∀ᶠ x : ℝ in atTop,
    |mertens x| ≤ K * √x * exp (B*scale (1/2) x)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      shellDyadic N ≤ exp (C * scale (1/2) N) := by
  obtain ⟨B,K,hB,hK,hM⟩ := h
  exact ⟨2*B+1, by positivity, shell_transfer hK hB.le zero_lt_one hM⟩

end ShellAnalysis.V07
