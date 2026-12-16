import ShellAnalysis.Shell07

/-! # Paper 1, §8.2. Passing from half-integers to real endpoints

Replacing x by ⌊x⌋+1/2 preserves the sum. Once both arguments are
large, even doubling x adds at most one to the logarithmic scale.
The resulting constant factor fits into any positive exponent slack.
-/
namespace ShellAnalysis.V08
open Real Filter

private theorem double_scale {x : ℝ} (hx : 1 < x) (hz : 3 ≤ log (log x)) :
    scale (1/2) (2*x) ≤ scale (1/2) x + 1 := by
  have hx₀ := zero_lt_one.trans hx
  have hx₁ := log_pos hx
  have hz₀ : 0 < log (log x) := by linarith only [hz]
  have hm := log_le_log hx₁ (log_le_log hx₀ (by linarith : x ≤ 2*x))
  have hs : √(log (2*x)) ≤ √(log x)+1 := by
    rw [sqrt_le_iff, log_mul (by norm_num) hx₀.ne']
    refine ⟨by positivity,?_⟩
    linarith only [sq_sqrt hx₁.le, sqrt_nonneg (log x),
      log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hd := one_le_rpow (by linarith only [hz] : 1 ≤ log (log x))
    (by norm_num : (0:ℝ) ≤ 1+1/2)
  unfold scale
  calc
    _ ≤ (√(log x)+1) / (log (log x))^(1+(1:ℝ)/2) :=
      div_le_div₀ (by positivity) hs (rpow_pos_of_pos hz₀ _)
        (rpow_le_rpow hz₀.le hm (by norm_num))
    _ ≤ _ := by
      rw [add_div]
      exact add_le_add le_rfl ((div_le_one (zero_lt_one.trans_le hd)).mpr hd)

theorem sharp_endpoint {C ε : ℝ} (hc : 0 < C) (he : 0 < ε)
    (h : ∀ᶠ x : ℝ in atTop, (∃ n : ℕ, x = (n:ℝ)+1/2) →
      |mertens x| ≤ √x * exp (C * scale (1/2) x)) :
    ∀ᶠ x : ℝ in atTop, |mertens x| ≤ √x * exp ((C+ε) * scale (1/2) x) := by
  have hz : Tendsto (fun x : ℝ => log (log x)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_log_atTop
  obtain ⟨x₀,hx₀⟩ := eventually_atTop.mp
    ((h.and (eventually_gt_atTop (1:ℝ))).and (hz.eventually_ge_atTop 3))
  filter_upwards [eventually_ge_atTop (x₀+1),eventually_gt_atTop (1:ℝ),
    hz.eventually_ge_atTop 3,(tendsto_scale_atTop (1/2)).eventually_ge_atTop
      ((log 2+C)/ε)] with x hx₁ hx hzx hs
  let y := (⌊x⌋₊:ℝ)+1/2
  have hxpos := zero_lt_one.trans hx
  have hy₀ : x₀ ≤ y := by unfold y; linarith only [hx₁,Nat.lt_floor_add_one x]
  obtain ⟨⟨hhalf,hy⟩,hzy⟩ := hx₀ y hy₀
  have hyx : y ≤ 2*x := by unfold y; linarith only [hx,Nat.floor_le hxpos.le]
  have hscale := (V07.shell_scale_mono hy hzy hyx).trans (double_scale hx hzx)
  have hr : √y ≤ √x * 2 := by
    rw [sqrt_le_iff, mul_pow, sq_sqrt hxpos.le]
    exact ⟨by positivity,by linarith only [hyx,hx]⟩
  have hex : log 2 + C * scale (1/2) y ≤ (C+ε) * scale (1/2) x := by
    linarith only [mul_le_mul_of_nonneg_left hscale hc.le,(div_le_iff₀ he).mp hs]
  calc
    _ = |mertens y| := congrArg abs (mertens_half x).symm
    _ ≤ √y * exp (C * scale (1/2) y) := hhalf ⟨⌊x⌋₊,rfl⟩
    _ ≤ (√x * 2) * exp (C * scale (1/2) y) :=
      mul_le_mul_of_nonneg_right hr (exp_pos _).le
    _ = √x * exp (log 2 + C * scale (1/2) y) := by
      rw [exp_add,exp_log (by norm_num : (0:ℝ) < 2),mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (exp_le_exp.mpr hex) (sqrt_nonneg _)

end ShellAnalysis.V08
