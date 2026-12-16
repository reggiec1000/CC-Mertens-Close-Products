import ShellAnalysis.SharpSummation08
import ShellAnalysis.SharpCoarse08
import ShellAnalysis.SharpOutside08
import ShellAnalysis.SharpRatio08
import ShellAnalysis.SharpTail08

/-! # Paper 1, §8.1(ii). From the sharp probability bound to the first moment

Take the compact rectangle from the coarse bound before fixing the
error allowed in the sharp tail. In particular no uniformity as the
rectangle grows or as η approaches its endpoint is assumed. -/
noncomputable section
namespace ShellAnalysis.V08
open Real Filter Set MeasureTheory

private theorem coarse_threshold {A m : ℝ} (ha : 1 ≤ A) (hm : 0 ≤ m) (Y H : ℝ) :
    m*(log m + max (log (Y/H)) 0 + 3) ≤ binHeight A Y H m :=
  mul_le_mul_of_nonneg_left (by linarith) hm

theorem first_moment_of_edge (rh : RiemannHypothesis) (h21 : Lemma21)
    (h2 : V07.LongMoments) {b A v η : ℝ} (hb : 0 < b)
    (ha : 1 ≤ A) (hv : 0 < v) (hη : 0 < η) (htail : EdgeTail b A v η) :
    FirstMomentAt b (2*v*exp (A-1)/η) := by
  obtain ⟨c,D,hc,hcoarse⟩ := coarse_blocks h21 h2 hb
  apply moment_of_levels rh hb ha (by positivity)
  intro δ hd
  obtain ⟨l,u,hl,hu,hout⟩ := outside_cost (D := D) (A := A) hc hd
  obtain ⟨H₀,h₀⟩ := eventually_atTop.mp hout
  have hu₀ := hl.trans_le hu
  let ε := δ/32 / (u/l)
  have he : 0 < ε := by unfold ε; positivity
  have he' : u/l*ε ≤ δ/32 := (mul_div_cancel₀ _ (by positivity : u/l ≠ 0)).le
  have ht : Tendsto (fun x : ℝ => (log x)^(1/3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/3)).comp tendsto_log_atTop
  filter_upwards [hcoarse, htail l u ε hl hu he, central_ratio hb hu₀,
    scaled_height_size hb, tendsto_log_atTop.eventually_gt_atTop 1,
    ht.eventually_ge_atTop H₀, ht.eventually_gt_atTop 1] with x hblock hedge hr hY hL hh h₁
  intro T hT hlo hhi
  let H := log T
  let Y := sharpHeight b x
  let Z := log (log x)
  have hh' : 1 < H := h₁.trans_le hlo
  have hp := zero_lt_one.trans hh'
  have hy : 0 < Y := by unfold Y; linarith [hY.1]
  have hz : 0 < Z := log_pos hL
  have hj : Z/3 ≤ log H := by
    have h := log_le_log (rpow_pos_of_pos (zero_lt_one.trans hL) _) hlo
    rw [log_rpow (zero_lt_one.trans hL)] at h
    unfold Z H
    linarith
  obtain ⟨htop,hraw⟩ := hblock T hT hlo
  constructor
  · intro t hmem
    exact (htop t hmem).trans (coarse_threshold ha (by positivity) Y H)
  intro m hm₀ hm₁
  have hm : H^(1/3:ℝ) ≤ (m:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hm₀)
  have hmp := (rpow_pos_of_pos hp _).trans_le hm
  have hm' : (m:ℝ) ≤ 2*H/log H :=
    (Nat.cast_le.mpr hm₁.le).trans (Nat.floor_le (div_nonneg (by positivity) (log_pos hh').le))
  rcases le_or_gt (binHeight A Y H m - V07.cappedRate c D H m) (δ/4*(Y/Z^3)) with h|h
  · refine ⟨V07.cappedRate c D H m, ?_, h.trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity))⟩
    refine le_trans ?_ (hraw m hm hm')
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro t ht'
    exact (coarse_threshold ha hmp.le Y H).trans_lt ht'
  · obtain ⟨hbig,hξ,hs⟩ := h₀ H (hh.trans hlo) Y Z m hy hz hj hmp hm' h
    refine ⟨edgeRate v η ε H m, ?_, sharp_edge_cost hv hη he hd hh' hmp hbig hz
      (hr H hh' hhi hs.2) hl hξ.2 hs.1 he'⟩
    have hpos := log_nonneg ((one_le_div hp).mpr hbig.le)
    have hbound := hedge T hT hlo hhi m hm₀ hm₁ hξ hs
    unfold binHeight
    rw [max_eq_left hpos]
    exact hbound

end ShellAnalysis.V08
