import ShellAnalysis.PasRanges08
import ShellAnalysis.PasBoxes08
import ShellAnalysis.PasCost08
import ShellAnalysis.ShiftResidue08

/-! # Paper 1, §6.1. Large-conductor discrepancy from Pascadi

All choices are made before the height, including the two positive
exponents and the buffer r for the bin endpoints. The final estimate
is uniform in the allowed order, level and signed shift. -/
noncomputable section
namespace ShellAnalysis.V08
open Real Filter Finset V07

private theorem pas_order_close {H m r C : ℝ} {k : ℕ}
    (hh : 0 < H) (hj : 0 < log H) (hm : 0 < m)
    (hr : 0 < r) (hc : C/r ≤ log H) (hk : |(k:ℝ)-m| ≤ C*m/log H) :
    |(k:ℝ)*(H/m)-H| ≤ r*H := by
  have hk' : |(k:ℝ)-m| ≤ r*m := hk.trans ((div_le_iff₀ hj).mpr
    (by linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hr).mp hc) hm.le]))
  have hma := mul_div_cancel₀ H hm.ne'
  have ha := (div_pos hh hm).le
  rw [abs_le]
  obtain ⟨h₁,h₂⟩ := abs_le.mp hk'
  constructor <;> linarith only [mul_le_mul_of_nonneg_right h₁ ha,
    mul_le_mul_of_nonneg_right h₂ ha,hma,congrArg (fun y : ℝ => r*y) hma]

theorem discrepancy_of_pascadi (hp : Pascadi) : ShiftDiscrepancy := by
  intro K l u η C _ hl _ he he' _
  obtain ⟨θ,hθ,ht⟩ := exists_between he'
  have ht₀ := he.trans hθ.le
  obtain ⟨e,δ,W,q,he₀,he₁,hd,hw,hq,hboxes⟩ := pas_boxes hp ht₀ ht
  let g := min (δ/2) (e/4)
  have hg : 0 < g := lt_min (by positivity) (by positivity)
  let r := min (min (q/6) (e/6)) (1/100)
  have hr : 0 < r := by unfold r; positivity
  have h₀ : r ≤ 1/100 := min_le_right _ _
  have hr' : r ≤ 1/10 := by linarith only [h₀]
  have hrq : 6*r ≤ q := by
    have h : r ≤ q/6 := (min_le_left _ _).trans (min_le_left _ _)
    linarith only [h]
  have hre : 6*r ≤ e := by
    have h : r ≤ e/6 := (min_le_left _ _).trans (min_le_right _ _)
    linarith only [h]
  let μ := 1-θ-10*e
  let ν := 2*θ-1+20*e
  have hμ : 6*r ≤ μ := by unfold μ; linarith only [h₀,he₁,ht₀,ht]
  have hν : 6*r ≤ ν := by unfold ν; linarith only [hre,he₀,ht₀]
  have hs : μ+μ+ν = 1 := by unfold μ ν; ring
  refine ⟨θ,e/2,g/2,hθ,ht,by positivity,by linarith only [he₁,ht₀],by positivity,?_⟩
  filter_upwards [hboxes,shift_scale (K := K) (u := u) (C := C) hl hr hr',
    eventually_ge_atTop (1/r), (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).eventually_ge_atTop (1/r),
    tendsto_log_atTop.eventually_ge_atTop W, tendsto_log_atTop.eventually_ge_atTop (C/r),
    tendsto_log_atTop.eventually_ge_atTop (2*u/δ), tendsto_log_atTop.eventually_ge_atTop (60*u/g)]
    with H hbox hscale hH hlow hW hC hδ hcost
  intro m hm _ hξ k hk t hshift
  have hm' : H^(1/3:ℝ) ≤ (m:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hm)
  have hmr := (div_le_iff₀ hr).mp (hlow.trans hm')
  have hm₀ := (by positivity : 0 < 1/r).trans_le (hlow.trans hm')
  have hh := (by positivity : 0 < 1/r).trans_le hH
  have ha := div_pos hh hm₀
  have hrH : 1 ≤ r*H := by rw [mul_comm]; exact (div_le_iff₀ hr).mp hH
  have hsmall : H/m ≤ r*H := (div_le_iff₀ hm₀).mpr
    (by linarith only [mul_le_mul_of_nonneg_right hmr hh.le])
  obtain ⟨s,_,hp',horder⟩ := hscale m hm' hξ
  have hj : 0 < log H := by linarith only [s.large]
  have hkc := pas_order_close hh hj hm₀ hr hC hk
  obtain ⟨i,j,heq,hi,hj'⟩ := pas_orders hm₀ ha s.length hsmall
    (by linarith only [hμ,hr] : 0 < μ) hν hs hkc
  have hA := pas_products hh hrH hr' hμ (by unfold μ; linarith only [ht₀,he₀]) hp' hi
  have hB := pas_products hh hrH hr' hν (by linarith only [hs,hμ,hr]) hp' hj'
  have hD := pas_moduli (ps := edgePool K H m) hh hrH hsmall
    (by linarith only [h₀,ht₀] : 6*r ≤ θ)
  obtain ⟨ht',hb⟩ := pas_shift hh hj hm₀ hξ.2 (by linarith only [he'] : η ≤ 1)
    (show 2*u ≤ δ*log H by rw [mul_comm δ]; exact (div_le_iff₀ hd).mp hδ) hshift
  have h := hbox r hr' hrH hrq _ _ (fun p h => (hp' p h).1) i j hA hB hD t ht' hb
  rw [heq] at h
  exact h.trans (pas_cost s hw hW (horder k hk).2 hξ.2
    (show 60*u ≤ g*log H by rw [mul_comm g]; exact (div_le_iff₀ hg).mp hcost))

end ShellAnalysis.V08
