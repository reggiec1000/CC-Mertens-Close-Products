import ShellAnalysis.Dispersion07

/-! # Paper 1, §6.1. Transferring exponents to the actual box volume

The logarithms of the three side lengths and of the modulus are first
measured in units of H. Replacing H by log(MNL) costs at most a factor
of eight in the exponent errors and leaves room in Lemma 6.2.
-/
namespace ShellAnalysis.V08
open Real Filter V07

private theorem pas_log_width {Y H μ e : ℝ} (hH : 0 < H)
    (h : |log Y/H - μ| ≤ e/1000) :
    -(e/1000)*H ≤ log Y - μ*H ∧ log Y - μ*H ≤ e/1000*H := by
  obtain ⟨a,b⟩ := abs_le.mp h
  rw [le_sub_iff_add_le, le_div_iff₀ hH] at a
  rw [sub_le_iff_le_add, div_le_iff₀ hH] at b
  constructor <;> linarith only [a,b]

private theorem pas_rescale {Y H μ e x : ℝ} (hH : 0 < H)
    (he : 0 < e) (hμ : 0 ≤ μ) (hμ' : μ ≤ 1)
    (hx : H/2 ≤ log x) (hx' : |log x-H| ≤ 3*e/1000*H)
    (hY : |log Y/H - μ| ≤ e/1000) :
    |log Y/log x - μ| ≤ e/100 := by
  have hlog : 0 < log x := by linarith only [hx,hH]
  obtain ⟨a,b⟩ := pas_log_width hH hY
  obtain ⟨c,d⟩ := abs_le.mp hx'
  have h₁ := mul_le_mul_of_nonneg_left c hμ
  have h₂ := mul_le_mul_of_nonneg_left d hμ
  have h₃ := mul_le_mul_of_nonneg_right hμ' (mul_nonneg he.le hH.le)
  have h₄ := mul_le_mul_of_nonneg_left hx he.le
  rw [abs_le,le_sub_iff_add_le,le_div_iff₀ hlog,sub_le_iff_le_add,div_le_iff₀ hlog]
  constructor <;> linarith only [a,b,h₁,h₂,h₃,h₄,mul_pos he hH]

private theorem pas_exp_bound {H x b : ℝ} (hx : 0 < x) (hb : 0 < b)
    (hs : H/2 ≤ log x) : exp (b/2*H) ≤ x^b := by
  rw [rpow_def_of_pos hx,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right hs hb.le]

/-- One tolerance works for all seven inequalities, all spectral parameters,
the conductor cutoff and the size of the shift. -/
theorem pas_geometry {θ e δ : ℝ} (ht : 1/2 ≤ θ) (he : 0 < e)
    (he' : 1000*e < 66/107 - θ) (hd : 0 < δ) :
    ∃ q : ℝ, 0 < q ∧ ∀ᶠ H : ℝ in atTop, ∀ M N L R : ℝ,
      0 < M → 0 < N → 0 < L → 0 < R →
      |log M/H - (1-θ-10*e)| ≤ q → |log N/H - (1-θ-10*e)| ≤ q →
      |log L/H - (2*θ-1+20*e)| ≤ q → |log R/H - θ| ≤ q →
      let x := M*N*L
      2 < M ∧ 2 < N ∧ 2 < L ∧ 2 < R ∧ 2 < x ∧ H/2 ≤ log x ∧ log x ≤ 2*H ∧
      exp (e/2*H) ≤ x^e ∧ exp (δ/2*H) ≤ x^δ ∧
      (∀ v : ℝ, 0 ≤ v → v ≤ 7/32 → PascadiBox x e v N L R) := by
  refine ⟨e/1000,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ), eventually_gt_atTop (log 2/e)] with H hH hlarge
  intro M N L R hm hn hl hr hM hN hL hR x
  have hlog := (div_lt_iff₀ he).mp hlarge
  have hside {Y μ : ℝ} (hY : 0 < Y) (hμ : 2*e ≤ μ) (h : |log Y/H - μ| ≤ e/1000) :
      2 < Y := by
    apply (log_lt_log_iff (by norm_num) hY).mp
    linarith only [(pas_log_width hH h).1,mul_le_mul_of_nonneg_right hμ hH.le,hlog,mul_pos he hH]
  have hA : 2*e ≤ 1-θ-10*e := by linarith only [he,he']
  have hB : 2*e ≤ 2*θ-1+20*e := by linarith only [ht,he]
  have hC : 2*e ≤ θ := by linarith only [ht,he']
  have hx : 0 < x := by unfold x; positivity
  have hxlog : log x = log M + log N + log L := by
    rw [show x = M*N*L from rfl,log_mul (by positivity) hl.ne',log_mul hm.ne' hn.ne']
  obtain ⟨ma,mb⟩ := pas_log_width hH hM
  obtain ⟨na,nb⟩ := pas_log_width hH hN
  obtain ⟨la,lb⟩ := pas_log_width hH hL
  have herr : |log x-H| ≤ 3*e/1000*H := by
    rw [abs_le]
    constructor <;> linarith only [ma,mb,na,nb,la,lb,hxlog]
  have he₁ : e < 1/2 := by linarith only [ht,he']
  have hs : H/2 ≤ log x := by
    linarith only [(abs_le.mp herr).1,mul_le_mul_of_nonneg_right he₁.le hH.le,hH]
  have hs' : log x ≤ 2*H := by
    linarith only [(abs_le.mp herr).2,mul_le_mul_of_nonneg_right he₁.le hH.le,hH]
  have hx' : 2 < x := (log_lt_log_iff (by norm_num) hx).mp (by
    linarith only [hlog,hs,mul_le_mul_of_nonneg_left he₁.le hH.le])
  refine ⟨hside hm hA hM,hside hn hA hN,hside hl hB hL,hside hr hC hR,hx',hs,hs',
    pas_exp_bound hx he hs,pas_exp_bound hx hd hs,?_⟩
  intro v _ hv
  have hbox := pascadi_box ht he he' hv (show 1 < x by linarith only [hx'])
    (pas_rescale hH he (by linarith only [hA,he]) (by linarith only [ht,he]) hs herr hN)
    (pas_rescale hH he (by linarith only [hB,he]) (by linarith only [he',he]) hs herr hL)
    (pas_rescale hH he (by linarith only [ht]) (by linarith only [he',he]) hs herr hR)
  have hid {Y : ℝ} (hy : 0 < Y) : x^(log Y/log x) = Y := by
    have h₀ : 0 < log x := by linarith only [hs,hH]
    rw [rpow_def_of_pos hx,mul_div_cancel₀ _ h₀.ne',exp_log hy]
  rwa [hid hn,hid hl,hid hr] at hbox

end ShellAnalysis.V08
