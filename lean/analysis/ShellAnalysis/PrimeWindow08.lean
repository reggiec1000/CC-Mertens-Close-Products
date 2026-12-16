import ShellAnalysis.TaperInputs08

/-! # Paper 1, §6. Uniform parameters at the prime edge

The filter only restricts the height. Thus a limit along this filter
is uniform in both varying parameters on the whole specified rectangle.
-/
noncomputable section
namespace ShellAnalysis.V08
open Real Filter Set

structure PrimeWindow (l u : ℝ) where
  H : ℝ
  m : ℝ
  Y : ℝ
  lower : H^(1/3:ℝ) ≤ m
  level : m*(log H)^2/H ∈ Icc l u
  shift : Y/(H*log H) ∈ Icc l u

namespace PrimeWindow

variable {l u : ℝ}

def heights (l u : ℝ) : Filter (PrimeWindow l u) := comap H atTop
def U (i : PrimeWindow l u) := log i.m
def a (i : PrimeWindow l u) := i.H/i.m
def L (i : PrimeWindow l u) := log (1/((1/i.Y)*i.a))
def w (i : PrimeWindow l u) (p : ℕ) := i.U * (1-log p/i.a)
def weight (i : PrimeWindow l u) (p : ℕ) := i.U/i.a * (log p/(p:ℝ))
def primes (i : PrimeWindow l u) := primeCutoff i.a
def band (r s : ℝ) (i : PrimeWindow l u) :=
  i.primes.filter (fun p => i.w p ∈ Ico r s)

structure Range (i : PrimeWindow l u) (d M : ℝ) : Prop where
  large : M ≤ i.U
  ten : 10 ≤ i.U
  width : 2 ≤ i.a
  thin : i.U/i.a ≤ d
  pos : 0 < i.Y
  small : (1/i.Y)*i.a ≤ 1/2
  low : i.U ≤ i.L
  high : i.L ≤ (1+d)*i.U

theorem window_range (hl : 0 < l) {d : ℝ} (hd : 0 < d) (M : ℝ) :
    ∀ᶠ i in heights l u, i.Range d M := by
  have ht : Tendsto (fun H : ℝ => log (H^(1/3:ℝ))) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3))
  apply eventually_comap.mpr
  filter_upwards [taper_scale (u := u) hl hd,ht.eventually_ge_atTop M,
    tendsto_log_atTop.eventually_ge_atTop (1/l),
    tendsto_log_atTop.eventually_ge_atTop (u/d)] with H hs hM hl' hd'
  intro i h
  subst H
  obtain ⟨hh,hj,h₀,hm,ha,haπ,_,_,hY,_,hsmall,_,hhigh,_,hid⟩ :=
    hs i.m i.Y i.lower i.level i.shift
  have hm₀ := zero_lt_one.trans_le hm
  have hj₀ := zero_lt_one.trans_le hj
  have hm' : i.m ≤ i.H := by simpa using (le_div_iff₀ hm₀).mp ha
  refine ⟨hM.trans (log_le_log (rpow_pos_of_pos hh _) i.lower),h₀,?_,?_,hY,hsmall,?_,hhigh⟩
  · unfold a
    linarith only [haπ,two_le_pi]
  · have hjm : log i.H * i.m ≤ d*i.H := by
      apply le_of_mul_le_mul_right _ hj₀
      linarith only [(div_le_iff₀ hh).mp i.level.2,
        mul_le_mul_of_nonneg_right ((div_le_iff₀ hd).mp hd') hh.le]
    unfold a U
    rw [div_le_iff₀ (div_pos hh hm₀),← mul_div_assoc,le_div_iff₀ hm₀]
    exact (mul_le_mul_of_nonneg_right (log_le_log hm₀ hm') hm₀.le).trans hjm
  · have h₁ : 1 ≤ i.Y/i.H := by
      apply (le_div_iff₀ hh).mpr
      linarith only [(le_div_iff₀ (mul_pos hh hj₀)).mp i.shift.1,
        mul_le_mul_of_nonneg_right ((div_le_iff₀ hl).mp hl') hh.le]
    unfold U L a
    rw [hid]
    exact le_add_of_nonneg_right (log_nonneg h₁)

end PrimeWindow
end ShellAnalysis.V08
