import ShellAnalysis.PrimeProfile08
import ShellAnalysis.PrimeIntervals08
import ShellAnalysis.PrimePsi08
import ShellAnalysis.PrimePerturb08

/-! # Paper 1, §6. The prime variance on a fixed gamma band

The reference measure has weights (U/a) log p / p. Its interval mass
limit turns the continuous squared profile into the integral. The
coefficient estimate pays for replacing these weights by the actual
squared coefficients times U/p. -/
noncomputable section
namespace ShellAnalysis.V08
open Real Filter Set Topology MeasureTheory

namespace PrimeWindow
variable {l u r s : ℝ}

def term (i : PrimeWindow l u) (p : ℕ) := i.U*(‖gammaPrime i.H i.m i.Y p‖^2/(p:ℝ))

theorem term_error (hl : 0 < l) (hr : 0 ≤ r) (hrs : r < s) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ i in heights l u, ∀ p ∈ band r s i,
    |i.term p - i.weight p * profile (i.w p)| ≤ ε*i.weight p := by
  obtain ⟨C,hc,hseries⟩ := prime_coeff_series
  have hs := hr.trans_lt hrs
  have hB : 0 < primeSquareError C s := by unfold primeSquareError primeLinearError; positivity
  let d := min 1 (ε/(2*primeSquareError C s))
  have hd : 0 < d := by unfold d; positivity
  have hd' : d ≤ 1 := min_le_left _ _
  have hd'' := (le_div_iff₀ (by positivity : 0 < 2*primeSquareError C s)).mp
    (show d ≤ ε/(2*primeSquareError C s) from min_le_right _ _)
  filter_upwards [window_range (u := u) hl hd (max (2*s) ((s+2)/d))] with i hi
  intro p hp
  obtain ⟨hy,he'⟩ := profile_bound hc hseries hd hd' hr hi hp
  have hu : 0 ≤ i.U := by linarith only [hi.ten]
  have hsub : primeSquareError C s*d ≤ ε*(log p/i.a) := by
    linarith only [hd'',mul_le_mul_of_nonneg_left hy he.le]
  have heq : i.term p - i.weight p * profile (i.w p) =
      (i.U/(p:ℝ))*(‖gammaPrime i.H i.m i.Y p‖^2 - log p/i.a * profile (i.w p)) := by
    unfold term weight
    ring
  rw [heq,abs_mul,abs_of_nonneg (by positivity : 0 ≤ i.U/(p:ℝ))]
  refine (mul_le_mul_of_nonneg_left (he'.trans hsub) (by positivity : 0 ≤ i.U/(p:ℝ))).trans_eq ?_
  unfold weight
  ring

theorem variance_limit (hl : 0 < l) (hr : 0 ≤ r) (hrs : r < s) :
    Tendsto (fun i : PrimeWindow l u => gammaPrimeMass r s i.H i.m i.Y) (heights l u) (𝓝 (gammaBand r s)) := by
  obtain ⟨C,hc,hest⟩ := prime_log_mass
  have hm := mass_limit (u := u) hl hc hest
  have hf := prime_integral primes w weight (weight_nonneg hl) hm profile profile_continuous hr hrs
  have heq : (∫ z in Ioo r s, profile z) = gammaBand r s := by
    unfold profile gammaBand
    rw [integral_const_mul]
  rw [heq] at hf
  have h := prime_perturb (band r s) weight (fun i p => i.weight p * profile (i.w p))
    term (sub_pos.mpr hrs) (hm r s hr hrs) hf (term_error hl hr hrs)
  refine h.congr' (Eventually.of_forall fun i => ?_)
  change (∑ p ∈ band r s i, i.U*(‖gammaPrime i.H i.m i.Y p‖^2/(p:ℝ))) =
    i.U * ∑ p ∈ band r s i, ‖gammaPrime i.H i.m i.Y p‖^2/(p:ℝ)
  exact (Finset.mul_sum _ _ _).symm

end PrimeWindow

/-- No extra prime distribution or coefficient hypothesis is required. -/
theorem gamma_prime_variance : GammaPrimeVariance := by
  intro l u r s δ hl _ hr hrs hd
  have h := Metric.tendsto_nhds.mp (PrimeWindow.variance_limit (u := u) hl hr hrs) δ hd
  filter_upwards [eventually_comap.mp h] with H hH
  intro m Y hm hξ hY
  have he := hH (⟨H,m,Y,hm,hξ,hY⟩ : PrimeWindow l u) rfl
  rw [Real.dist_eq] at he
  exact he.le

end ShellAnalysis.V08
