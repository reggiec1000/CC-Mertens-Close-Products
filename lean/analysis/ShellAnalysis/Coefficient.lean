import ShellAnalysis.CoeffBridge
import ShellAnalysis.ScalarSeries

/-!
# The prime-power coefficient bound (2.1)

With v = α log X, the majorant consists of the initial term, a logarithmic
series and a geometric series of total mass at most two. This gives one
constant throughout both v < 1 and v ≥ 1, without an asymptotic expansion.
-/
noncomputable section
namespace ShellAnalysis
open Real

private theorem geometric_part {v : ℝ} (hv : 0 < v) :
    HasSum (fun j : ℕ => (1-exp (-2*v))*exp (-v*j)) (1+exp (-v)) := by
  have hx : exp (-v) < 1 := exp_lt_one_iff.mpr (by linarith)
  have hs := (hasSum_geometric_of_lt_one (exp_pos (-v)).le hx).mul_left (1-exp (-2*v))
  rw [show -2*v = -v + -v by ring, exp_add] at hs ⊢
  have he : (1-exp (-v)*exp (-v)) * (1-exp (-v))⁻¹ = 1+exp (-v) := by
    rw [← div_eq_mul_inv, div_eq_iff (by linarith)]
    ring
  rw [he] at hs
  simpa only [Real.exp_mul_natCast] using hs

theorem coefficient_sum {v y : ℝ} (hv : 0 < v) (hy : 0 < y) (hy' : y ≤ 1) :
    Summable (coeffTerm v y) ∧
      |∑' j : ℕ, coeffTerm v y j| ≤ 5 * (1 + y*(1-y)*max (log (1/v)) 0) := by
  have hi : HasSum (fun j : ℕ => if j = 0 then (1:ℝ) else 0) 1 := by
    simpa only [eq_comm] using hasSum_ite_eq (0:ℕ) (1:ℝ)
  have hs := (hi.add ((hasSum_scalar_series hv).mul_left (2*y*(1-y)))).add (geometric_part hv)
  have hn : ∀ j, 0 ≤ coeffTerm v y j := fun j => (coeffTerm_bound hv hy hy' j).1
  have hu := fun j => (coeffTerm_bound hv hy hy' j).2
  have hsum := Summable.of_nonneg_of_le hn hu hs.summable
  refine ⟨hsum, ?_⟩
  rw [abs_of_nonneg (tsum_nonneg hn)]
  apply (hsum.tsum_le_tsum hu hs.summable).trans
  rw [hs.tsum_eq]
  have hv' := exp_lt_one_iff.mpr (neg_neg_of_pos hv)
  have hpos := mul_nonneg hy.le (sub_nonneg.mpr hy')
  have hle : y*(1-y) ≤ 1 := by nlinarith
  have hb := mul_le_mul_of_nonneg_left (log_exp_loss hv).2 hpos
  linarith only [hv', hle, hb, mul_nonneg hpos (le_max_right (log (1/v)) 0)]

/-- A numerical coefficient constant, uniform in the shift and every prime power. -/
theorem coefficient_bound {α a : ℝ} (hα : 0 < α) (ha : 0 < a) : CoeffBound 5 α a := by
  intro p hp b hb hz y
  have hpr := (mem_primeCutoff.mp hp).1
  have hb' : 0 < (b:ℝ) := Nat.cast_pos.mpr hb
  have hlog := log_pos (Nat.one_lt_cast.mpr hpr.one_lt : (1:ℝ) < p)
  have hy : 0 < y := div_pos (mul_pos hb' hlog) ha
  have hy' : y ≤ 1 := (div_le_one ha).mpr hz
  rw [explicitCoeff_norm hα ha hpr hb hz, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (coefficient_sum (mul_pos hα ha) hy hy').2 hb'.le

theorem coefficient_large_shift {α a : ℝ} (hα : 0 < α) (ha : 0 < a) (hv : 1 ≤ α*a)
    (p : ℕ) (hp : p ∈ primeCutoff a) (b : ℕ) (hb : 1 ≤ b) (hz : (b:ℝ) * log p ≤ a) :
    ‖explicitCoeff α a p b‖ ≤ 5 / (b:ℝ) := by
  have hlog := log_nonpos (by positivity : 0 ≤ 1/(α*a)) ((div_le_one (by positivity)).mpr hv)
  simpa only [max_eq_right hlog, mul_zero, add_zero, mul_one] using
    coefficient_bound hα ha p hp b hb hz

end ShellAnalysis
