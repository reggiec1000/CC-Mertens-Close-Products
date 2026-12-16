import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# From the band moments to a dyadic tail (§4)

Each piece has its own moment order, threshold and normalized moment
bound. We charge the union using the sum of these individual bounds.
Only the cover on the dyadic interval is needed.
-/

open MeasureTheory Set
namespace ShellAnalysis

/-- The individual Markov bounds imply the proposed tail estimate once
the large values of W are covered and the scalar costs fit the budget. -/
theorem tail_union {T rate a : ℝ} (ht : 0 < T) (W : ℝ → ℝ) {ι : Type}
    (s : Finset ι) (f : ι → ℝ → ℂ) (u cost : ι → ℝ) (r : ι → ℕ)
    (hpos : ∀ i ∈ s, 0 < u i)
    (hcont : ∀ i ∈ s, Continuous (f i))
    (hmom : ∀ i ∈ s, (∫ t in Icc T (2*T), ‖f i t‖^(2*r i)) / T ≤ cost i)
    (hcover : ∀ t ∈ Icc T (2*T), a < W t → ∃ i ∈ s, u i < ‖f i t‖)
    (hsum : (∑ i ∈ s, cost i / (u i)^(2*r i)) ≤ Real.exp (-rate)) :
    (volume.restrict (Icc T (2*T))).real {t | a < W t} ≤ T * Real.exp (-rate) := by
  let μ := volume.restrict (Icc T (2*T))
  let A (i : ι) := {t | (u i)^(2*r i) ≤ ‖f i t‖^(2*r i)}
  have hsub : {t | a < W t} ∩ Icc T (2*T) ⊆ (⋃ i ∈ s, A i) ∩ Icc T (2*T) := by
    rintro t ⟨hw, hmem⟩
    obtain ⟨i, hi, hlarge⟩ := hcover t hmem hw
    exact ⟨mem_iUnion₂.mpr ⟨i, hi, pow_le_pow_left₀ (hpos i hi).le hlarge.le _⟩, hmem⟩
  have hterm (i : ι) (hi : i ∈ s) : μ.real (A i) ≤ T * (cost i / (u i)^(2*r i)) := by
    have hint : Integrable (fun t => ‖f i t‖^(2*r i)) μ :=
      ((hcont i hi).norm.pow (2*r i)).integrableOn_Icc
    have hmark := mul_meas_ge_le_integral_of_nonneg
      (ae_of_all μ (fun t => pow_nonneg (norm_nonneg (f i t)) (2*r i))) hint ((u i)^(2*r i))
    rw [← mul_div_assoc, le_div_iff₀ (pow_pos (hpos i hi) _),
      mul_comm (μ.real (A i)), mul_comm T (cost i)]
    exact hmark.trans ((div_le_iff₀ ht).mp (hmom i hi))
  calc
    _ ≤ μ.real (⋃ i ∈ s, A i) := by
      unfold μ
      rw [measureReal_restrict_apply' measurableSet_Icc,
        measureReal_restrict_apply' measurableSet_Icc]
      exact measureReal_mono hsub (measure_ne_top_of_subset inter_subset_right measure_Icc_lt_top.ne)
    _ ≤ ∑ i ∈ s, μ.real (A i) := measureReal_biUnion_finset_le s A
    _ ≤ ∑ i ∈ s, T * (cost i / (u i)^(2*r i)) := Finset.sum_le_sum hterm
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hsum ht.le

end ShellAnalysis
