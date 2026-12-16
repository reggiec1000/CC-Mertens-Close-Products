import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Paper 1, §6. Convergence of the continuously weighted prime sums

For each sufficiently short interval the oscillation of the weight is
small. Positive masses allow the upper and lower constants to be used
even if the weight changes sign. The error budget scales with length,
so it adds exactly at every subdivision. -/
noncomputable section
namespace ShellAnalysis.V08
open Filter Set MeasureTheory Topology

private theorem mass_adjacent (B : Finset ℕ) (z g : ℕ → ℝ)
    {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    (∑ p ∈ B.filter (fun p => z p ∈ Ico a b), g p) +
      (∑ p ∈ B.filter (fun p => z p ∈ Ico b c), g p) =
        ∑ p ∈ B.filter (fun p => z p ∈ Ico a c), g p := by
  have hd : Disjoint (B.filter fun p => z p ∈ Ico a b) (B.filter fun p => z p ∈ Ico b c) :=
    Finset.disjoint_left.mpr fun _ h₁ h₂ =>
      (Finset.mem_filter.mp h₁).2.2.not_ge (Finset.mem_filter.mp h₂).2.1
  rw [← Finset.sum_union hd]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext p
  rw [Finset.mem_union,Finset.mem_filter,Finset.mem_filter,Finset.mem_filter,
    ← and_or_left,← Ico_union_Ico_eq_Ico hab hbc,mem_union]

private theorem mass_local {ι : Type} {L : Filter ι} (A : ι → Finset ℕ) (x w : ι → ℕ → ℝ)
    (hw : ∀ᶠ i in L, ∀ p ∈ A i, 0 ≤ w i p) (f : ℝ → ℝ) (hf : Continuous f)
    {a b ε : ℝ} (hab : a < b) (he : 0 < ε)
    (hm : Tendsto (fun i => ∑ p ∈ (A i).filter (fun p => x i p ∈ Ico a b), w i p) L (𝓝 (b-a)))
    (hosc : ∀ z ∈ Icc a b, |f z - f a| ≤ ε/4) :
    ∀ᶠ i in L, |(∑ p ∈ (A i).filter (fun p => x i p ∈ Ico a b), w i p * f (x i p)) -
       (∫ z in a..b, f z)| ≤ ε*(b-a) := by
  let lo := f a - ε/4
  let hi := f a + ε/4
  have hlo (z : ℝ) (hz : z ∈ Icc a b) : lo ≤ f z := by
    unfold lo
    linarith only [(abs_le.mp (hosc z hz)).1]
  have hhi (z : ℝ) (hz : z ∈ Icc a b) : f z ≤ hi := by
    unfold hi
    linarith only [(abs_le.mp (hosc z hz)).2]
  have h₁ := intervalIntegral.integral_mono_on (μ := volume) hab.le
    (intervalIntegrable_const (c := lo)) (hf.intervalIntegrable a b) hlo
  have h₂ := intervalIntegral.integral_mono_on (μ := volume) hab.le
    (hf.intervalIntegrable a b) (intervalIntegrable_const (c := hi)) hhi
  rw [intervalIntegral.integral_const,smul_eq_mul] at h₁ h₂
  have hgap : (b-a)*hi - (b-a)*lo = ε*(b-a)/2 := by unfold hi lo; ring
  have hpos : 0 < ε*(b-a)/2 := half_pos (mul_pos he (sub_pos.mpr hab))
  filter_upwards [hw,Metric.tendsto_nhds.mp (hm.mul_const lo) _ hpos,
    Metric.tendsto_nhds.mp (hm.mul_const hi) _ hpos] with i hwi hl hu
  rw [Real.dist_eq,abs_lt,Finset.sum_mul] at hl hu
  have h₃ : (∑ p ∈ (A i).filter (fun p => x i p ∈ Ico a b), w i p * lo) ≤
      ∑ p ∈ (A i).filter (fun p => x i p ∈ Ico a b), w i p * f (x i p) := by
    refine Finset.sum_le_sum fun p hp => ?_
    obtain ⟨hp',hz⟩ := Finset.mem_filter.mp hp
    exact mul_le_mul_of_nonneg_left (hlo _ ⟨hz.1,hz.2.le⟩) (hwi p hp')
  have h₄ : (∑ p ∈ (A i).filter (fun p => x i p ∈ Ico a b), w i p * f (x i p)) ≤
      ∑ p ∈ (A i).filter (fun p => x i p ∈ Ico a b), w i p * hi := by
    refine Finset.sum_le_sum fun p hp => ?_
    obtain ⟨hp',hz⟩ := Finset.mem_filter.mp hp
    exact mul_le_mul_of_nonneg_left (hhi _ ⟨hz.1,hz.2.le⟩) (hwi p hp')
  exact abs_le.mpr ⟨by linarith only [hgap,h₂,h₃,hl.1],by linarith only [hgap,h₁,h₄,hu.2]⟩

/-- Interval mass convergence implies convergence for continuous weights.
There are no assumptions on the mesh of points or on endpoint atoms. -/
theorem prime_integral {ι : Type} {L : Filter ι} (A : ι → Finset ℕ) (x w : ι → ℕ → ℝ)
    (hw : ∀ᶠ i in L, ∀ p ∈ A i, 0 ≤ w i p)
    (hmass : ∀ r s : ℝ, 0 ≤ r → r < s →
      Tendsto (fun i => ∑ p ∈ (A i).filter (fun p => x i p ∈ Ico r s), w i p) L (𝓝 (s-r)))
    (f : ℝ → ℝ) (hf : Continuous f) {r s : ℝ} (hr : 0 ≤ r) (hs : r < s) :
    Tendsto (fun i => ∑ p ∈ (A i).filter (fun p => x i p ∈ Ico r s), w i p * f (x i p))
      L (𝓝 (∫ z in Ioo r s, f z)) := by
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hs.le]
  refine Metric.tendsto_nhds.mpr ?_
  intro ε he
  let t := (ε/2)/(s-r)
  have hlen := sub_pos.mpr hs
  have ht : 0 < t := div_pos (half_pos he) hlen
  obtain ⟨δ,hd,hu⟩ := Metric.uniformContinuousOn_iff_le.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc r s) hf.continuousOn)
    (t/4) (by positivity)
  let good (a b : ℝ) := ∀ᶠ i in L,
    |(∑ p ∈ (A i).filter (fun p => x i p ∈ Ico a b), w i p * f (x i p)) -
       (∫ z in a..b, f z)| ≤ t*(b-a)
  have hsmall (a b : ℝ) (ha : r ≤ a) (hab : a < b) (hb : b ≤ s) (hd' : b-a ≤ δ) :
      good a b := by
    refine mass_local A x w hw f hf hab ht (hmass a b (hr.trans ha) hab) ?_
    intro z hz
    rw [← Real.dist_eq]
    refine hu z ⟨ha.trans hz.1,hz.2.trans hb⟩ a ⟨ha,hab.le.trans hb⟩ ?_
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hz.1)]
    exact (sub_le_sub_right hz.2 a).trans hd'
  have hadd (a b c : ℝ) (hab : a ≤ b) (hbc : b ≤ c) (h₁ : good a b) (h₂ : good b c) :
      good a c := by
    unfold good at h₁ h₂ ⊢
    filter_upwards [h₁,h₂] with i h₃ h₄
    rw [← mass_adjacent (A i) (x i) (fun p => w i p * f (x i p)) hab hbc,
      ← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable a b)
        (hf.intervalIntegrable b c),add_sub_add_comm]
    exact (abs_add_le _ _).trans ((add_le_add h₃ h₄).trans_eq (by ring))
  have hmany (n : ℕ) : ∀ a b : ℝ, r ≤ a → a < b → b ≤ s → b-a ≤ (n:ℝ)*δ → good a b := by
    induction n with
    | zero =>
      intro a b _ hab _ h
      rw [Nat.cast_zero,zero_mul] at h
      exact (hab.not_ge (sub_nonpos.mp h)).elim
    | succ n ih =>
      intro a b ha hab hb h
      by_cases h' : b-a ≤ δ
      · exact hsmall a b ha hab hb h'
      · rw [Nat.cast_succ] at h
        have ha' : a < a+δ := by linarith only [hd]
        have hb' : a+δ < b := by linarith only [h']
        refine hadd a (a+δ) b ha'.le hb'.le ?_ ?_
        · exact hsmall _ _ ha ha' (hb'.le.trans hb) (by linarith)
        · exact ih _ _ (ha.trans ha'.le) hb' hb (by linarith only [h])
  obtain ⟨n,hn⟩ := exists_nat_gt ((s-r)/δ)
  filter_upwards [hmany n r s le_rfl hs le_rfl ((div_lt_iff₀ hd).mp hn).le] with i hi
  rw [Real.dist_eq]
  exact hi.trans_lt (by rw [show t*(s-r) = ε/2 from div_mul_cancel₀ _ hlen.ne']; exact half_lt_self he)

end ShellAnalysis.V08
