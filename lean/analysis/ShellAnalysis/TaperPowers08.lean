import ShellAnalysis.TaperPrimes08
import ShellAnalysis.TaperShapeMono08
import ShellAnalysis.Coefficient

/-! # Paper 1, §7. Higher prime powers for the tapered majorant

Bounding the autocorrelation by its value at zero suffices for powers
of degree at least two. The sum is uniform in the taper and height. -/
noncomputable section
namespace ShellAnalysis.V08
open Real Finset MeasureTheory

variable {f : ℝ → ℝ}

theorem IsTaper.correction_bound (hf : IsTaper f) {a L : ℝ}
    (ha : 0 < a) (hl : 0 ≤ L) {p b : ℕ} (hb : (b:ℝ)*log p ≤ a) :
    |taperCorrection f a L p b| ≤ 4*L*((b:ℝ)*log p/a)/(b:ℝ) := by
  let y := (b:ℝ)*log p/a
  have hy : 0 ≤ y := div_nonneg (mul_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg _)) ha.le
  have hy' : y ≤ 1 := (div_le_one ha).mpr hb
  have hauto : 0 ≤ taperAuto f y := integral_nonneg fun _ => mul_nonneg (hf.nonneg _) (hf.nonneg _)
  have htop : taperAuto f y ≤ 2 :=
    (hf.auto_mono (Set.left_mem_Icc.mpr zero_le_one) ⟨hy,hy'⟩ hy).trans hf.auto_bound
  have hdiff : |taperAuto f y - (1-y)| ≤ 2 := by
    rw [abs_le]
    constructor <;> linarith only [hy,hy',hauto,htop]
  change |(-(2*L*y/(b:ℝ))) * (taperAuto f y - (1-y))| ≤ 4*L*y/(b:ℝ)
  rw [abs_mul,abs_neg,abs_of_nonneg (by positivity : 0 ≤ 2*L*y/(b:ℝ))]
  exact (mul_le_mul_of_nonneg_left hdiff (by positivity : 0 ≤ 2*L*y/(b:ℝ))).trans_eq (by ring)

theorem taper_coeff_uniform (hf : IsTaper f) {α a J : ℝ}
    (hα : 0 < α) (ha : 1 ≤ a) (hj : 1 ≤ J) (hD : max (log (1/(α*a))) 0 ≤ 2*J)
    {p b : ℕ} (hp : p ∈ primeCutoff a) (hb : 1 ≤ b) (hb' : (b:ℝ)*log p ≤ a) :
    ‖taperCoeff f α a p b‖ ≤ 50*J := by
  have ha₀ := zero_lt_one.trans_le ha
  have hc := (coefficient_bound hα ha₀).uniform (by norm_num) ha₀ hj hD p hp b hb hb'
  have hl := taperLambda_nonneg α a
  have hl' : taperLambda α a ≤ 2*J := max_le (by linarith only [hj])
    (by linarith only [(le_max_left _ _).trans hD])
  have h := hf.correction_bound ha₀ hl hb'
  have hy := (div_le_one ha₀).mpr hb'
  have hy₀ := div_nonneg (mul_nonneg (Nat.cast_nonneg b) (log_natCast_nonneg p)) ha₀.le
  have hb₁ : (1:ℝ) ≤ b := by exact_mod_cast hb
  have h' := h.trans (div_le_self (by positivity) hb₁)
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_real,Real.norm_eq_abs]
  linarith only [hc,h',hl',hj,mul_le_of_le_one_right hl hy]

private theorem taper_power_weight_le {p : ℕ} (hp : p.Prime) (a : ℝ) :
    (∑ b ∈ higherPowers a p, (√(p:ℝ))⁻¹ ^ b) ≤ 4 * (1/(p:ℝ)) := by
  have hp₂ : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp' : 0 < (p : ℝ) := by linarith
  have hroot : (4:ℝ)/3 ≤ √(p:ℝ) := by
    rw [Real.le_sqrt (by norm_num) hp'.le]
    linarith
  let q := (√(p:ℝ))⁻¹
  have hq : 0 ≤ q := by unfold q; positivity
  have hq' : q ≤ 3/4 := (inv_le_iff_one_le_mul₀ (Real.sqrt_pos.mpr hp')).mpr (by linarith)
  have hsq : q^2 = 1/(p:ℝ) := by unfold q; rw [inv_pow, Real.sq_sqrt hp'.le, one_div]
  let N := ⌊a / log 2⌋₊ + 2
  have hsub : higherPowers a p ⊆ Finset.Ico 2 N := by
    intro b hb
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp hb).1
    exact Finset.mem_Ico.mpr ⟨hlo, Nat.lt_succ_of_lt hhi⟩
  have hsum := geom_sum_Ico_mul_neg q (show 2 ≤ N by unfold N; omega)
  have hn : 0 ≤ ∑ b ∈ Finset.Ico 2 N, q^b := Finset.sum_nonneg fun _ _ => pow_nonneg hq _
  apply (Finset.sum_le_sum_of_subset_of_nonneg (f := fun b => q^b) hsub
    (fun _ _ _ => pow_nonneg hq _)).trans
  linarith [pow_nonneg hq N, mul_le_mul_of_nonneg_left hq' hn]

theorem taper_powers_le (hf : IsTaper f) {α a J : ℝ}
    (hα : 0 < α) (ha : 1 ≤ a) (hj : 1 ≤ J)
    (hD : max (log (1/(α*a))) 0 ≤ 2*J) (t : ℝ) :
    ‖taperPowers f α a t‖ ≤ 200*J*(∑ p ∈ primeCutoff a, 1/(p:ℝ)) := by
  have hj₀ := zero_lt_one.trans_le hj
  unfold taperPowers
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  have hw := taper_power_weight_le (mem_primeCutoff.mp hp).1 a
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ 50*J)).trans_eq ?_)
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro b hb
    obtain ⟨hb₁,hb₂⟩ := mem_filter.mp hb
    have hu := taper_coeff_uniform hf hα ha hj hD hp
      (le_trans (by decide : 1 ≤ (2:ℕ)) (mem_Ico.mp hb₁).1) hb₂
    rw [norm_mul,norm_wave,mul_one,norm_div,norm_pow,Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _),div_eq_mul_inv,inv_pow]
    exact mul_le_mul_of_nonneg_right hu (by positivity)
  · ring

end ShellAnalysis.V08
