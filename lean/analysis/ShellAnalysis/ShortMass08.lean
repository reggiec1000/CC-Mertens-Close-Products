import ShellAnalysis.PrimeVariance08
import ShellAnalysis.ShortStrip
import ShellAnalysis.TaperLinear08

/-! # Paper 1, §6. Squared prime coefficients in the shorter strips

A unit strip in the edge variable has reciprocal mass O(1/U) as long
as its inner endpoint stays above a/2 in log p. For the last strip we
use the global reciprocal sum and the inequality j ≥ U/4. -/
noncomputable section
namespace ShellAnalysis.V08.PrimeWindow
open Real Filter Finset

variable {l u : ℝ} {i : PrimeWindow l u}

private theorem short_coeff (hi : i.Range 1 0) {p : ℕ} (hp : p ∈ i.primes) :
    ‖gammaPrime i.H i.m i.Y p‖ ≤ 50*(1+i.w p) := by
  have ha : 0 < i.a := by linarith only [hi.width]
  have hD : max i.L 0 ≤ 2*i.U :=
    max_le (by linarith only [hi.high]) (by linarith only [hi.ten])
  exact taper_coeff_linear (gamma_taper hi.ten) (one_div_pos.mpr hi.pos) ha hi.large hD hp

private theorem short_band_eq (hi : i.Range 1 0) (j : ℝ) :
    (primeCutoff i.a).filter (fun p : ℕ =>
      i.cutoff (j+1) < log p ∧ log p ≤ i.cutoff j) = band j (j+1) i := by
  have ha : 0 < i.a := by linarith only [hi.width]
  have hu : 0 < i.U := by linarith only [hi.ten]
  ext p
  rw [band,primes,mem_filter,mem_filter]
  refine and_congr_right fun hp => ?_
  have hpr := (mem_primeCutoff.mp hp).1
  have he (v : ℝ) : log p ≤ i.cutoff v ↔ v ≤ i.w p := by
    rw [← cutoff_iff ha hu hpr,mem_primeCutoff,and_iff_right hpr,
      log_le_iff_le_exp (Nat.cast_pos.mpr hpr.pos)]
  rw [Set.mem_Ico,← not_le,he,he,not_le,and_comm]

private theorem short_weight (hi : i.Range 1 0) {j : ℝ} (hj : 1 ≤ j)
    (hj' : 2*(j+1) ≤ i.U) {p : ℕ} (hp : p ∈ band j (j+1) i) :
    i.U * ‖scaled (gammaPrime i.H i.m i.Y) p‖^2 ≤ 20000*(j+1)^4 * i.weight p := by
  obtain ⟨hcut,_,hhi⟩ := mem_filter.mp hp
  have ha : 0 < i.a := by linarith only [hi.width]
  have hu : 0 < i.U := by linarith only [hi.ten]
  have hy : 1 ≤ 2*(log p/i.a) := by
    apply le_of_mul_le_mul_left _ hu
    unfold w at hhi
    linarith only [hhi,hj']
  have hj₀ : 0 < j := zero_lt_one.trans_le hj
  have hc : ‖gammaPrime i.H i.m i.Y p‖ ≤ 100*(j+1) :=
    (short_coeff hi hcut).trans (by linarith only [hj,hhi])
  have hsq : ‖gammaPrime i.H i.m i.Y p‖^2 ≤ 10000*(j+1)^4 := by
    refine (pow_le_pow_left₀ (norm_nonneg _) hc 2).trans ?_
    have hle := pow_le_pow_right₀ (show 1 ≤ j+1 by linarith only [hj]) (by decide : 2 ≤ 4)
    linarith only [hle]
  have hd := hsq.trans (le_mul_of_one_le_right (by positivity : 0 ≤ 10000*(j+1)^4) hy)
  rw [scaled_square]
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hd (Nat.cast_nonneg p)) hu.le).trans_eq ?_
  unfold weight
  ring

private theorem short_band_mass (hi : i.Range 1 0)
    {D : ℝ} (hD : 0 < D)
    (hest : ∀ v : ℝ, 1 ≤ v → |(∑ p ∈ primeCutoff v, log p/(p:ℝ))-v| ≤ D)
    {j : ℝ} (hj : 1 ≤ j) (hj' : 2*(j+1) ≤ i.U) :
    i.U * (∑ p ∈ band j (j+1) i, ‖scaled (gammaPrime i.H i.m i.Y) p‖^2) ≤
      (20000*(1+2*D))*(j+1)^4 := by
  have hu : 0 < i.U := by linarith only [hi.ten]
  have hb := (abs_le.mp (band_error hest hi.width hu (zero_le_one.trans hj)
    (lt_add_one j) hj')).2
  have hw : (∑ p ∈ band j (j+1) i, i.weight p) ≤ 1+2*D := by
    linarith only [hb,mul_le_mul_of_nonneg_right hi.thin hD.le]
  rw [mul_sum]
  refine (sum_le_sum (fun p hp => short_weight hi hj hj' hp)).trans ?_
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ 20000*(j+1)^4)).trans_eq (by ring)

private theorem short_last_mass (hi : i.Range 1 0) (hh : 0 < i.H)
    {K : ℝ} (hK : 0 < K) (harm : ∀ a ≥ (1:ℝ),
      (∑ p ∈ primeCutoff a, 1/(p:ℝ)) ≤ K*(1+log a))
    {j : ℝ} (hj' : i.U ≤ 4*j) (ps : Finset ℕ) (hps : ps ⊆ i.primes) :
    i.U * (∑ p ∈ ps, ‖scaled (gammaPrime i.H i.m i.Y) p‖^2) ≤
      (40000*K*4^4)*(j+1)^4 := by
  have hu : 0 < i.U := by linarith only [hi.ten]
  have ha : 1 ≤ i.a := by linarith only [hi.width]
  have ha₀ := zero_lt_one.trans_le ha
  have hm₀ := (rpow_pos_of_pos hh _).trans_le i.lower
  have hm : 1 ≤ i.m := by
    rw [← exp_log hm₀]
    exact one_le_exp_iff.mpr hu.le
  have hlog : log i.a ≤ 3*i.U := by
    have h := log_le_log (rpow_pos_of_pos hh _) i.lower
    rw [log_rpow hh] at h
    refine (log_le_log ha₀ (show i.a ≤ i.H from div_le_self hh.le hm)).trans ?_
    unfold U
    linarith only [h]
  have hrec : (∑ p ∈ ps, 1/(p:ℝ)) ≤ K*(4*i.U) := by
    refine (sum_le_sum_of_subset_of_nonneg hps (fun _ _ _ => by positivity)).trans ?_
    exact (harm _ ha).trans (mul_le_mul_of_nonneg_left (by linarith only [hi.ten,hlog]) hK.le)
  have hbound (p : ℕ) (hp : p ∈ ps) :
      ‖scaled (gammaPrime i.H i.m i.Y) p‖^2 ≤ (100*i.U)^2 * (1/(p:ℝ)) := by
    have hw : i.w p ≤ i.U :=
      mul_le_of_le_one_right hu.le (sub_le_self _ (div_nonneg (log_natCast_nonneg p) ha₀.le))
    have hc := (short_coeff hi (hps hp)).trans (show 50*(1+i.w p) ≤ 100*i.U by
      linarith only [hw,hi.ten])
    rw [scaled_square,mul_one_div]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hc _) (Nat.cast_nonneg p)
  have ht := sum_le_sum hbound
  rw [← mul_sum] at ht
  have hp := ht.trans (mul_le_mul_of_nonneg_left hrec (sq_nonneg _))
  refine (mul_le_mul_of_nonneg_left hp hu.le).trans ?_
  have hpow := pow_le_pow_left₀ hu.le (show i.U ≤ 4*(j+1) by linarith only [hj']) 4
  linarith only [mul_le_mul_of_nonneg_left hpow hK.le]

theorem short_mass (hl : 0 < l) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in heights l u, ∀ j b : ℝ, 1 ≤ j → 2*j ≤ i.U →
      (b = i.cutoff (j+1) ∧ 2*(j+1) ≤ i.U ∨ b = 0 ∧ i.U ≤ 4*j) →
      (∑ p ∈ (primeCutoff i.a).filter (fun p : ℕ => b < log p ∧ log p ≤ i.cutoff j),
        ‖scaled (gammaPrime i.H i.m i.Y) p‖^2) ≤ C*(j+1)^4/i.U := by
  obtain ⟨D,hD,hest⟩ := prime_log_mass
  obtain ⟨K,hK,harm⟩ := prime_harmonic
  let C := max (20000*(1+2*D)) (40000*K*4^4)
  refine ⟨C,by unfold C; positivity,?_⟩
  have hh : ∀ᶠ i in heights l u, 0 < i.H := by
    apply eventually_comap.mpr
    filter_upwards [eventually_gt_atTop (0:ℝ)] with H h
    intro i he
    exact he.symm ▸ h
  filter_upwards [window_range (u := u) hl zero_lt_one 0,hh] with i hi hH
  intro j b hj _ h
  rw [le_div_iff₀ (by linarith only [hi.ten] : 0 < i.U),mul_comm]
  rcases h with ⟨rfl,hj'⟩|⟨rfl,hj'⟩
  · rw [short_band_eq hi j]
    exact (short_band_mass hi hD hest hj hj').trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · exact (short_last_mass hi hH hK harm hj' _ (filter_subset _ _)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

end ShellAnalysis.V08.PrimeWindow
