import ShellAnalysis.PrimeWindow08

/-! # Paper 1, §6. The mass of a fixed interval in the edge coordinate

We use log p / p as the reference weight. The first Mertens estimate
then leaves an error at most 2 C U/a. The two ends of the interval
have different inclusion conventions, even at the cutoff itself. -/
noncomputable section
namespace ShellAnalysis.V08.PrimeWindow
open Real Filter Set Topology

variable {l u : ℝ}

def cutoff (i : PrimeWindow l u) (r : ℝ) := i.a*(1-r/i.U)

theorem cutoff_iff {i : PrimeWindow l u} (ha : 0 < i.a) (hu : 0 < i.U) {p : ℕ}
    (hp : p.Prime) (r : ℝ) : p ∈ primeCutoff (i.cutoff r) ↔ r ≤ i.w p := by
  rw [mem_primeCutoff,and_iff_right hp,← log_le_iff_le_exp (Nat.cast_pos.mpr hp.pos)]
  unfold cutoff w
  rw [mul_comm i.U,← div_le_iff₀ hu,le_sub_comm,mul_comm i.a,← div_le_iff₀ ha]

theorem cutoff_sub {i : PrimeWindow l u} (ha : 0 < i.a) (hu : 0 < i.U)
    {r s : ℝ} (hrs : r ≤ s) : primeCutoff (i.cutoff s) ⊆ primeCutoff (i.cutoff r) := by
  intro p hp
  have hf := cutoff_iff ha hu (mem_primeCutoff.mp hp).1
  exact (hf r).mpr (hrs.trans ((hf s).mp hp))

theorem band_eq {i : PrimeWindow l u} (ha : 0 < i.a) (hu : 0 < i.U)
    {r : ℝ} (hr : 0 ≤ r) (s : ℝ) :
    band r s i = primeCutoff (i.cutoff r) \ primeCutoff (i.cutoff s) := by
  ext p
  rw [band,primes,Finset.mem_filter,Finset.mem_sdiff]
  constructor
  · rintro ⟨hp,hrp,hsp⟩
    have hf := cutoff_iff ha hu (mem_primeCutoff.mp hp).1
    exact ⟨(hf r).mpr hrp,fun h => hsp.not_ge ((hf s).mp h)⟩
  · rintro ⟨hp,hs⟩
    have hf := cutoff_iff ha hu (mem_primeCutoff.mp hp).1
    have h := cutoff_sub ha hu hr hp
    rw [cutoff,zero_div,sub_zero,mul_one] at h
    exact ⟨h,(hf r).mp hp,lt_of_not_ge (fun h' => hs ((hf s).mpr h'))⟩

theorem band_error {C : ℝ}
    (hest : ∀ v : ℝ, 1 ≤ v → |(∑ p ∈ primeCutoff v, log p/(p:ℝ))-v| ≤ C)
    {i : PrimeWindow l u} (ha : 2 ≤ i.a) (hu : 0 < i.U) {r s : ℝ}
    (hr : 0 ≤ r) (hs : r < s) (hu' : 2*s ≤ i.U) :
    |(∑ p ∈ band r s i, i.weight p) - (s-r)| ≤ i.U/i.a*(2*C) := by
  have ha₀ : 0 < i.a := by linarith only [ha]
  have hmin (z : ℝ) (hz : z ≤ s) : 1 ≤ i.cutoff z := by
    have h : 1/2 ≤ 1-z/i.U := by
      rw [le_sub_comm,div_le_iff₀ hu]
      linarith only [hu',hz]
    unfold cutoff
    linarith only [ha,mul_le_mul_of_nonneg_left h ha₀.le]
  have hx := abs_le.mp (hest _ (hmin r hs.le))
  have hy := abs_le.mp (hest _ (hmin s le_rfl))
  have hdiff := Finset.sum_sdiff (f := fun p : ℕ => log p/(p:ℝ)) (cutoff_sub ha₀ hu hs.le)
  have heq : s-r = i.U/i.a * (i.cutoff r - i.cutoff s) := by
    unfold cutoff
    field_simp
    ring
  rw [band_eq ha₀ hu hr s,heq]
  unfold weight
  rw [← Finset.mul_sum,← mul_sub,abs_mul,abs_of_pos (div_pos hu ha₀)]
  apply mul_le_mul_of_nonneg_left _ (div_pos hu ha₀).le
  rw [abs_le]
  constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2,hdiff]

theorem weight_nonneg (hl : 0 < l) :
    ∀ᶠ i in heights l u, ∀ p ∈ i.primes, 0 ≤ i.weight p := by
  filter_upwards [window_range (u := u) hl zero_lt_one 0] with i hi
  intro p _
  exact mul_nonneg (div_nonneg hi.large (by linarith only [hi.width]))
    (div_nonneg (log_natCast_nonneg _) (Nat.cast_nonneg _))

theorem mass_limit (hl : 0 < l) {C : ℝ} (hc : 0 < C)
    (hest : ∀ v : ℝ, 1 ≤ v → |(∑ p ∈ primeCutoff v, log p/(p:ℝ))-v| ≤ C)
    (r s : ℝ) (hr : 0 ≤ r) (hs : r < s) :
    Tendsto (fun i => ∑ p ∈ band r s i, i.weight p) (heights l u) (𝓝 (s-r)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [window_range (u := u) hl (by positivity : 0 < ε/(4*C)) (2*s)] with i hi
  rw [Real.dist_eq]
  have hu : 0 < i.U := by linarith only [hi.ten]
  refine (band_error hest hi.width hu hr hs hi.large).trans_lt ?_
  linarith only [(le_div_iff₀ (by positivity : 0 < 4*C)).mp hi.thin,he]

end ShellAnalysis.V08.PrimeWindow
