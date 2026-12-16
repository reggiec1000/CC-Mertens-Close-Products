import ShellAnalysis.PrimeIntegral08

/-! # Paper 1, §6. Stability of the prime sum under a uniform error

When the total weight converges to a positive constant, a uniformly
vanishing multiple of that weight does not affect the limit. -/
noncomputable section
namespace ShellAnalysis.V08
open Filter Topology

theorem prime_perturb {ι : Type} {L : Filter ι} (B : ι → Finset ℕ) (w f g : ι → ℕ → ℝ)
    {s v : ℝ} (hs : 0 < s) (hm : Tendsto (fun i => ∑ p ∈ B i, w i p) L (𝓝 s))
    (hf : Tendsto (fun i => ∑ p ∈ B i, f i p) L (𝓝 v))
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in L, ∀ p ∈ B i, |g i p - f i p| ≤ ε*w i p) :
    Tendsto (fun i => ∑ p ∈ B i, g i p) L (𝓝 v) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε he
  let δ := (ε/2)/(2*s)
  have hd : 0 < δ := by unfold δ; positivity
  filter_upwards [h δ hd,Metric.tendsto_nhds.mp hm s hs,
    Metric.tendsto_nhds.mp hf _ (half_pos he)] with i hi hmass hsum
  rw [Real.dist_eq,abs_lt] at hmass
  rw [Real.dist_eq] at hsum ⊢
  have hm' : (∑ p ∈ B i, w i p) ≤ 2*s := by linarith only [hmass.2]
  have h₁ : |(∑ p ∈ B i, g i p) - ∑ p ∈ B i, f i p| ≤ ε/2 := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hi).trans ?_)
    rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left hm' hd.le).trans_eq
      (div_mul_cancel₀ _ (by positivity : 2*s ≠ 0))
  exact (abs_sub_le _ (∑ p ∈ B i, f i p) v).trans_lt
    ((add_lt_add_of_le_of_lt h₁ hsum).trans_eq (add_halves _))

end ShellAnalysis.V08
