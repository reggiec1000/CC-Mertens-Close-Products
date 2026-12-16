import ShellAnalysis.JointLength08
import ShellAnalysis.JointNearby08
import ShellAnalysis.JointShort08
import ShellAnalysis.JointVariance08
import ShellAnalysis.JointWindow08

/-! # Paper 1, §6.2. The mixed moment from the integer residue estimate

At η = 0 the proof uses only the diagonal. With positive excess,
the same tolerance absorbs the count of unequal products. The grid,
the leading masses and the order window precede the choices of δ and H.
-/
noncomputable section
namespace ShellAnalysis.V08
open Real Filter MeasureTheory Set

/-- Use either the exact short-length case or a close-pair bound at this η. -/
theorem mixed_at {n : ℕ} (G : EdgeGrid n) {D : Fin n → ℝ} (hd : ∀ i, 0 < D i)
    {B l u η C ρ : ℝ} (hB : 0 < B) (_hl : 0 < l) (_hu : l ≤ u)
    (_hc : 0 < C) (hp : 0 < ρ) (hcase : ∀ M : ℝ, 0 < M →
      ∀ᶠ H : ℝ in atTop, η = 0 ∨
      ∀ m : ℕ, ⌈H^(1/3:ℝ)⌉₊ ≤ m → m < ⌊2*H/log H⌋₊ →
        (m:ℝ)*(log H)^2/H ∈ Icc l u → ∀ R : ℕ, |(R:ℝ)-m| ≤ C*m/log H →
          nearbyWeight (edgePool G.K H m) R (exp (η*m*log H)) ≤ (1/(M*log H))^R) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ H : ℝ in atTop,
      ∀ T : ℝ, 0 < T → log T = H →
      ∀ m : ℕ, ⌈H^(1/3:ℝ)⌉₊ ≤ m → m < ⌊2*H/log H⌋₊ →
        (m:ℝ)*(log H)^2/H ∈ Icc l u →
        ∀ β : ℕ → ℂ, BandFit G D B δ H m β →
          JointMoment T m η C ρ G.left D (edgePoly G H m β) := by
  obtain ⟨A,ha,hmajor⟩ := exists_majorant
  obtain ⟨δ,M,hδ,hM,hvariance⟩ := joint_variance hd hB ha hp
  obtain ⟨m₀,hvar⟩ := eventually_atTop.mp hvariance
  have hnear := hcase M hM
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hnear, joint_sizes C,
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).eventually_ge_atTop m₀] with H hnear' hsz h₀
  intro T ht hlog m hlo hhi hξ β hfit r hr
  rw [hlog] at hr
  obtain ⟨hh,hj,hm,hmH,hR⟩ := hsz m hlo hhi
  have hj₀ := log_pos hh
  have hm₀ := zero_lt_one.trans hm
  have hlow : H^(1/3:ℝ) ≤ (m:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hlo)
  obtain ⟨hpr,hdisj,hsub,hlen⟩ := joint_length G ht hlog hh hm hr
  obtain ⟨μ,hμ,hhμ⟩ := hmajor T ht
  let V (i : Fin n) := ∑ p ∈ edgePrimes G H m i, ‖β p‖^2/(p:ℝ)
  let F : ℝ := ∏ i, ((r i).factorial:ℝ)
  have hF : 0 ≤ F := Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _
  have hV (i) : 0 ≤ V i := Finset.sum_nonneg fun _ _ => by positivity
  have hclose : |(∑ i, (r i:ℝ))-m| ≤ C*m/log H := hr.1
  have hbudget := hvar m (h₀.trans hlow) (log H) r V (log_le_log hm₀ hmH)
    (hR _ hclose) hV hfit.2
  let Z := (B^2)^(∑ i, r i) * (1/(M*log H))^(∑ i, r i)
  have hz : 0 ≤ Z := by unfold Z; positivity
  have hfinal : A * (F * ((∏ i, V i^(r i)) + Z)) ≤
      exp (ρ*m) * ∏ i, ((r i).factorial:ℝ)*(D i/log m)^(r i) := by
    rw [Finset.prod_mul_distrib, mul_left_comm A, mul_left_comm (exp _)]
    exact mul_le_mul_of_nonneg_left hbudget hF
  refine le_trans ?_ hfinal
  rcases hnear' with he|h
  · rw [he] at hlen
    simp only [zero_mul,exp_zero,mul_one] at hlen
    refine (joint_short β ha ht hhμ hpr hdisj hlen).trans ?_
    rw [Finset.prod_mul_distrib]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hz) hF) ha.le
  · have hn := h m hlo hhi hξ (∑ i, r i) (by rw [Nat.cast_sum]; exact hclose)
    refine (joint_integral ha ht hhμ hpr hdisj hsub hfit.1
      (fun N hN L hL => product_distance ht (hlen N hN) (hlen L hL))).trans ?_
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hn (by positivity))) hF) ha.le

/-- No residue or analytic hypotheses for the same estimate up to length T. -/
theorem mixed_moments_zero {n : ℕ} (G : EdgeGrid n) {D : Fin n → ℝ} (hd : ∀ i, 0 < D i)
    {B l u C ρ : ℝ} (hB : 0 < B) (hl : 0 < l) (hu : l ≤ u) (hc : 0 < C) (hp : 0 < ρ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ H : ℝ in atTop,
      ∀ T : ℝ, 0 < T → log T = H →
      ∀ m : ℕ, ⌈H^(1/3:ℝ)⌉₊ ≤ m → m < ⌊2*H/log H⌋₊ →
        (m:ℝ)*(log H)^2/H ∈ Icc l u →
        ∀ β : ℕ → ℂ, BandFit G D B δ H m β →
          JointMoment T m 0 C ρ G.left D (edgePoly G H m β) :=
  mixed_at G hd hB hl hu hc hp (fun _ _ => Eventually.of_forall (fun _ => Or.inl rfl))

/-- Positive excess up to the strict endpoint, from §6.1 alone. -/
theorem mixed_moments_of_residue (hr : ResidueEstimate) : MixedMoments := by
  intro n G D hd B l u η C ρ hB hl hu he he' hc hp
  apply mixed_at G hd hB hl hu hc hp
  intro M hM
  exact (joint_nearby hr G.pos hl hu he he' hc hM).mono (fun _ h => Or.inr h)

end ShellAnalysis.V08
