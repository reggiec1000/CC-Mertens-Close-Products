import ShellAnalysis.LongCover07
import ShellAnalysis.Tail07
import ShellAnalysis.PaperV05
import ShellAnalysis.Shell07

/-!
# The order of the v0.7 bound

Theorem 2 enters through LongMoments. No sharp coefficient is claimed
here. The finite character and dispersion results are checked separately.
-/
noncomputable section
namespace ShellAnalysis.V07
open Real Filter MeasureTheory Set

/-- Uniform zeta tail on every dyadic block, including the last level. -/
theorem blocks (h : Lemma21) (h2 : LongMoments) :
    ∃ c D : ℝ, 0 < c ∧ ∀ᶠ x : ℝ in atTop,
      ∀ T ∈ Icc (lowHeight x) (x^2), Block c D x T := by
  obtain ⟨A,ha,hmajor⟩ := exists_majorant
  obtain ⟨K,hk,hprime⟩ := eventually_prime_reduction h (1/2) (by norm_num) le_rfl
  obtain ⟨c,D,hc,hready⟩ := all_levels h2 A K ha hk
  obtain ⟨H₀, hblocks⟩ := eventually_atTop.mp hready
  have hx : Tendsto (fun x : ℝ => (log x)^(1/3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/3)).comp tendsto_log_atTop
  refine ⟨c,D,hc,?_⟩
  filter_upwards [hprime, hx.eventually_ge_atTop H₀, hx.eventually_ge_atTop 2] with x hp h₀ h₂
  intro T hT
  have hl₀ : 0 < lowHeight x := Real.exp_pos _
  have ht₀ := hl₀.trans_le hT.1
  have hH := Real.log_le_log hl₀ hT.1
  rw [lowHeight, Real.log_exp] at hH
  have htop := hp T hT
  refine ⟨htop.1, ?_⟩
  intro j hj
  let H := log T
  let m₀ := ⌈H^(1/3 : ℝ)⌉₊
  let N := ⌊2*H/log H⌋₊
  let m := (m₀:ℝ) + j
  obtain ⟨β, hb, hlarge⟩ := htop.2 j hj
  have h2 : 2 ≤ H := h₂.trans hH
  have hh : 0 < H := by linarith
  have hlog : 0 < log H := Real.log_pos (by linarith)
  have hm : H^(1/3 : ℝ) ≤ m :=
    (Nat.le_ceil _).trans (le_add_of_nonneg_right (Nat.cast_nonneg j))
  have hm' : m ≤ 2*H/log H := by
    change j < N-m₀ at hj
    have hN : m₀+j ≤ N := by omega
    have hcast : (m₀:ℝ) + j ≤ N := by exact_mod_cast hN
    exact hcast.trans (Nat.floor_le (by positivity))
  have hhit := hblocks H (h₀.trans hH) m hm hm' β hb
  rw [show exp H = T from Real.exp_log ht₀] at hhit
  obtain ⟨μ,hμ,hmaj⟩ := hmajor T ht₀
  obtain ⟨ι,s,f,u,costs,r,hp,hpiece,hcover,total⟩ := hhit.cover hlarge
  exact tail_union ht₀ _ s f u costs r hp
    (fun i hi => ((hpiece i hi).bounds ha ht₀ hmaj).1)
    (fun i hi => ((hpiece i hi).bounds ha ht₀ hmaj).2) hcover total

/-- Mertens bound at the power 3/2 from RH, the explicit-formula
inequality and the long prime-polynomial moment. -/
theorem mertens_order (rh : RiemannHypothesis) (h21 : ZetaMajorant) (h2 : LongMoments) :
    ∃ B K : ℝ, 0 < B ∧ 0 < K ∧ ∀ᶠ x : ℝ in atTop,
      |mertens x| ≤ K * √x * exp (B * (√(log x) / (log (log x))^(3/2:ℝ))) := by
  obtain ⟨C₁,h₁⟩ := shifted_contour rh h21.lemma21 (1/2) (by norm_num) le_rfl
  obtain ⟨C₂,h₂⟩ := low_height_of_rh rh (1/2) (by norm_num) le_rfl
  obtain ⟨c,D,hc,hb⟩ := blocks h21.lemma21 h2
  let C := max 1 (max C₁ (max C₂ (cost c D + 3)))
  have hpos : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  have hc₁ : C₁ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hc₂ : C₂ ≤ C := (le_max_left _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _))
  have hcost : cost c D + 3 ≤ C := (le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _))
  rw [show (3/2:ℝ) = 1+1/2 by norm_num]
  apply mertens_of_inputs rh (1/2) (by norm_num) C hpos
  filter_upwards [h₁,h₂,hb,eventual_input hc hcost,
    tendsto_log_atTop.eventually_gt_atTop 1] with x hper hlo hta hi hl
  intro hh
  refine ⟨(hper hh).trans (add_le_add hc₁ le_rfl),?_,fun T ht => hi T ht (hta T ht)⟩
  intro t ht
  have hz := log_pos hl
  have hp : 0 < log x := by linarith
  exact (hlo t ht).trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hc₂ (by positivity)))

/-- Dyadic Shell consequence under the same three hypotheses. -/
theorem dyadic_order (rh : RiemannHypothesis) (h21 : ZetaMajorant) (h2 : LongMoments) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      shellDyadic N ≤ exp (C * scale (1/2) N) := by
  have h := mertens_order rh h21 h2
  rw [show (3/2:ℝ) = 1+1/2 by norm_num] at h
  exact shell_order h

end ShellAnalysis.V07
