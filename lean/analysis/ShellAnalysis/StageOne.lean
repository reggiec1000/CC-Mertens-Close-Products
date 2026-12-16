import ShellAnalysis.Majorant
import ShellAnalysis.CoverData

/-!
# From level covers to the deterministic block hypothesis

The constant in the coefficient bound is fixed before constructing the
covers. This order of quantifiers keeps the resulting rate error uniform
in T, the level, and the polynomial drawn from the explicit formula.
-/

noncomputable section
namespace ShellAnalysis
open Real Filter Set

def LevelsReady (τ A K : ℝ) : Prop :=
  ∃ D : ℝ, ∀ᶠ H : ℝ in atTop, ∀ m : ℝ,
    H^(1/3:ℝ) ≤ m → m ≤ 2*H/log H →
    ∀ β : ℕ → ℂ, PrimeCoeffBound K (log m) (H/m) β →
      Hit A (exp H) (exp (-rawRate τ D H m)) (fun t => m < ‖primePoly (H/m) β t‖)

/-- Transfer the polynomial event to W on the dyadic interval. -/
theorem Hit.cover {A T rate a : ℝ} {W : ℝ → ℝ} {E : ℝ → Prop}
    (h : Hit A T (exp (-rate)) E)
    (himp : ∀ t ∈ Icc T (2*T), a < W t → E t) :
    Cover A T a rate W := by
  obtain ⟨ι, s, f, u, cost, r, hp, hm, he, hb⟩ := h
  exact ⟨ι, s, f, u, cost, r, hp, hm, fun t ht hw => he t (himp t ht hw), hb⟩

/-- The lower endpoint for T tends to infinity on the logarithmic scale,
so the same level construction applies throughout the full height range. -/
theorem covered_blocks (h : Lemma21) (τ : ℝ) (ht : 0 ≤ τ) (ht' : τ < 1/4)
    (hl : ∀ A K : ℝ, 0 < A → 0 < K → LevelsReady τ A K) :
    ∀ A : ℝ, 0 < A → ∃ D : ℝ, ∀ᶠ x : ℝ in atTop,
      ∀ T ∈ Icc (lowHeight x) (x^2), CoveredBlock A τ D x T := by
  obtain ⟨K, hk, hprime⟩ := eventually_prime_reduction h τ ht (by linarith)
  intro A ha
  obtain ⟨D, hready⟩ := hl A K ha hk
  obtain ⟨H₀, hblocks⟩ := eventually_atTop.mp hready
  have hx : Tendsto (fun x : ℝ => (log x)^(1/3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/3)).comp tendsto_log_atTop
  refine ⟨D, ?_⟩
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
  exact hhit.cover hlarge

end ShellAnalysis
