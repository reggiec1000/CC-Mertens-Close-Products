import ShellAnalysis.Scale
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-!
# Transferring the Perron estimate to all large real endpoints (§6)

Replacing x by the half-integer with the same floor leaves the summatory
Möbius function unchanged. Both losses in the majorant are explicit.
-/

open Filter

namespace ShellAnalysis

noncomputable def mertens (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.moebius n : ℝ)

/-- The replacement keeps the endpoint convention n ≤ x, even at integers. -/
theorem mertens_half (x : ℝ) : mertens ((⌊x⌋₊ : ℝ) + 1/2) = mertens x := by
  have he : ⌊(⌊x⌋₊ : ℝ) + 1/2⌋₊ = ⌊x⌋₊ :=
    (Nat.floor_eq_iff (by positivity)).mpr ⟨by linarith, by linarith⟩
  unfold mertens
  rw [he]

/-- An eventual half-integer bound supplies constants at every large real x. -/
theorem of_half_bound (τ : ℝ) (hτ : 0 ≤ τ) (C K : ℝ) (hc : 0 < C) (hk : 0 < K)
    (h : ∀ᶠ x : ℝ in atTop, (∃ n : ℕ, x = (n : ℝ) + 1/2) →
      |mertens x| ≤ K * Real.sqrt x * Real.exp (C * scale τ x)) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ᶠ x : ℝ in atTop,
      |mertens x| ≤ B * Real.sqrt x * Real.exp (A * scale τ x) := by
  refine ⟨C * (2 * 2^(1+τ)), K * 2, by positivity, by positivity, ?_⟩
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.1 h
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (x₀ + 1),
    eventually_half_scale τ hτ] with x hx hlarge hs
  let y := (⌊x⌋₊ : ℝ) + 1/2
  have hx0 : 0 ≤ x := by linarith
  have hy : x₀ ≤ y := by unfold y; linarith [Nat.lt_floor_add_one x]
  have hhalf := hx₀ y hy ⟨⌊x⌋₊, rfl⟩
  have he : mertens y = mertens x := mertens_half x
  rw [he] at hhalf
  have hr : Real.sqrt y ≤ 2 * Real.sqrt x := by
    rw [Real.sqrt_le_iff, mul_pow, Real.sq_sqrt hx0]
    exact ⟨by positivity, by unfold y; linarith [Nat.floor_le hx0]⟩
  have hroot := mul_le_mul_of_nonneg_left hr hk.le
  rw [← mul_assoc] at hroot
  have hscale : C * scale τ y ≤ C * (2 * 2^(1+τ)) * scale τ x := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hs hc.le
  exact hhalf.trans (mul_le_mul hroot (Real.exp_le_exp.mpr hscale)
    (Real.exp_pos _).le (by positivity))

end ShellAnalysis
