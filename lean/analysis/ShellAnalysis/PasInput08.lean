import ShellAnalysis.PasData08

/-! # Paper 1, Lemma 2.6. External triple convolution estimate

A specialization of A. Pascadi, Compositio Math. 161 (2025), Theorem 4.2,
DOI 10.1112/S0010437X2500747X. Take a₁=t, a₂=1, x=MNP and D=exp L.
The seven strict inequalities are required for every spectral parameter
in the indicated interval. Subsets correspond to extending the coefficients
by zero and dropping nonnegative terms of the outer sum. Nonunit shifts
contribute zero. See shiftKernel_unit and shiftKernel_nonunit. -/
noncomputable section
namespace ShellAnalysis.V08
open Finset Real V07

/-- Explicit external input. The constants may depend on e only. -/
def Pascadi : Prop :=
  ∃ e₀ : ℝ, 0 < e₀ ∧ ∀ e : ℝ, 0 < e → e < e₀ →
    ∃ δ W : ℝ, 0 < δ ∧ 0 < W ∧ ∀ M N P R : ℝ,
      let x := M*N*P
      2 < M → 2 < N → 2 < P → 2 < R → 2 < x →
      (∀ v : ℝ, 0 ≤ v → v ≤ 7/32 → PascadiBox x e v N P R) →
      ∀ t : ℤ, t ≠ 0 → |(t:ℝ)| ≤ x^δ → ∀ L : ℝ, 1 ≤ exp L → exp L ≤ x^e →
      ∀ A B C D : Finset ℕ,
        PasInterval A M → PasInterval B N → PasInterval C P → PasInterval D R →
      ∀ α β γ : ℕ → ℂ, (∀ n ∈ A, ‖α n‖ ≤ 1) → (∀ n ∈ B, ‖β n‖ ≤ 1) →
        (∀ n ∈ C, ‖γ n‖ ≤ 1) →
        pasSum A B C D α β γ L t ≤ x * (W*(log x)^4 / min (x^δ) (√(exp L)))

theorem pas_denominator {e δ H x W : ℝ} (hh : 0 < H) (hw : 0 < W)
    (hx : 2 < x) (hlog : log x ≤ 2*H) (hd : exp (δ/2*H) ≤ x^δ) :
    W*(log x)^4 / min (x^δ) (√(exp (e/2*H))) ≤
      W*(2*H)^4 / exp (min (δ/2) (e/4)*H) := by
  have he : exp (min (δ/2) (e/4)*H) ≤ min (x^δ) (√(exp (e/2*H))) := by
    apply le_min
    · exact (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (min_le_left _ _) hh.le)).trans hd
    · rw [Real.sqrt_eq_rpow,← exp_mul]
      apply exp_le_exp.mpr
      linarith only [mul_le_mul_of_nonneg_right (min_le_right (δ/2) (e/4)) hh.le]
  exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (log_nonneg (by linarith only [hx])) hlog 4) hw.le)
    (exp_pos _) he

end ShellAnalysis.V08
