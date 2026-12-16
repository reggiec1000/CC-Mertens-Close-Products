import ShellAnalysis.Paper2PointData
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # Paper 2, Theorem 5. Initial geometric sums

Work with the centered representative of the difference of frequencies.
Multiplication by the distance avoids division at coincident frequencies. -/
noncomputable section
namespace ShellAnalysis.Paper2
open Real

def pointDiff (θ : ℝ) (m n : ℕ) : ℝ :=
  θ*m - θ*n - ⌊θ*m - θ*n + 1/2⌋

theorem pointDiff_le (θ : ℝ) (m n : ℕ) : |pointDiff θ m n| ≤ 1/2 := by
  unfold pointDiff
  rw [abs_le]
  constructor <;> linarith only [Int.floor_le (θ*m - θ*n + 1/2),
    Int.lt_floor_add_one (θ*m - θ*n + 1/2)]

private def phase (v : ℝ) : ℂ := Complex.exp (Complex.I * ((2*π*v:ℝ):ℂ))

private theorem phase_chord {v : ℝ} (hv : |v| ≤ 1/2) : 4*|v| ≤ ‖phase v - 1‖ := by
  have hu : |π*v| ≤ π/2 := by
    rw [abs_mul,abs_of_pos pi_pos]
    linarith only [mul_le_mul_of_nonneg_left hv pi_pos.le]
  have h := mul_abs_le_abs_sin hu
  rw [abs_mul,abs_of_pos pi_pos,← mul_assoc,div_mul_cancel₀ _ pi_ne_zero] at h
  rw [phase,Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ) < 2),show 2*π*v/2 = π*v by ring]
  linarith only [h]

private theorem point_phase (θ : ℝ) (m n d : ℕ) :
    pointWave θ d m * star (pointWave θ d n) = phase (pointDiff θ m n) ^ d := by
  let j := ⌊θ*m - θ*n + 1/2⌋
  simp only [phase,pointWave,Complex.star_def,← Complex.exp_conj,map_mul,Complex.conj_ofReal,
    Complex.conj_I,← Complex.exp_add,← Complex.exp_natCast_mul]
  rw [← mul_one (Complex.exp ((d:ℂ) * _)),
    ← Complex.exp_int_mul_two_pi_mul_I ((d:ℤ)*j),← Complex.exp_add]
  congr 1
  unfold pointDiff j
  push_cast
  ring

theorem point_kernel_term {Q θ : ℝ} {m n N j : ℕ} (hN : (N:ℝ) ≤ Q)
    (hj : (j:ℝ) ≤ Q*|pointDiff θ m n|) :
    ‖∑ d ∈ Finset.Icc 1 N, pointWave θ d m * star (pointWave θ d n)‖ ≤
      2*Q/((j:ℝ)+1) := by
  let z := phase (pointDiff θ m n)
  let S := ∑ d ∈ Finset.Icc 1 N, z ^ d
  have hz : ‖z‖ = 1 := Complex.norm_exp_I_mul_ofReal _
  have h₁ : ‖S‖ ≤ Q := by
    refine (norm_sum_le _ _).trans (le_trans ?_ hN)
    simp [norm_pow,hz,Nat.card_Icc]
  have h₂ : ‖S‖ * ‖z-1‖ ≤ 2 := by
    have hgeo := geom_sum_Ico_mul z (show 1 ≤ N+1 by omega)
    rw [Finset.Ico_add_one_right_eq_Icc] at hgeo
    rw [← norm_mul,show S*(z-1) = z^(N+1)-z^1 from hgeo]
    refine (norm_sub_le _ _).trans ?_
    norm_num [norm_pow,hz]
  have h₃ := mul_le_mul_of_nonneg_left (phase_chord (pointDiff_le θ m n)) (norm_nonneg S)
  have h₄ : ‖S‖ * |pointDiff θ m n| ≤ 1 := by
    change ‖S‖ * (4*|pointDiff θ m n|) ≤ ‖S‖ * ‖z-1‖ at h₃
    linarith only [h₂,h₃]
  simp_rw [point_phase]
  change ‖S‖ ≤ 2*Q/((j:ℝ)+1)
  rw [le_div_iff₀ (by positivity)]
  linarith only [h₁,mul_le_mul_of_nonneg_left hj (norm_nonneg S),
    mul_le_mul_of_nonneg_left h₄ ((Nat.cast_nonneg N).trans hN)]

end ShellAnalysis.Paper2
