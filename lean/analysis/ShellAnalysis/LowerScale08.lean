import ShellAnalysis.Conductors07
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Paper 1, §4.3. Uniform size estimates for the lower range

Use a fixed number of prime factors for the moduli. At the Rankin
exponent κ = k/4 the resulting lower endpoint gives enough saving.
The large numerical threshold only serves the asymptotic argument.
-/
noncomputable section
namespace ShellAnalysis.V08
open Real Filter ShellAnalysis.V07

structure LowerScale (H J a : ℝ) : Prop where
  height : exp J = H
  large : 1000000 ≤ J
  fourth : J^4 ≤ H
  pos : 0 < a
  lower : 1/J ≤ J/a
  upper : J/a ≤ 2/5

theorem lower_eventually :
    ∀ᶠ T : ℝ in atTop, ∀ a : ℝ, 0 < a →
      1/log (log T) ≤ log (log T)/a → log (log T)/a ≤ 2/5 →
        LowerScale (log T) (log (log T)) a := by
  filter_upwards [tendsto_log_atTop.eventually_gt_atTop 0,
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually_ge_atTop 1000000,
    tendsto_log_atTop.eventually (isLittleO_pow_log_id_atTop (n := 4)).eventuallyLE]
    with T hH hJ h
  intro a ha hl hu
  change ‖log (log T)^4‖ ≤ ‖log T‖ at h
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ log (log T)^4),
    Real.norm_of_nonneg hH.le] at h
  exact ⟨exp_log hH,hJ,h,ha,hl,hu⟩

namespace LowerScale
variable {H J a : ℝ} (s : LowerScale H J a)
include s

theorem jpos : 0 < J := by linarith only [s.large]
theorem hpos : 0 < H := s.height ▸ exp_pos J
theorem ja : J ≤ a := by linarith only [s.pos,(div_le_iff₀ s.pos).mp s.upper]
theorem aj : a ≤ J^2 := by
  linarith only [(div_le_div_iff₀ s.jpos s.pos).mp s.lower]

theorem room : 40*a ≤ H := by
  have h : 40 ≤ J^2 := by nlinarith only [s.large]
  exact (mul_le_mul (le_refl (40:ℝ)) s.aj s.pos.le (by norm_num)).trans
    ((mul_le_mul_of_nonneg_right h (sq_nonneg J)).trans (by rw [← pow_add]; exact s.fourth))

theorem kpos : 0 < J/a := div_pos s.jpos s.pos

theorem kappa : 0 ≤ J/a/4 ∧ J/a/4 ≤ 1/10 :=
  ⟨by linarith only [s.kpos],by linarith only [s.upper]⟩

theorem modulus_size :
    let ℓ := ⌊H/(8*a)⌋₊
    (ℓ:ℝ)*a ≤ H/8 ∧ H/16 ≤ (ℓ:ℝ)*(a*(1-4/J)) := by
  intro ℓ
  have ha := s.pos
  have hh := s.hpos
  have hl : H < ((ℓ:ℝ)+1)*(8*a) :=
    (div_lt_iff₀ (by positivity : 0 < 8*a)).mp (Nat.lt_floor_add_one _)
  have hu : (ℓ:ℝ)*(8*a) ≤ H :=
    (le_div_iff₀ (by positivity : 0 < 8*a)).mp (Nat.floor_le (by positivity))
  have hw : 4/J ≤ 1/5 := (div_le_iff₀ s.jpos).mpr (by linarith only [s.large])
  constructor
  · linarith only [hu]
  · linarith only [mul_le_mul_of_nonneg_left hw
        (by positivity : 0 ≤ (ℓ:ℝ)*a), hl,s.room,hh]

theorem euler_cost : 2 * exp (J/4) * (100/J) ≤ 200 * (H/a) := by
  have ha := s.pos
  have hj := s.jpos
  have hh := s.hpos
  have hs : a ≤ exp (J/2) := by
    have hs' : a^2 ≤ exp (J/2)^2 := by
      rw [← exp_natCast_mul,show ((2:ℕ):ℝ)*(J/2) = J by push_cast; ring,s.height]
      exact (pow_le_pow_left₀ ha.le s.aj 2).trans (by rw [← pow_mul]; exact s.fourth)
    nlinarith only [hs',exp_pos (J/2),ha]
  have hu : exp (J/4)*a ≤ H := by
    refine (mul_le_mul_of_nonneg_left hs (exp_pos _).le).trans ?_
    rw [← exp_add,← s.height,exp_le_exp]
    linarith
  have h₁ : exp (J/4) ≤ H/a := (le_div_iff₀ ha).mpr hu
  have h₂ : 100/J ≤ 100 := (div_le_iff₀ hj).mpr (by linarith only [s.large])
  exact (mul_le_mul (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ 2)) h₂
    (by positivity) (by positivity)).trans_eq (by ring)

theorem mass_cost :
    let ℓ := ⌊H/(8*a)⌋₊
    (2:ℝ)^ℓ * exp (-(ℓ:ℝ)*(a*(1-4/J))*(J/a/4)) *
      exp (2 * exp (J/4) * (100/J)) ≤ exp (-(J/a)*H/80) := by
  intro ℓ
  have ha := s.pos
  have hh := s.hpos
  obtain ⟨hu,hl⟩ := s.modulus_size
  have hℓ : (ℓ:ℝ) ≤ H/a := (le_div_iff₀ ha).mpr (by linarith only [hu,hh])
  have hlog : (2:ℝ)^ℓ ≤ exp (H/a) := by
    refine (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
      (show 2 ≤ exp 1 by linarith only [add_one_le_exp 1]) ℓ).trans ?_
    rw [← exp_natCast_mul,mul_one,exp_le_exp]
    exact hℓ
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlog
    (exp_pos _).le) (exp_pos _).le).trans ?_
  rw [← exp_add, ← exp_add, exp_le_exp]
  have hsmall : (1000000:ℝ)*(H/a) ≤ J/a*H :=
    (mul_le_mul_of_nonneg_right s.large (by positivity : 0 ≤ H/a)).trans_eq (by ring)
  have hlo := mul_le_mul_of_nonneg_right hl s.kappa.1
  change H/16 * (J/a/4) ≤ (ℓ:ℝ)*(a*(1-4/J))*(J/a/4) at hlo
  linarith only [hsmall,div_pos hh ha,s.euler_cost,hlo]

theorem absorb_blocks {E : ℝ} (he : E ≤ J/a*H/100) :
    exp E * (H * (exp (-(J/a)*H/80) * exp a)) ≤ 1 := by
  have hlow : H/J ≤ J/a * H :=
    (show H/J = (1/J)*H by ring).trans_le
      (mul_le_mul_of_nonneg_right s.lower s.hpos.le)
  have hbig : 800*J^2 ≤ H/J := by
    rw [le_div_iff₀ s.jpos]
    refine le_trans ?_ s.fourth
    have h := mul_le_mul_of_nonneg_right
      (by linarith only [s.large] : (800:ℝ) ≤ J) (pow_nonneg s.jpos.le 3)
    linarith only [h]
  have heq : exp E * (H * (exp (-(J/a)*H/80) * exp a)) =
      exp (E + (J + (-(J/a)*H/80 + a))) := by
    rw [exp_add,exp_add,exp_add,s.height]
  rw [heq, exp_le_one_iff]
  linarith only [hlow,hbig,s.aj,s.ja,he]

end LowerScale
end ShellAnalysis.V08
