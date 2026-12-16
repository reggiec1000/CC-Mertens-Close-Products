import ShellAnalysis.ConductorRankin08
import ShellAnalysis.ConductorTotient08
import ShellAnalysis.LowerScale08
import ShellAnalysis.Rankin08
import ShellAnalysis.Mass08

/-! # Paper 1, §4.3. Mass above each conductor

Fix κ = k/4 and ℓ = floor(H/(8a)). All moduli have exactly ℓ prime
factors with multiplicity. This avoids a variable stopping time. The
Rankin weight on the complementary product absorbs its actual size.
-/
noncomputable section
namespace ShellAnalysis.V08
open Real Finset V07 ShellAnalysis.CloseProducts

def lowerModuli (ps : Finset ℕ) (H a : ℝ) := bandProducts ps ⌊H/(8*a)⌋₊

variable {ps : Finset ℕ} {H J a : ℝ}

theorem lower_euler (s : LowerScale H J a)
    (hp : ∀ p ∈ ps, Nat.Prime p ∧ exp (a*(1-4/J)) ≤ (p:ℝ) ∧ (p:ℝ) ≤ exp a) :
    Shell.Rankin.euler ps.toList (rank (1-J/a/4)) ≤ exp (2 * exp (J/4) * (100/J)) := by
  have hj := s.jpos
  have hj' : 20 ≤ J/4 := by linarith only [s.large]
  have hk : J/4/a ≤ 3/5 := by
    rw [show J/4/a = J/a/4 by ring]
    linarith only [s.kappa.2]
  have hwide (p : ℕ) (h : p ∈ ps) :
      exp (a*(1-4/(J/4))) ≤ (p:ℝ) ∧ (p:ℝ) ≤ exp a := by
    refine ⟨le_trans ?_ (hp p h).2.1,(hp p h).2.2⟩
    apply exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ s.pos.le
    exact sub_le_sub_left (div_le_div_of_nonneg_left (by norm_num)
      (by positivity) (by linarith only [hj] : J/4 ≤ J)) _
  rw [show J/a/4 = J/4/a by ring]
  refine (band_euler_bound s.pos hj' hk hwide).trans (exp_le_exp.mpr ?_)
  exact mul_le_mul_of_nonneg_left (critical_mass (by linarith only [s.large]) s.ja hp)
    (by positivity)

theorem conductor_mass (s : LowerScale H J a)
    (hp : ∀ p ∈ ps, Nat.Prime p ∧ exp (a*(1-4/J)) ≤ (p:ℝ) ∧ (p:ℝ) ≤ exp a)
    {f : ℕ} (hf : 0 < f) :
    (∑ d ∈ lowerModuli ps H a, if f ∣ d then 1 / (d.totient:ℝ) else 0) ≤
      exp (-(J/a)*H/80) * (f:ℝ)^(J/a/4-1) := by
  let ℓ := ⌊H/(8*a)⌋₊
  let κ := J/a/4
  let A := (2:ℝ)^ℓ * exp (-(ℓ:ℝ)*(a*(1-4/J))*κ)
  let B := (f:ℝ)^(κ-1)
  have hk : 0 < 1-κ := sub_pos.mpr (s.kappa.2.trans_lt (by norm_num))
  have hn : 0 ≤ A * B := by unfold A B; positivity
  calc
    _ ≤ A * B * ∑ d ∈ bandProducts ps ℓ, if f ∣ d then rank (1-κ) (d/f) else 0 := by
      rw [mul_sum]
      refine sum_le_sum fun d hd => ?_
      by_cases h : f ∣ d
      · rw [ite_eq_left h,ite_eq_left h]
        exact conductor_factor hp hd hf h s.kappa.1
      · rw [ite_eq_right h,ite_eq_right h,mul_zero]
    _ ≤ A * B * exp (2 * exp (J/4) * (100/J)) :=
      mul_le_mul_of_nonneg_left
        ((conductor_rankin (fun p h => (hp p h).1) hf hk).trans (lower_euler s hp)) hn
    _ ≤ _ := by
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_right s.mass_cost (by unfold B; positivity)

theorem conductor_block_mass (s : LowerScale H J a)
    (hp : ∀ p ∈ ps, Nat.Prime p ∧ exp (a*(1-4/J)) ≤ (p:ℝ) ∧ (p:ℝ) ≤ exp a)
    {F f : ℕ} (hF : 0 < F) (hf : F ≤ f) :
    (∑ d ∈ lowerModuli ps H a, if f ∣ d then 1 / (d.totient:ℝ) else 0) ≤
      exp (-(J/a)*H/80) * (F:ℝ)^(-(9/10:ℝ)) := by
  have hF₀ : (1:ℝ) ≤ F := by exact_mod_cast hF
  refine (conductor_mass s hp (hF.trans_le hf)).trans
    (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le)
  exact (rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr hF)
    (Nat.cast_le.mpr hf) (by linarith only [s.kappa.2] : J/a/4-1 ≤ 0)).trans
      (rpow_le_rpow_of_exponent_le hF₀ (by linarith only [s.kappa.2]))

end ShellAnalysis.V08
