import ShellAnalysis.Paper2Dilations
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Paper 2, §3.3. Depth and cost of the dilation iteration

Choose the number of growth steps before choosing the small input losses.
This keeps the depth independent of the modulus and the factor sets.
-/
namespace ShellAnalysis.Paper2
open Real Filter

/-- Once Q^(γ/2) ≥ 2, each step gains at least Q^(γ/2) until the
expansion threshold is reached. The depth depends only on γ. -/
theorem iteration_count {γ : ℝ} (hg : 0 < γ) :
    ∃ n : ℕ, ∀ᶠ Q : ℝ in atTop, Q ≤ (Q^γ/2)^n := by
  obtain ⟨n,hn⟩ := exists_nat_ge (2/γ)
  have hexp : 1 ≤ γ/2 * (n:ℝ) := by
    linarith only [(div_le_iff₀ hg).mp hn]
  refine ⟨n,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (half_pos hg)).eventually_ge_atTop 2] with Q hQ h2
  have hq := zero_lt_one.trans_le hQ
  have hstep : Q^(γ/2) ≤ Q^γ/2 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
    refine (mul_le_mul_of_nonneg_left h2 (rpow_nonneg hq.le _)).trans_eq ?_
    rw [← rpow_add hq, add_halves]
  calc
    Q = Q^(1:ℝ) := (rpow_one _).symm
    _ ≤ Q^(γ/2 * (n:ℝ)) := rpow_le_rpow_of_exponent_le hQ hexp
    _ = (Q^(γ/2))^n := rpow_mul_natCast hq.le _ _
    _ ≤ _ := pow_le_pow_left₀ (rpow_nonneg hq.le _) hstep n

/-- Multiplicity of the common input loss in the cost after n steps. -/
def iterationLoss : ℕ → ℕ
  | 0 => 1
  | n+1 => 3*iterationLoss n+1

private theorem cost_exact {N e : ℝ} (hN : 0 < N) (n : ℕ) :
    dilationCost (N^e) (N^e) n = N^(e * (iterationLoss n:ℝ)) := by
  induction n with
  | zero => simp [dilationCost, iterationLoss]
  | succ n ih =>
    rw [dilationCost, ih, ← rpow_mul_natCast hN.le, ← rpow_add hN, iterationLoss]
    push_cast
    ring_nf

/-- The initial set has size at most N^e times N, so its contribution
requires one additional copy of the input loss. -/
theorem iteration_cost {N b δ e : ℝ} (n : ℕ) (hn : 1 ≤ N) (he : 0 < e)
    (hb : b ≤ N^e*N) (hc : e*((iterationLoss n:ℝ)+1) ≤ δ) :
    dilationCost (N^e) (N^e) n * b ≤ N^(1+δ) := by
  have hN := zero_lt_one.trans_le hn
  have hone := one_le_rpow hn he.le
  refine (mul_le_mul_of_nonneg_left hb
    (zero_le_one.trans (cost_ge_one hone hone n))).trans ?_
  rw [cost_exact hN, ← mul_assoc, ← rpow_add hN, ← rpow_add_one hN.ne']
  exact rpow_le_rpow_of_exponent_le hn (by linarith only [hc])

end ShellAnalysis.Paper2
