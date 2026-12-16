import ShellAnalysis.Critical08

/-! # Paper 1, §4.3. Summing the bounds after cancellation

The lower-range moment costs 200 for each surviving factor. The
cancelled factors contribute the reciprocal prime mass at most 100/J.
The binomial theorem combines the two contributions at scale 300/J.
-/
namespace ShellAnalysis.V08
open Finset Real

theorem lower_sum {r : ℕ} {I : Finset ℕ} {ω J E C : ℝ} {M : ℕ → ℝ}
    (hr : 1 ≤ r) (hi : I ⊆ range (r+1)) (hw : 0 ≤ ω) (hw' : ω ≤ 100/J)
    (hj : 0 < J) (hc : 0 < C)
    (hm : ∀ c ∈ I, exp E * M (r-c) ≤ (200:ℝ)^(r-c) * (2*C+2)) :
    2 * (∑ c ∈ I, (r.choose c:ℝ) * ω^c * exp E * (1/J)^(r-c) * M (r-c)) ≤
      ((2*(2*C+2)*300)/J)^r := by
  have hbase : ω + 200/J ≤ 300/J :=
    (add_le_add_left hw' _).trans_eq (by ring)
  have hcost : 2*(2*C+2) ≤ (2*(2*C+2))^r :=
    le_self_pow₀ (by linarith only [hc]) (Nat.ne_of_gt hr)
  calc
    _ ≤ 2 * ((ω + 200/J)^r * (2*C+2)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      rw [add_pow, sum_mul]
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hi (by intros; positivity))
      refine sum_le_sum fun c h => ?_
      calc
        _ = ω^c * (1/J)^(r-c) * (r.choose c:ℝ) * (exp E * M (r-c)) := by ring
        _ ≤ ω^c * (1/J)^(r-c) * (r.choose c:ℝ) * ((200:ℝ)^(r-c) * (2*C+2)) :=
          mul_le_mul_of_nonneg_left (hm c h) (by positivity)
        _ = _ := by rw [show (200:ℝ)/J = 1/J*200 by ring, mul_pow]; ring
    _ = 2*(2*C+2) * (ω + 200/J)^r := by ring
    _ ≤ (2*(2*C+2))^r * (300/J)^r :=
      mul_le_mul hcost (pow_le_pow_left₀ (by positivity) hbase r)
        (by positivity) (by positivity)
    _ = _ := by rw [← mul_pow, ← mul_div_assoc]

end ShellAnalysis.V08
