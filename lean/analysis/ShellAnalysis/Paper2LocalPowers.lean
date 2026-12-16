import ShellAnalysis.Paper2LocalData

/-! # Paper 2, §5. Combining the two contributions

With X = BY, the common scale is B^(2α−1) Y^α. The contribution
from integers below the stopping threshold uses at most 32 E^4,
and the contribution of the rows uses at most 200 E^9. -/
noncomputable section
namespace ShellAnalysis.Paper2
open Real

theorem local_combine {X B Y E α ε V U L T : ℝ}
    (hb : 0 < B) (hy : 1 ≤ Y) (hx : X = B*Y) (ha : 0 < α) (he : 1 ≤ E)
    (hloss : 1000*E^10 ≤ X^ε) (hv : 0 ≤ V) (hv' : V ≤ B^α*E)
    (hu : 0 ≤ U) (hu' : U ≤ B^α*E^2) (ht : T ≤ U * (100*E^4*Y^α/B))
    (hl : L ≤ 16/B*(2*(E*V)^2) + 2*(E*U)*T) : L ≤ X^(2*α-1+ε)*Y^(1-α) := by
  have hy₀ := zero_lt_one.trans_le hy
  have he₀ := zero_lt_one.trans_le he
  have hx₀ := (mul_pos hb hy₀).trans_eq hx.symm
  let K := (B^α)^2 * Y^α / B
  have hk : 0 ≤ K := by unfold K; positivity
  have heq : K = X^(2*α-1)*Y^(1-α) := by
    rw [hx,mul_rpow hb.le hy₀.le,mul_assoc,← rpow_add hy₀,
      show 2*α-1+(1-α) = α by ring,rpow_sub hb,rpow_one,
      show 2*α = α+α by ring,rpow_add hb]
    unfold K
    ring
  have h₁ : 16/B*(2*(E*V)^2) ≤ 32*E^4*K := by
    calc
      _ ≤ 16/B*(2*(E*(B^α*E))^2) := by gcongr
      _ ≤ 16/B*(2*(E*(B^α*E))^2)*Y^α :=
        le_mul_of_one_le_right (by positivity) (one_le_rpow hy ha.le)
      _ = _ := by unfold K; ring
  have h₂ : 2*(E*U)*T ≤ 200*E^9*K := by
    refine (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 2*(E*U))).trans ?_
    calc
      _ ≤ 2*(E*(B^α*E^2))*((B^α*E^2)*(100*E^4*Y^α/B)) := by gcongr
      _ = _ := by unfold K; ring
  have h₃ : 32*E^4 + 200*E^9 ≤ X^ε := by
    refine le_trans ?_ hloss
    linarith only [pow_le_pow_right₀ he (show 4 ≤ 10 by decide),
      pow_le_pow_right₀ he (show 9 ≤ 10 by decide),pow_nonneg he₀.le 10]
  refine (hl.trans (add_le_add h₁ h₂)).trans ?_
  rw [← add_mul]
  refine (mul_le_mul_of_nonneg_right h₃ hk).trans_eq ?_
  rw [heq,rpow_add hx₀]
  ring

end ShellAnalysis.Paper2
