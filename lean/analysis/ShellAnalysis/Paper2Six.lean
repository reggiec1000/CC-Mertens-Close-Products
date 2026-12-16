import ShellAnalysis.Paper2Moments
import ShellAnalysis.Paper2Fourth
import ShellAnalysis.Paper2FourthLower

/-! # Paper 2, Theorem 6(i). Additive energy and its sharp range

Use the multiplicative sequence 1 for the upper estimate on the
unweighted count. The comparison for general coefficients is a separate
finite Fourier calculation and needs no multiplicativity. -/
noncomputable section
namespace ShellAnalysis.Paper2
open Filter Real Topology MeasureTheory V08

private theorem loss_four {k : ℝ} (hk : 2 < k) :
    momentLoss k 4 = 1/k - min (1/k) ((k-2)/(2*k)) := by
  have hk₀ : 0 < k := by linarith only [hk]
  have he : (4-2)*(k-2)/(4*k) = (k-2)/(2*k) := by field_simp; ring
  rw [momentLoss,he]
  rcases le_total (1/k) ((k-2)/(2*k)) with h|h
  · rw [min_eq_left h,sub_self,max_eq_left (sub_nonpos.mpr h)]
  · rw [min_eq_right h,max_eq_right (sub_nonneg.mpr h)]

private theorem scale_four {X k ε Ψ : ℝ} (hx : 0 < X) (hk : 2 < k) (hp : 0 ≤ Ψ)
    (hu : Ψ ≤ X^(1-1/k+ε/2)) :
    Ψ^4 / X * X^(momentLoss k 4 + ε/2) ≤
      Ψ^3 * X^(-min (1/k) ((k-2)/(2*k)) + ε) := by
  calc
    _ = Ψ^3 * (Ψ / X * X^(momentLoss k 4 + ε/2)) := by ring
    _ ≤ Ψ^3 * (X^(1-1/k+ε/2) / X * X^(momentLoss k 4 + ε/2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hu hx.le) (by positivity)) (by positivity)
    _ = _ := by
      rw [show X^(1-1/k+ε/2) / X = X^((1-1/k+ε/2)-1) by rw [rpow_sub hx,rpow_one],
        ← rpow_add hx,loss_four hk]
      ring_nf

private theorem sharp_four {X k ε Ψ Z : ℝ} (hx : 1 ≤ X) (hk : 4 ≤ k) (he : 0 < ε)
    (hlarge : 2 ≤ X^ε) (hl : Ψ^4 / (2*X) ≤ Z)
    (hu : Z ≤ Ψ^4 / X * X^(momentLoss k 4+ε/2)) :
    Ψ^4 * X^(-1-ε) ≤ Z ∧ Z ≤ Ψ^4 * X^(-1+ε) := by
  have hx₀ := zero_lt_one.trans_le hx
  have hk₀ : 0 < k := by linarith only [hk]
  have hs : 1/k ≤ (k-2)/(2*k) := by
    rw [div_le_div_iff₀ hk₀ (by positivity)]
    nlinarith only [hk,hk₀]
  have hz : momentLoss k 4 = 0 := by
    rw [loss_four (by linarith only [hk]),min_eq_left hs,sub_self]
  constructor
  · refine le_trans ?_ hl
    rw [rpow_sub hx₀,rpow_neg_one]
    calc
      _ = Ψ^4 / (X^ε*X) := by ring
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_right hlarge hx₀.le)
  · rw [hz,zero_add] at hu
    rw [rpow_add hx₀,rpow_neg_one]
    exact hu.trans ((mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_exponent_le hx (show ε/2 ≤ ε by linarith))
      (by positivity : 0 ≤ Ψ^4/X)).trans_eq (by ring))

/-- Theorem 6(i). Upper bound for every bounded sequence, the explicit
energy saving, and the two-sided exponent statement for k ≥ 4. -/
theorem energy_bound {ι : Type} {L : Filter ι} {X P : ι → ℝ} {k : ℝ}
    (hk : 2 < k) (hx : Tendsto X L atTop) (hy : ∀ᶠ i in L, 0 < P i)
    (h : Tendsto (fun i => log (P i)/log (log (X i))) L (𝓝 k)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in L,
      let D := smoothNumbers (X i) (P i)
      let Ψ := (psi (X i) (P i):ℝ)
      (∀ c : ℕ → ℂ, (∀ n, ‖c n‖ ≤ 1) →
        (∫ t in Set.Icc (0:ℝ) 1, ‖trigPoly D c t‖^4) ≤ V07.energy D) ∧
      V07.energy D ≤ Ψ^3 * X i^(-min (1/k) ((k-2)/(2*k)) + ε) ∧
      (4 ≤ k → Ψ^4 * X i^(-1-ε) ≤ V07.energy D ∧ V07.energy D ≤ Ψ^4 * X i^(-1+ε)) := by
  intro ε he
  have hk₁ : 1 < k := by linarith only [hk]
  have hm : PointMult (fun _ => 1) := by intro _ _ _ _ _; simp
  filter_upwards [moment_bound hk (by norm_num : (2:ℝ) ≤ 4) hx hy h _ (half_pos he),
    smooth_count_full hk₁ (le_rfl : (1:ℝ) ≤ 1) hx hy h _ (half_pos he),
    hx.eventually_ge_atTop 1, ((tendsto_rpow_atTop he).comp hx).eventually_ge_atTop 2]
    with i hM hψ hi hbig
  have hx₀ := zero_lt_one.trans_le hi
  have hu := hM (fun _ => 1) (by simp) hm
  have hfour (v : ℝ) : v^(4:ℝ) = v^4 := by
    rw [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num,rpow_natCast]
  simp only [hfour,fourth_eq_energy] at hu
  refine ⟨fun _ hc => fourth_le_energy _ hc,
    hu.trans (scale_four hx₀ hk (Nat.cast_nonneg _) hψ.2.1),?_⟩
  intro hk'
  have hl := energy_lower hx₀ (smoothNumbers (X i) (P i)) fun _ hn =>
    ⟨(mem_smoothNumbers.mp hn).1,(mem_smoothNumbers.mp hn).2.1⟩
  exact sharp_four hi hk' he hbig hl hu

end ShellAnalysis.Paper2
