import ShellAnalysis.Paper2MomentIntegral
import ShellAnalysis.Paper2MomentPowers

/-! # Paper 2, §7. From local estimates to the full moment

On any one chosen arc, keep two powers of the norm and use the
pointwise bound for the remaining p-2 powers. Summing the resulting
nonnegative majorants requires no disjointness or measurable choice. -/
noncomputable section
namespace ShellAnalysis.Paper2
open Real MeasureTheory Finset V08

variable {X P k p δ : ℝ} {c : ℕ → ℂ}

private theorem power_split {u Y : ℝ} (hp : 2 ≤ p) (hu : 0 ≤ u) (hy : u ≤ Y) :
    u^p ≤ Y^(p-2) * u^2 := by
  have hd := sub_nonneg.mpr hp
  have he : u^p = u^(p-2) * u^2 := by
    rw [← Real.rpow_two,← Real.rpow_add_of_nonneg hu hd (by norm_num),sub_add_cancel]
  rw [he]
  exact mul_le_mul_of_nonneg_right (rpow_le_rpow hu hy hd) (sq_nonneg _)

theorem moment_at_arc (hk : 2 < k) (hp : 2 ≤ p) (hx : 0 < X)
    {A R t ξ : ℝ} (ha : 1 ≤ A) (hr : A ≤ R)
    {x : ℕ × ℕ} {j : ℕ} (hx' : x ∈ arcSet A) (hj : j ∈ range 2)
    (ht : t = center x + ξ + (j:ℝ)) (hξ : |ξ| ≤ 2*R/(A*X))
    (hlo : R/2 < (x.1:ℝ)*(1+X*|ξ|))
    (hpt : ‖trigPoly (smoothNumbers X P) c (center x+ξ)‖ ≤
      (psi X P:ℝ)*((x.1:ℝ)*(1+X*|ξ|))^(-(k-2)/(2*k))*X^δ) :
    ‖trigPoly (smoothNumbers X P) c t‖^p ≤
      momentWeight X k p δ (psi X P) R * momentWindow X P A R c t := by
  have hr₀ := zero_lt_one.trans_le (ha.trans hr)
  have hk₀ : 0 < k := by linarith only [hk]
  have hneg : -(k-2)/(2*k) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sub_nonneg.mpr hk.le)) (by positivity)
  have hs := Real.rpow_le_rpow_of_nonpos (half_pos hr₀) hlo.le hneg
  have he : trigPoly (smoothNumbers X P) c t =
      trigPoly (smoothNumbers X P) c (center x+ξ) := by
    rw [ht]
    exact_mod_cast trigPoly_period (smoothNumbers X P) c (center x+ξ) (j:ℤ)
  have hsup := hpt.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)) (by positivity : 0 ≤ X^δ))
  rw [← he] at hsup
  exact (power_split hp (norm_nonneg _) hsup).trans
    (mul_le_mul_of_nonneg_left (moment_window_ge hx' hj ht hξ c) (by positivity))

theorem moment_sum (hx : 0 < X) (hp : 2 ≤ p) {G B : ℝ} (hg : 0 ≤ G) (hb : 0 < B)
    (S : Finset (ℝ × ℝ)) (hs : (S.card:ℝ) ≤ B)
    (hz : ∀ z ∈ S, 1 ≤ z.1 ∧ z.1 ≤ z.2 ∧ z.2 ≤ 8*√X)
    (W : ℝ → ℝ) (hw : ∀ z ∈ S, 0 ≤ W z.2)
    (hmajor : ∀ t ∈ Set.Icc (0:ℝ) 1, ∃ z ∈ S,
      ‖trigPoly (smoothNumbers X P) c t‖^p ≤ W z.2 * momentWindow X P z.1 z.2 c t)
    (hcost : ∀ z ∈ S, 2*B*(W z.2 * localMeanSquare X P z.1 z.2 c) ≤ G) :
    (∫ t in Set.Icc (0:ℝ) 1, ‖trigPoly (smoothNumbers X P) c t‖^p) ≤ G := by
  let F (z : ℝ × ℝ) (t : ℝ) := W z.2 * momentWindow X P z.1 z.2 c t
  let μ := volume.restrict (Set.Icc (0:ℝ) 1)
  have hFi (z : ℝ × ℝ) (_ : z ∈ S) : Integrable (F z) μ :=
    Integrable.const_mul (moment_window_int X P z.1 z.2 c) (W z.2)
  have hsum := integrable_finsetSum S hFi
  have hi : Integrable (fun t => ‖trigPoly (smoothNumbers X P) c t‖^p) μ :=
    ((trigPoly_cont _ _).norm.rpow_const (fun _ =>
      Or.inr (by linarith only [hp] : 0 ≤ p))).integrableOn_Icc
  have hle : (∫ t, ‖trigPoly (smoothNumbers X P) c t‖^p ∂μ) ≤
      ∫ t, ∑ z ∈ S, F z t ∂μ := by
    refine setIntegral_mono_on hi hsum measurableSet_Icc ?_
    intro t ht
    obtain ⟨z,hz',he⟩ := hmajor t ht
    exact he.trans (single_le_sum (f := fun z => F z t)
      (fun y hy => mul_nonneg (hw y hy) (moment_window_nonneg _ _ _ _ _ _)) hz')
  rw [integral_finsetSum S hFi] at hle
  refine hle.trans ?_
  calc
    _ ≤ ∑ _z ∈ S, G/B := by
      refine sum_le_sum fun z h => ?_
      unfold F μ
      rw [integral_const_mul,le_div_iff₀ hb]
      have hmass := moment_window_bound hx (hz z h).1 (hz z h).2.1 P c
      refine (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hmass (hw z h)) hb.le).trans ?_
      exact le_trans (le_of_eq (by ring)) (hcost z h)
    _ = (S.card:ℝ)*(G/B) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ B*(G/B) := mul_le_mul_of_nonneg_right hs (div_nonneg hg hb.le)
    _ = G := mul_div_cancel₀ _ hb.ne'

end ShellAnalysis.Paper2
