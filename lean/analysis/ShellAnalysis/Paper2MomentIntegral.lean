import ShellAnalysis.Paper2Point

/-! # Paper 2, §7. Integrating over the cover

We only need a suitable approximation at each point. A sum of nonnegative
functions on the full arcs majorizes the integrand. The two translates
allow for a center at 1 represented by the reduced fraction 0/1. -/
noncomputable section
namespace ShellAnalysis.Paper2
open Real MeasureTheory Finset V08

private def translatedArc (h : ℝ) (x : ℕ × ℕ) (j : ℕ) : Set ℝ :=
  Set.Icc (center x+j+ -h) (center x+j+h)

private def window (D : Finset ℕ) (c : ℕ → ℂ) (h : ℝ) (x : ℕ × ℕ) (j : ℕ) : ℝ → ℝ :=
  (translatedArc h x j).indicator (fun t => ‖trigPoly D c t‖^2)

private theorem window_nonneg (D : Finset ℕ) (c : ℕ → ℂ) (h : ℝ) (x : ℕ × ℕ)
    (j : ℕ) (t : ℝ) : 0 ≤ window D c h x j t := by
  unfold window
  exact Set.indicator_nonneg (fun _ _ => sq_nonneg _) _

private theorem window_int (D : Finset ℕ) (c : ℕ → ℂ) (h : ℝ) (x : ℕ × ℕ) (j : ℕ) :
    IntegrableOn (window D c h x j) (Set.Icc 0 1) volume :=
  Integrable.indicator ((trigPoly_cont D c).norm.pow 2).integrableOn_Icc measurableSet_Icc

private theorem window_bound (D : Finset ℕ) (c : ℕ → ℂ) {h : ℝ} (hh : 0 ≤ h)
    (x : ℕ × ℕ) (j : ℕ) :
    (∫ t in Set.Icc (0:ℝ) 1, window D c h x j t) ≤
      ∫ ξ in Set.Icc (-h) h, ‖trigPoly D c (center x+ξ)‖^2 := by
  unfold window translatedArc
  rw [setIntegral_indicator measurableSet_Icc]
  refine (setIntegral_mono_set ((trigPoly_cont D c).norm.pow 2).integrableOn_Icc
    (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    (Filter.Eventually.of_forall Set.inter_subset_right)).trans_eq ?_
  have hle : center x + (j:ℝ) + -h ≤ center x + (j:ℝ) + h := by linarith
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hle,
    ← intervalIntegral.integral_comp_add_left,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (neg_le_self hh)]
  have hper (ξ : ℝ) : trigPoly D c (center x+(j:ℝ)+ξ) = trigPoly D c (center x+ξ) := by
    rw [add_right_comm]
    exact_mod_cast trigPoly_period D c (center x+ξ) (j:ℤ)
  refine intervalIntegral.integral_congr fun ξ _ => ?_
  exact congrArg (fun z : ℂ => ‖z‖^2) (hper ξ)

/-- Sum of squared norms on all the translated arcs at scales A,R. -/
def momentWindow (X P A R : ℝ) (c : ℕ → ℂ) (t : ℝ) : ℝ :=
  ∑ x ∈ arcSet A, ∑ j ∈ range 2,
    window (smoothNumbers X P) c (2*R/(A*X)) x j t

theorem moment_window_nonneg (X P A R : ℝ) (c : ℕ → ℂ) (t : ℝ) :
    0 ≤ momentWindow X P A R c t :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => window_nonneg _ _ _ _ _ _

theorem moment_window_int (X P A R : ℝ) (c : ℕ → ℂ) :
    IntegrableOn (momentWindow X P A R c) (Set.Icc 0 1) volume :=
  integrable_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ => window_int _ _ _ _ _

theorem moment_window_ge {X P A R t ξ : ℝ} {x : ℕ × ℕ} {j : ℕ}
    (hx : x ∈ arcSet A) (hj : j ∈ range 2)
    (ht : t = center x + ξ + (j:ℝ)) (hξ : |ξ| ≤ 2*R/(A*X)) (c : ℕ → ℂ) :
    ‖trigPoly (smoothNumbers X P) c t‖^2 ≤ momentWindow X P A R c t := by
  let W := window (smoothNumbers X P) c (2*R/(A*X))
  have hm : t ∈ translatedArc (2*R/(A*X)) x j := by
    obtain ⟨hl,hu⟩ := abs_le.mp hξ
    exact ⟨by linarith only [ht,hl],by linarith only [ht,hu]⟩
  have hw (y i) : 0 ≤ W y i t := window_nonneg _ _ _ _ _ _
  calc
    _ = W x j t := (Set.indicator_of_mem hm _).symm
    _ ≤ ∑ i ∈ range 2, W x i t := single_le_sum (fun i _ => hw x i) hj
    _ ≤ _ := single_le_sum (f := fun y => ∑ i ∈ range 2, W y i t)
      (fun y _ => sum_nonneg fun i _ => hw y i) hx

theorem moment_window_bound {X A R : ℝ} (hx : 0 < X) (ha : 1 ≤ A) (hr : A ≤ R)
    (P : ℝ) (c : ℕ → ℂ) :
    (∫ t in Set.Icc (0:ℝ) 1, momentWindow X P A R c t) ≤ 2*localMeanSquare X P A R c := by
  let D := smoothNumbers X P
  let h := 2*R/(A*X)
  have ha₀ := zero_lt_one.trans_le ha
  have hr₀ := ha₀.trans_le hr
  have hh : 0 ≤ h := by unfold h; positivity
  unfold momentWindow localMeanSquare localMass
  rw [integral_finsetSum _ (fun x _ => integrable_finsetSum _ (fun j _ =>
    window_int D c h x j)),mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [integral_finsetSum _ (fun j _ => window_int D c h x j)]
  exact (sum_le_sum (s := range 2) (fun j _ => window_bound D c hh x j)).trans_eq
    (by rw [sum_const,nsmul_eq_mul,card_range,Nat.cast_ofNat])

end ShellAnalysis.Paper2
