import ShellAnalysis.CloseProducts
import ShellAnalysis.Expansion
import ShellAnalysis.Localization
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Fourier localization of the actual prime moment (§§3.1–3.2).
Only the majorizing measure needs compact frequency support. -/

noncomputable section
open MeasureTheory Set Filter
open Shell Shell.Examples Shell.Aggregate
namespace ShellAnalysis

/-- A version of Lemma 2.2 with the absolute constant left free. -/
structure Majorant (μ : Measure ℝ) (A T : ℝ) : Prop where
  dominates : volume.restrict (Icc T (2*T)) ≤ μ
  mass : μ.real univ ≤ A*T
  support : ∀ n m : ℕ, 1/T < |Real.log (n:ℝ) - Real.log (m:ℝ)| →
    (∫ t, wave n t * star (wave m t) ∂μ) = 0

private abbrev Pair := List ℕ × List ℕ

private def term (c : ℕ → ℂ) (z : Pair) (t : ℝ) : ℂ :=
  ((z.1.map c).prod * star (z.2.map c).prod) *
    (wave z.1.prod t * star (wave z.2.prod t))

private theorem norm_term (c : ℕ → ℂ) (z : Pair) (t : ℝ) :
    ‖term c z t‖ = ‖(z.1.map c).prod‖ * ‖(z.2.map c).prod‖ := by
  simp only [term, norm_mul, norm_star, norm_wave, mul_one]

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {P r D : ℕ} {A T : ℝ}

private theorem int_term (c : ℕ → ℂ) (z : Pair) : Integrable (term c z) μ := by
  have hc : Continuous (term c z) := by unfold term wave; fun_prop
  exact (integrable_const _).mono' hc.aestronglyMeasurable
    (Eventually.of_forall fun t => (norm_term c z t).le)

private theorem expansion_bound (c : ℕ → ℂ) (h : Majorant μ A T) :
    (∫ t in Icc T (2*T), ‖poly P c t‖^(2*r)) ≤
      ‖∑ z ∈ (square P r).toFinset, ∫ t, term c z t ∂μ‖ := by
  have hi := integrable_finsetSum (μ := μ) (f := term c) (square P r).toFinset
    (fun z _ => int_term c z)
  have he : (fun t => ∑ z ∈ (square P r).toFinset, term c z t) =
      (fun t => (↑(‖poly P c t‖^(2*r)) : ℂ)) := by
    funext t
    exact (expand_square P r c t).symm
  have hnon : ∀ t, 0 ≤ ‖poly P c t‖^(2*r) := fun t => by positivity
  have eq : (fun t => ‖∑ z ∈ (square P r).toFinset, term c z t‖) =
      (fun t => ‖poly P c t‖^(2*r)) := by
    funext t
    rw [congrFun he t, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hnon t)]
  have hf := hi.norm
  rw [eq] at hf
  rw [← integral_finsetSum _ (fun z _ => int_term c z), he, integral_complex_ofReal,
    Complex.norm_real, Real.norm_eq_abs]
  exact (integral_mono_measure h.dominates (Eventually.of_forall hnon) hf).trans (le_abs_self _)

/-- Fourier localization pays for exactly the close ordered pairs, with no
factor from the number of representations of either integer. -/
theorem localized (c : ℕ → ℂ) (hc : ∀ p ∈ primes P, ‖c p‖ ≤ Real.sqrt (2/(P:ℝ)))
    (ht : 0 < T) (len : (P:ℝ)^r ≤ T*(D:ℝ)) (h : Majorant μ A T) :
    (∫ t in Icc T (2*T), ‖poly P c t‖^(2*r)) / T ≤
      A * ((2/(P:ℝ))^r * ((closePairs P r D).length:ℝ)) := by
  have hnd : (closePairs P r D).Nodup :=
    List.Nodup.sublist List.filter_sublist (square_nodup P r)
  have hsub : (closePairs P r D).toFinset ⊆ (square P r).toFinset := by
    intro z hz
    exact List.mem_toFinset.mpr (List.mem_of_mem_filter (List.mem_toFinset.mp hz))
  have hs : (∑ z ∈ (closePairs P r D).toFinset, ∫ t, term c z t ∂μ) =
      ∑ z ∈ (square P r).toFinset, ∫ t, term c z t ∂μ := by
    apply Finset.sum_subset hsub
    rintro ⟨xs, ys⟩ hxy hn
    rw [square_finset, Finset.mem_product, List.mem_toFinset, List.mem_toFinset] at hxy
    have hg : 1/T < |Real.log (xs.prod:ℝ) - Real.log (ys.prod:ℝ)| :=
      lt_of_not_ge fun hlog => hn (List.mem_toFinset.mpr
        (Localization.close ht len hxy.1 hxy.2 hlog))
    simp only [term, integral_const_mul, h.support xs.prod ys.prod hg, mul_zero]
  rw [div_le_iff₀ ht]
  refine (expansion_bound c h).trans ?_
  rw [← hs]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _z ∈ (closePairs P r D).toFinset, (2/(P:ℝ))^r * (A*T) := by
      apply Finset.sum_le_sum
      rintro ⟨xs, ys⟩ hz
      obtain ⟨hx, hy, _⟩ := mem_closePairs.mp (List.mem_toFinset.mp hz)
      apply le_trans _ (mul_le_mul_of_nonneg_left h.mass (by positivity))
      apply norm_integral_le_of_norm_le_const
      exact Eventually.of_forall fun t => (norm_term _ _ _).trans_le
        (Localization.weight c hc hx hy)
    _ = _ := by
      rw [Finset.sum_const, List.toFinset_card_of_nodup hnd, nsmul_eq_mul]
      ring

end ShellAnalysis
