import ShellAnalysis.Paper2LocalPoint
import ShellAnalysis.Paper2LocalParseval

/-! # Paper 2, §5. Integrating the row estimate

Each row contributes on its own active arcs. After removing the
stopping indicator, coprimality of u with q/g is still enforced. -/
noncomputable section
namespace ShellAnalysis.Paper2
open MeasureTheory Finset V08

def rowMass (X P A h : ℝ) (c : ℕ → ℂ) (z : ℕ × ℕ) :=
  localMass (activeArcs A z.1 z.2) h (fun x t => rowPoly X P c z (center x+t))

private theorem integrate_rows (s : Finset (ℕ × ℕ)) (T : Finset (ℕ × ℕ))
    (a : ℕ × ℕ → Finset (ℕ × ℕ)) (F : ℝ → ℂ) (G : ℕ × ℕ → ℝ → ℂ)
    {h : ℝ} (hh : 0 ≤ h) (M N : ℝ) (hs : ∀ z, a z ⊆ s)
    (hf : Continuous F) (hg : ∀ z, Continuous (G z))
    (hp : ∀ x ∈ s, ∀ t : ℝ, ‖F (center x+t)‖^2 ≤ M + N *
      ∑ z ∈ T, if x ∈ a z then ‖G z (center x+t)‖^2 else 0) :
    localMass s h (fun x t => F (center x+t)) ≤ (s.card:ℝ)*(2*h)*M +
      N * ∑ z ∈ T, localMass (a z) h (fun x t => G z (center x+t)) := by
  let f (x z : ℕ × ℕ) (t : ℝ) := if x ∈ a z then ‖G z (center x+t)‖^2 else 0
  let μ := volume.restrict (Set.Icc (-h) h)
  have hi (x z : ℕ × ℕ) : Integrable (f x z) μ := by
    have hcont : Continuous (f x z) := by
      unfold f
      by_cases hz : x ∈ a z
      · simp only [ite_eq_left hz]
        exact ((hg z).comp (continuous_const.add continuous_id)).norm.pow 2
      · simp only [ite_eq_right hz]
        exact continuous_const
    exact hcont.integrableOn_Icc
  have hpoint (x) (hx : x ∈ s) :
      (∫ t in Set.Icc (-h) h, ‖F (center x+t)‖^2) ≤
        (2*h)*M + N * ∑ z ∈ T, ∫ t, f x z t ∂μ := by
    have hff : Integrable (fun t => ‖F (center x+t)‖^2) μ :=
      ((hf.comp (continuous_const.add continuous_id)).norm.pow 2).integrableOn_Icc
    have hsum := integrable_finsetSum T (fun z _ => hi x z)
    have hc : Integrable (fun _ : ℝ => M) μ := continuous_const.integrableOn_Icc
    have he := integral_mono hff (hc.add (hsum.const_mul N)) (fun t => hp x hx t)
    refine he.trans_eq ?_
    change (∫ t, M + N * (∑ z ∈ T, f x z t) ∂μ) = _
    rw [integral_add hc (hsum.const_mul N),integral_const_mul,
      integral_finsetSum T (fun z _ => hi x z)]
    unfold μ
    rw [setIntegral_const,smul_eq_mul,Real.volume_real_Icc_of_le (by linarith),
      show h - -h = 2*h by ring]
  refine (sum_le_sum hpoint).trans_eq ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_assoc,← mul_sum,sum_comm]
  congr 2
  apply sum_congr rfl
  intro z hz
  have he : a z = s.filter fun x => x ∈ a z :=
    by ext x; rw [mem_filter]; exact ⟨fun hx => ⟨hs z hx,hx⟩,And.right⟩
  unfold localMass
  rw [he, sum_filter]
  apply sum_congr rfl
  intro x _
  unfold f μ
  by_cases hx : x ∈ a z <;> simp [hx]

set_option maxHeartbeats 600000 in
theorem local_sum_bound {X P A B R E : ℝ} (hx : 0 < X) (ha : 1 ≤ A) (hr : A ≤ R)
    (hp : 1 ≤ P) (hb : 1/64 ≤ B)
    (ht : ∀ q : ℕ, 0 < q → (q:ℝ) ≤ A → (q.divisors.card:ℝ) ≤ E)
    {c : ℕ → ℂ} (hc : ∀ n, ‖c n‖ ≤ 1) :
    localMeanSquare X P A R c ≤
      (arcSet A).card * (2*(2*R/(A*X))) * (2*(E*psi B P)^2) +
      2*(E*(localU B P).card) *
        ∑ z ∈ localPairs A B P, rowMass X P A (2*R/(A*X)) c z := by
  have ha₀ := zero_lt_one.trans_le ha
  have hr₀ := ha₀.trans_le hr
  refine integrate_rows (arcSet A) (localPairs A B P) (fun z => activeArcs A z.1 z.2)
    (trigPoly (smoothNumbers X P) c) (rowPoly X P c) (h := 2*R/(A*X)) (by positivity)
    (2*(E*psi B P)^2) (2*(E*(localU B P).card))
    (fun _ => filter_subset _ _) (trigPoly_cont _ _) ?_ ?_
  · intro z
    unfold rowPoly
    exact (trigPoly_cont _ _).comp (continuous_const.mul continuous_id)
  · intro x h v
    have hm := mem_arcSet.mp h
    exact local_point (x := x) (A := A) (E := E) (B := B) (P := P) (c := c)
      h hp hb (ht _ (Nat.zero_lt_of_lt hm.2.2.1) hm.2.1) X hc (center x+v)

end ShellAnalysis.Paper2
