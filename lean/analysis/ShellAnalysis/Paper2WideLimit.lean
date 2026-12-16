import ShellAnalysis.Paper2WideRange

/-! # Paper 2, Lemma 2.4. A convergent smoothness exponent

A limit greater than one places the entire tail in a fixed compact
interval. The reciprocal exponent then converges on that same tail. -/
noncomputable section
namespace ShellAnalysis.Paper2
open Real Filter Topology

theorem smooth_limit_range {ι : Type} {L : Filter ι} {X P : ι → ℝ} {k : ℝ}
    (hk : 1 < k) (hX : Tendsto X L atTop) (hp : ∀ᶠ i in L, 0 < P i)
    (h : Tendsto (fun i => log (P i)/log (log (X i))) L (𝓝 k)) :
    ∃ l u : ℝ, 1 < l ∧ l ≤ u ∧ ∀ b : ℝ, 0 < b → ∀ᶠ i in L,
      1 < P i ∧ l ≤ log (P i)/log (log (X i)) ∧ log (P i)/log (log (X i)) ≤ u ∧
      |(1-1/k) - (1-log (log (X i))/log (P i))| ≤ b := by
  obtain ⟨l,hl,hlk⟩ := exists_between hk
  have hlu := (hlk.trans (lt_add_one k)).le
  obtain ⟨_,_,_,hwide⟩ := smooth_range_wide hl hlu
  refine ⟨l,k+1,hl,hlu,?_⟩
  intro b hb
  have hinv : Tendsto (fun i => (log (P i)/log (log (X i)))⁻¹) L (𝓝 k⁻¹) :=
    h.inv₀ (zero_lt_one.trans hk).ne'
  filter_upwards [hp,h.eventually (Ioo_mem_nhds hlk (lt_add_one k)),
    hX.eventually (hwide 1 zero_lt_one),Metric.tendsto_nhds.mp hinv b hb]
    with i hpi hir hx hi
  refine ⟨(hx (P i) hpi hir.1.le hir.2.le).1,hir.1.le,hir.2.le,?_⟩
  rw [sub_sub_sub_cancel_left,one_div]
  rw [Real.dist_eq,inv_div] at hi
  exact hi.le

end ShellAnalysis.Paper2
