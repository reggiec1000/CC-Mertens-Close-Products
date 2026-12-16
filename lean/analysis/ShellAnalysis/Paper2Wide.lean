import ShellAnalysis.Paper2WideCount
import ShellAnalysis.Paper2WideLimit
import ShellAnalysis.Paper2WideCorollary
import Mathlib.Topology.Order.Compact

/-! # Paper 2, Lemma 2.4 and Corollary 3 in the full range

The limit statement in the lemma uses arbitrary positive cutoffs
with log P / log log X tending to a fixed k > 1. The energy statement
needs only membership of that ratio in a fixed compact set above one. -/
noncomputable section
namespace ShellAnalysis.Paper2
open Real Filter Topology V08

/-- The three conclusions of Lemma 2.4 in epsilon form. -/
theorem smooth_count_full {ι : Type} {L : Filter ι} {X P : ι → ℝ} {k C : ℝ}
    (hk : 1 < k) (hc : 1 ≤ C) (hx : Tendsto X L atTop) (hp : ∀ᶠ i in L, 0 < P i)
    (h : Tendsto (fun i => log (P i)/log (log (X i))) L (𝓝 k)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in L,
      let α := 1-1/k
      X i^(α-ε) ≤ (psi (X i) (P i):ℝ) ∧ (psi (X i) (P i):ℝ) ≤ X i^(α+ε) ∧
      (∀ U : ℝ, 1 ≤ U → U ≤ X i^C → (psi U (P i):ℝ) ≤ U^α*X i^ε) ∧
      (∑ n ∈ smoothNumbers (X i^C) (P i), (n:ℝ)^(-α)) ≤ X i^ε := by
  intro ε he
  obtain ⟨l,u,hl,hlu,hmargin⟩ := smooth_limit_range hk hx hp h
  obtain ⟨b,hb,hcount⟩ := smooth_count_near hl hlu hc he
  filter_upwards [hmargin b hb,hx.eventually hcount] with i hr hi
  exact hi (P i) hr.1 hr.2.1 hr.2.2.1 _ hr.2.2.2

/-- Corollary 3. A single saving works even for a compact set of
exponents that is not an interval. -/
theorem corollary3_compact (hb : Bourgain) {I : Set ℝ}
    (hI : IsCompact I) (hi : I ⊆ Set.Ioi (1:ℝ)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ X : ℝ in atTop, ∀ P : ℝ, 0 < P →
      log P / log (log X) ∈ I →
      ∀ A : Finset ℕ, (∀ n ∈ A, SmoothTo X P n) →
        V07.energy A ≤ (psi X P:ℝ)^3 * X^(-ρ) := by
  by_cases hn : I.Nonempty
  · obtain ⟨l,hl⟩ := hI.exists_isLeast hn
    obtain ⟨u,hu⟩ := hI.exists_isGreatest hn
    obtain ⟨ρ,hρ,h⟩ := corollary3_full hb (show 1 < l from hi hl.1) (show l ≤ u from hl.2 hu.1)
    refine ⟨ρ,hρ,?_⟩
    filter_upwards [h] with X hX
    exact fun P hp hr => hX P hp (hl.2 hr) (hu.2 hr)
  · exact ⟨1,zero_lt_one,Eventually.of_forall fun _ _ _ hr => (hn ⟨_,hr⟩).elim⟩

end ShellAnalysis.Paper2
