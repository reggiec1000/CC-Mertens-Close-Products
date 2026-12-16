import ShellAnalysis.Pieces
import ShellAnalysis.MajorantData
import ShellAnalysis.PrimeBounds

/-! Finite covers of large-value events. Each member carries its actual
moment cost. Joining covers adds costs, with no independence assumption. -/

noncomputable section
open Real
namespace ShellAnalysis

def strip (a b c : ℝ) (β : ℕ → ℂ) (t : ℝ) :=
  ∑ p ∈ (primeCutoff a).filter (fun p : ℕ => b < log (p:ℝ) ∧ log (p:ℝ) ≤ c),
    scaled β p * wave p t

def Hit (A T B : ℝ) (E : ℝ → Prop) : Prop :=
  ∃ (ι : Type) (s : Finset ι) (f : ι → ℝ → ℂ) (u cost : ι → ℝ) (r : ι → ℕ),
    (∀ i ∈ s, 0 < u i) ∧ (∀ i ∈ s, Piece A T (f i) (r i) (cost i)) ∧
    (∀ t, E t → ∃ i ∈ s, u i < ‖f i t‖) ∧
    (∑ i ∈ s, cost i / (u i)^(2*r i)) ≤ B

namespace Hit
variable {A T B B' : ℝ} {E E' : ℝ → Prop}

theorem single {u cost : ℝ} {f : ℝ → ℂ} {r : ℕ}
    (p : Piece A T f r cost) (hu : 0 < u) (hc : ∀ t, E t → u < ‖f t‖)
    (hb : cost / u^(2*r) ≤ B) : Hit A T B E := by
  refine ⟨Unit, {()}, fun _ => f, fun _ => u, fun _ => cost, fun _ => r, fun _ _ => hu,
    fun _ _ => p, fun t ht => ⟨(), by simp, hc t ht⟩, ?_⟩
  simpa using hb

theorem impossible (hb : 0 ≤ B) (he : ∀ t, ¬ E t) : Hit A T B E := by
  refine ⟨Unit, ∅, 0, 0, 0, 0, by simp, by simp, fun t h => (he t h).elim, ?_⟩
  simpa using hb

theorem weaken (h : Hit A T B E) (hc : ∀ t, E' t → E t) (hb : B ≤ B') :
    Hit A T B' E' := by
  obtain ⟨ι, s, f, u, w, r, hp, hm, he, hw⟩ := h
  exact ⟨ι, s, f, u, w, r, hp, hm, fun t ht => he t (hc t ht), hw.trans hb⟩

theorem join (h : Hit A T B E) (h' : Hit A T B' E') :
    Hit A T (B+B') (fun t => E t ∨ E' t) := by
  obtain ⟨ι, s, f, u, c, r, hp, hm, he, hw⟩ := h
  obtain ⟨κ, s', f', u', c', r', hp', hm', he', hw'⟩ := h'
  refine ⟨ι ⊕ κ, s.disjSum s', Sum.elim f f', Sum.elim u u', Sum.elim c c', Sum.elim r r',
    ?_, ?_, ?_, ?_⟩
  · rintro (i | i) hi
    · exact hp i (Finset.inl_mem_disjSum.mp hi)
    · exact hp' i (Finset.inr_mem_disjSum.mp hi)
  · rintro (i | i) hi
    · exact hm i (Finset.inl_mem_disjSum.mp hi)
    · exact hm' i (Finset.inr_mem_disjSum.mp hi)
  · rintro t (ht | ht)
    · obtain ⟨i, hi, hh⟩ := he t ht
      exact ⟨Sum.inl i, Finset.inl_mem_disjSum.mpr hi, hh⟩
    · obtain ⟨i, hi, hh⟩ := he' t ht
      exact ⟨Sum.inr i, Finset.inr_mem_disjSum.mpr hi, hh⟩
  · rw [Finset.sum_disjSum]
    exact add_le_add hw hw'

theorem family (n : ℕ) (event : ℕ → ℝ → Prop) (w : ℕ → ℝ)
    (hi : ∀ i < n, Hit A T (w i) (event i))
    (hc : ∀ t, E t → ∃ i < n, event i t)
    (hb : (∑ i ∈ Finset.range n, w i) ≤ B) : Hit A T B E := by
  suffices h : Hit A T (∑ i ∈ Finset.range n, w i) (fun t => ∃ i < n, event i t) from
    h.weaken hc hb
  clear hc hb
  induction n with
  | zero => exact impossible (by simp) (by simp)
  | succ n ih =>
    rw [Finset.sum_range_succ]
    apply ((ih (fun i h => hi i (by omega))).join (hi n (by omega))).weaken _ le_rfl
    rintro t ⟨i, h, he⟩
    by_cases hi' : i = n
    · exact Or.inr (hi' ▸ he)
    · exact Or.inl ⟨i, by omega, he⟩

end Hit

theorem strip_add (a b c d : ℝ) (β : ℕ → ℂ) (t : ℝ) (h : b ≤ c) (h' : c ≤ d) :
    strip a b d β t = strip a c d β t + strip a b c β t := by
  simp only [strip, Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hc : c < log (p:ℝ)
  · simp [hc, h.trans_lt hc, not_le.mpr hc]
  · have hu := le_of_not_gt hc
    simp [hc, hu, hu.trans h']

theorem strip_split (a : ℝ) (β : ℕ → ℂ) (t : ℝ) (b : ℕ → ℝ) (n : ℕ) (hb : Antitone b) :
    strip a (b n) (b 0) β t = ∑ i ∈ Finset.range n, strip a (b (i+1)) (b i) β t := by
  induction n with
  | zero =>
    rw [Finset.sum_range_zero, strip]
    exact Finset.sum_eq_zero (fun p h => ((Finset.mem_filter.mp h).2.1.not_ge
      (Finset.mem_filter.mp h).2.2).elim)
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    exact strip_add _ _ _ _ _ _ (hb (Nat.le_succ n)) (hb (Nat.zero_le n))

end ShellAnalysis
