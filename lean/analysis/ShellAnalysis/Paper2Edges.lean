import ShellAnalysis.Paper2Data

/-!
# Paper 2, §3.1. A graph with one edge per product

Choose a single factorization of each member of A. The degree sum counts
products even if many pairs in B × C have the same product.
-/
namespace ShellAnalysis.Paper2
open Finset

theorem edge_selection {A B C : Finset ℕ} (hA : A ⊆ products B C) :
    ∃ D : ℕ → Finset ℕ, (∀ q ∈ B, D q ⊆ C) ∧ (∀ q ∈ B, ∀ c ∈ D q, q*c ∈ A) ∧
      (∑ q ∈ B, ((D q).card:ℝ)) = A.card ∧
      (∀ q ∈ B, ∀ c ∈ D q, ∀ r ∈ B, ∀ d ∈ D r, q*c = r*d → q = r ∧ c = d) := by
  classical
  have hex (n : ℕ) (hn : n ∈ A) : ∃ p ∈ B ×ˢ C, p.1 * p.2 = n :=
    mem_image.mp (hA hn)
  let f (n : ℕ) := if hn : n ∈ A then (hex n hn).choose else (0, 0)
  have hf (n : ℕ) (hn : n ∈ A) : f n ∈ B ×ˢ C ∧ (f n).1 * (f n).2 = n := by
    simp only [f, dite_eq_left hn]
    exact (hex n hn).choose_spec
  let E := A.image f
  have he : E ⊆ B ×ˢ C := by
    intro p hp
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hp
    exact (hf n hn).1
  have hec : E.card = A.card := by
    apply card_image_of_injOn
    intro n hn m hm h
    exact (hf n hn).2.symm.trans
      ((congrArg (fun p : ℕ × ℕ => p.1 * p.2) h).trans (hf m hm).2)
  let D (q : ℕ) := C.filter fun c => (q,c) ∈ E
  have hd (q c : ℕ) (hc : c ∈ D q) : q*c ∈ A ∧ f (q*c) = (q,c) := by
    obtain ⟨n, hn, heq⟩ := mem_image.mp (mem_filter.mp hc).2
    have heqn := (hf n hn).2
    rw [heq] at heqn
    change q*c = n at heqn
    rw [heqn]
    exact ⟨hn,heq⟩
  refine ⟨D, fun q _ => filter_subset _ _, fun q _ c hc => (hd q c hc).1, ?_, ?_⟩
  · have hs : ((B ×ˢ C).filter fun p => p ∈ E) = E := by
      ext p
      rw [mem_filter]
      exact ⟨And.right, fun h => ⟨he h, h⟩⟩
    calc
      _ = ∑ q ∈ B, ∑ c ∈ C, if (q,c) ∈ E then (1:ℝ) else 0 := by
        simp only [D, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      _ = ∑ p ∈ B ×ˢ C, if p ∈ E then (1:ℝ) else 0 := by rw [sum_product]
      _ = _ := by rw [← sum_filter, hs, sum_const, hec, nsmul_eq_mul, mul_one]
  · intro q _ c hc r _ d hd' h
    have hpair := (hd q c hc).2.symm.trans ((congrArg f h).trans (hd r d hd').2)
    exact Prod.mk.inj hpair

end ShellAnalysis.Paper2
