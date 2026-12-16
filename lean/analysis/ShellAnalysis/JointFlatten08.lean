import ShellAnalysis.JointData08

/-! # Paper 1, §6.2. Removing the band restrictions on an ordered tuple

Number the slots (i,j) once, independently of the primes that occupy them.
This preserves the product and is injective even for intersecting bands,
repeated primes, and zero orders. Hence the reduction costs no multiplicity.
-/
namespace ShellAnalysis.V08
open Finset V07

private theorem joint_flatten {n : ℕ} {ps : Fin n → Finset ℕ} {S : Finset ℕ}
    (r : Fin n → ℕ) (hs : ∀ i, ps i ⊆ S) :
    ∃ F : (∀ i, Fin (r i) → ℕ) → (Fin (∑ i, r i) → ℕ),
      Function.Injective F ∧
      (∀ p ∈ jointTuples ps r, F p ∈ bandTuples S (∑ i, r i)) ∧
      ∀ p, (∏ j, F p j) = jointProd p := by
  let e : (Σ i, Fin (r i)) ≃ Fin (∑ i, r i) :=
    Fintype.equivFinOfCardEq (by simp only [Fintype.card_sigma, Fintype.card_fin])
  let F (p : ∀ i, Fin (r i) → ℕ) (j : Fin (∑ i, r i)) :=
    p (e.symm j).1 (e.symm j).2
  refine ⟨F,?_,?_,?_⟩
  · intro p q h
    funext i j
    let g (z : Σ i, Fin (r i)) := p z.1 z.2
    let k (z : Σ i, Fin (r i)) := q z.1 z.2
    have he : g (e.symm (e ⟨i,j⟩)) = k (e.symm (e ⟨i,j⟩)) :=
      congrFun h (e ⟨i,j⟩)
    rw [e.symm_apply_apply] at he
    exact he
  · intro p hp
    apply Fintype.mem_piFinset.mpr
    intro j
    have h := Fintype.mem_piFinset.mp hp (e.symm j).1
    exact hs _ (Fintype.mem_piFinset.mp h (e.symm j).2)
  · intro p
    exact (e.symm.prod_comp (fun x => p x.1 x.2)).trans (Fintype.prod_sigma' p)

theorem joint_subset {n : ℕ} {ps : Fin n → Finset ℕ} {S : Finset ℕ}
    (r : Fin n → ℕ) (hs : ∀ i, ps i ⊆ S) :
    jointSupport ps r ⊆ bandProducts S (∑ i, r i) := by
  obtain ⟨F,_,hmem,hprod⟩ := joint_flatten r hs
  intro N hN
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hN
  exact mem_image.mpr ⟨F p,hmem p hp,hprod p⟩

theorem joint_flat_sum {n : ℕ} {ps : Fin n → Finset ℕ} {S : Finset ℕ}
    (r : Fin n → ℕ) (hs : ∀ i, ps i ⊆ S) (f : ℕ → ℝ) (hf : ∀ N, 0 ≤ f N) :
    (∑ p ∈ jointTuples ps r, f (jointProd p)) ≤
      ∑ p ∈ bandTuples S (∑ i, r i), f (∏ j, p j) := by
  obtain ⟨F,hinj,hmem,hprod⟩ := joint_flatten r hs
  have hsub : (jointTuples ps r).image F ⊆ bandTuples S (∑ i, r i) := by
    intro q hq
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
    exact hmem p hp
  calc
    _ = ∑ q ∈ (jointTuples ps r).image F, f (∏ j, q j) := by
      rw [sum_image hinj.injOn]
      exact sum_congr rfl fun p _ => congrArg f (hprod p).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hf _

end ShellAnalysis.V08
