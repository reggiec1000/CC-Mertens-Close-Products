import ShellAnalysis.BandPairs08
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.EquivFin

/-! # Splitting ordered prime products

Match the primes of a factor g to distinct positions of a tuple with
product g*b. For a fixed set of positions, reindexing the two parts
gives an injection into the pairs of orderings of g and b. Repeated
primes may give more than one possible split, so we use a union bound.
-/
namespace ShellAnalysis.V08
open Finset ShellAnalysis.V07

private theorem select_positions {r c b : ℕ} (p : Fin r → ℕ) (u : Fin c → ℕ)
    (hp : ∀ i, Nat.Prime (p i)) (hu : ∀ i, Nat.Prime (u i))
    (I : Finset (Fin c)) (A : Finset (Fin r))
    (he : (∏ j ∈ A, p j) = (∏ i ∈ I, u i)*b) :
    ∃ s ⊆ A, s.card = I.card ∧ (∏ j ∈ s, p j) = ∏ i ∈ I, u i := by
  induction I using Finset.induction_on generalizing A with
  | empty => exact ⟨∅, empty_subset _, rfl, by simp⟩
  | @insert i I hi ih =>
    rw [prod_insert hi, mul_assoc] at he
    have hd : u i ∣ ∏ j ∈ A, p j := he.symm ▸ dvd_mul_right _ _
    obtain ⟨j,hj,hij⟩ := ((hu i).prime.dvd_finsetProd_iff p).mp hd
    have hji := (Nat.dvd_prime_two_le (hp j) (hu i).two_le).mp hij
    rw [← mul_prod_erase A p hj, ← hji] at he
    obtain ⟨s,hs,hcard,hprod⟩ := ih (A.erase j) (Nat.eq_of_mul_eq_mul_left (hu i).pos he)
    have hj' : j ∉ s := fun h => (mem_erase.mp (hs h)).1 rfl
    refine ⟨insert j s,insert_subset hj (hs.trans (erase_subset _ _)),?_,?_⟩
    · rw [card_insert_of_notMem hj',card_insert_of_notMem hi,hcard]
    · rw [prod_insert hj',prod_insert hi,hprod,hji]

private def orders (ps : Finset ℕ) (r n : ℕ) :=
  (bandTuples ps r).filter fun p => (∏ i, p i) = n

private theorem part_mem {ps : Finset ℕ} {r c n : ℕ} {s : Finset (Fin r)}
    (e : Fin c ≃ s) {p : Fin r → ℕ} (hp : p ∈ bandTuples ps r)
    (he : (∏ j ∈ s, p j) = n) :
    (fun i => p (e i)) ∈ orders ps c n := by
  refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun i => Fintype.mem_piFinset.mp hp _),?_⟩
  exact (e.prod_comp fun j => p j).trans ((prod_coe_sort s p).trans he)

private theorem orders_at_positions (ps : Finset ℕ) {r c g b : ℕ} (s : Finset (Fin r))
    (hs : s.card = c) :
    ((bandTuples ps r).filter fun p =>
      (∏ j ∈ s, p j) = g ∧ (∏ j ∈ sᶜ, p j) = b).card ≤
        bandOrders ps c g * bandOrders ps (r-c) b := by
  have ht : sᶜ.card = r-c := by rw [card_compl,Fintype.card_fin,hs]
  let e := (Finset.equivFinOfCardEq hs).symm
  let f := (Finset.equivFinOfCardEq ht).symm
  let split (p : Fin r → ℕ) := ((fun i => p (e i)), (fun j => p (f j)))
  change _ ≤ (orders ps c g).card * (orders ps (r-c) b).card
  rw [← card_product]
  apply card_le_card_of_injOn split
  · intro p h
    obtain ⟨hp,hg,hb⟩ := mem_filter.mp h
    exact mem_product.mpr ⟨part_mem e hp hg, part_mem f hp hb⟩
  · intro p _ p' _ heq
    funext j
    by_cases hj : j ∈ s
    · obtain ⟨i,hi⟩ := e.surjective ⟨j,hj⟩
      have h : p (e i) = p' (e i) := congrFun (congrArg Prod.fst heq) i
      rw [hi] at h
      exact h
    · obtain ⟨i,hi⟩ := f.surjective ⟨j,mem_compl.mpr hj⟩
      have h : p (f i) = p' (f i) := congrFun (congrArg Prod.snd heq) i
      rw [hi] at h
      exact h

theorem split_orders {ps : Finset ℕ} {r c g b : ℕ} (hp : ∀ p ∈ ps, Nat.Prime p)
    (_hc : c ≤ r) (hg : g ∈ bandProducts ps c) (_hb : b ∈ bandProducts ps (r-c)) :
    bandOrders ps r (g*b) ≤ r.choose c * (bandOrders ps c g * bandOrders ps (r-c) b) := by
  classical
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hg
  have hu' (i : Fin c) := hp _ (Fintype.mem_piFinset.mp hu i)
  let X := (univ : Finset (Fin r)).powersetCard c
  let T (s : Finset (Fin r)) := (bandTuples ps r).filter fun p =>
    (∏ j ∈ s, p j) = (∏ i, u i) ∧ (∏ j ∈ sᶜ, p j) = b
  have hsub : orders ps r ((∏ i, u i)*b) ⊆ X.biUnion T := by
    intro p h
    obtain ⟨hp',he⟩ := mem_filter.mp h
    have hp'' (i : Fin r) := hp _ (Fintype.mem_piFinset.mp hp' i)
    obtain ⟨s,hs,hcard,hprod⟩ := select_positions p u hp'' hu' univ univ he
    rw [card_univ, Fintype.card_fin] at hcard
    refine mem_biUnion.mpr ⟨s,mem_powersetCard.mpr ⟨hs,hcard⟩,
      mem_filter.mpr ⟨hp',hprod,?_⟩⟩
    rw [← prod_mul_prod_compl s p, hprod] at he
    exact Nat.eq_of_mul_eq_mul_left (prod_pos fun i _ => (hu' i).pos) he
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  calc
    _ ≤ ∑ _s ∈ X, bandOrders ps c (∏ i, u i) * bandOrders ps (r-c) b :=
      sum_le_sum fun s hs => orders_at_positions ps s (mem_powersetCard.mp hs).2
    _ = _ := by rw [sum_const, smul_eq_mul, show X.card = r.choose c by
                  simp only [X, card_powersetCard, card_univ, Fintype.card_fin]]

end ShellAnalysis.V08
