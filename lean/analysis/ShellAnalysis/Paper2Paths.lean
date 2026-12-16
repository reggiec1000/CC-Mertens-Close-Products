import ShellAnalysis.Paper2Data
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Paper 2, §3.1. Counting paths of length four

Fixing endpoints x and y, each path (x,a,z,b,y) yields four sums in P.
These sums determine the path when the endpoints are fixed. Their
alternating sum determines x − y, so different differences use disjoint
subsets of the same fourfold product.
-/
noncomputable section
namespace ShellAnalysis.Paper2
open Finset

def diffSet (A : Finset ℕ) : Finset ℤ :=
  (A ×ˢ A).image fun p => (p.1:ℤ) - p.2

private def pathGap (q : (ℕ × ℕ) × (ℕ × ℕ)) : ℤ :=
  (q.1.1:ℤ) - q.1.2 + q.2.1 - q.2.2

private def neighbors (S P : Finset ℕ) (x z : ℕ) : Finset ℕ :=
  S.filter fun a => x+a ∈ P ∧ z+a ∈ P

private theorem path_fiber {S P : Finset ℕ} (x y : ℕ) {U V : ℝ} (hv : 0 ≤ V)
    (h : U ≤ ((S.filter fun z => V ≤ ((neighbors S P x z).card:ℝ) ∧
      V ≤ ((neighbors S P y z).card:ℝ)).card:ℝ)) :
    U * V^2 ≤ ((((P ×ˢ P) ×ˢ (P ×ˢ P)).filter fun q =>
      pathGap q = (x:ℤ) - y).card:ℝ) := by
  let Z := S.filter fun z => V ≤ ((neighbors S P x z).card:ℝ) ∧
    V ≤ ((neighbors S P y z).card:ℝ)
  let W : Finset (Σ _z : ℕ, ℕ × ℕ) :=
    Z.sigma fun z => neighbors S P x z ×ˢ neighbors S P y z
  calc
    U * V^2 ≤ (Z.card:ℝ) * V^2 := mul_le_mul_of_nonneg_right h (sq_nonneg _)
    _ = ∑ _z ∈ Z, V^2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (W.card:ℝ) := by
      rw [show W = _ from rfl, card_sigma, Nat.cast_sum]
      refine sum_le_sum fun z hz => ?_
      rw [card_product, Nat.cast_mul, sq]
      obtain ⟨hx,hy⟩ := (mem_filter.mp hz).2
      exact mul_le_mul hx hy hv (Nat.cast_nonneg _)
    _ ≤ _ := by
      apply Nat.cast_le.mpr
      apply card_le_card_of_injOn (fun p => ((x+p.2.1,p.1+p.2.1),(p.1+p.2.2,y+p.2.2)))
      · rintro ⟨z,a,b⟩ hp
        obtain ⟨ha,hb⟩ := mem_product.mp (mem_sigma.mp hp).2
        obtain ⟨hxa,hza⟩ := (mem_filter.mp ha).2
        obtain ⟨hyb,hzb⟩ := (mem_filter.mp hb).2
        exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨hxa,hza⟩,
          mem_product.mpr ⟨hzb,hyb⟩⟩, by simp only [pathGap]; omega⟩
      · rintro ⟨z,a,b⟩ _ ⟨w,c,d⟩ _ he
        simp only [Prod.mk.injEq] at he
        have : a = c := by omega
        have : b = d := by omega
        have : z = w := by omega
        subst c d w
        rfl

theorem path_count {S P A : Finset ℕ} {U V : ℝ} (_hu : 0 ≤ U) (hv : 0 ≤ V)
    (h : ∀ x ∈ A, ∀ y ∈ A, U ≤ ((S.filter fun z =>
      V ≤ ((S.filter fun a => x+a ∈ P ∧ z+a ∈ P).card:ℝ) ∧
      V ≤ ((S.filter fun b => y+b ∈ P ∧ z+b ∈ P).card:ℝ)).card:ℝ)) :
    ((diffSet A).card:ℝ) * (U * V^2) ≤ (P.card:ℝ)^4 := by
  let Q := (P ×ˢ P) ×ˢ (P ×ˢ P)
  calc
    _ = ∑ _t ∈ diffSet A, U * V^2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ t ∈ diffSet A, ((Q.filter fun q => pathGap q = t).card:ℝ) := by
      refine sum_le_sum fun t ht => ?_
      obtain ⟨⟨x,y⟩,hp,rfl⟩ := mem_image.mp ht
      obtain ⟨hx,hy⟩ := mem_product.mp hp
      exact path_fiber (S := S) (P := P) x y hv (h x hx y hy)
    _ = ((Q.filter fun q => pathGap q ∈ diffSet A).card:ℝ) := by
      simpa only [sum_const, nsmul_eq_mul, mul_one] using
        sum_fiberwise_eq_sum_filter' Q (diffSet A) pathGap (fun _ => (1:ℝ))
    _ ≤ (Q.card:ℝ) := Nat.cast_le.mpr (card_filter_le _ _)
    _ = (P.card:ℝ)^4 := by simp only [Q, card_product, Nat.cast_mul]; ring

end ShellAnalysis.Paper2
