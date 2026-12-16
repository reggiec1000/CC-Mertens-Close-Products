import ShellAnalysis.SplitProduct08
import ShellAnalysis.CoprimePairs08
import ShellAnalysis.Total08

/-! # Paper 1, §4.1. The admissible cancellation counts

Remove the entire gcd. Its size and the reduced gap are each at most
the original gap. Both reduced products have the same number of factors.
-/
noncomputable section
namespace ShellAnalysis.V08
open Finset Real ShellAnalysis.V07

def cancelLengths (r : ℕ) (L E : ℝ) : Finset ℕ :=
  (range (r+1)).filter fun c => (c:ℝ)*L ≤ E

theorem band_pos {ps : Finset ℕ} {r n : ℕ}
    (hp : ∀ p ∈ ps, Nat.Prime p) (hn : n ∈ bandProducts ps r) : 0 < n := by
  obtain ⟨p,h,rfl⟩ := mem_image.mp hn
  exact prod_pos fun i _ => (hp _ (Fintype.mem_piFinset.mp h i)).pos

private theorem split_gap {g b y : ℕ} {D : ℝ} (hg : 0 < g) (hne : y ≠ b)
    (hgap : |((g*b:ℕ):ℝ) - ((g*y:ℕ):ℝ)| ≤ D) :
    (g:ℝ) ≤ D ∧ |(b:ℝ)-y| ≤ D := by
  have h₁ : (1:ℝ) ≤ g := by exact_mod_cast hg
  have h₂ : 1 ≤ |(b:ℝ)-y| := by
    rcases lt_or_gt_of_ne hne with h|h
    · have h' : (y:ℝ) + 1 ≤ b := by exact_mod_cast Nat.succ_le_of_lt h
      exact (show 1 ≤ (b:ℝ)-y by linarith only [h']).trans (le_abs_self _)
    · have h' : (b:ℝ) + 1 ≤ y := by exact_mod_cast Nat.succ_le_of_lt h
      rw [abs_sub_comm]
      exact (show 1 ≤ (y:ℝ)-b by linarith only [h']).trans (le_abs_self _)
  rw [Nat.cast_mul, Nat.cast_mul, ← mul_sub, abs_mul, Nat.abs_cast] at hgap
  exact ⟨(le_mul_of_one_le_right (Nat.cast_nonneg _) h₂).trans hgap,
    (le_mul_of_one_le_left (abs_nonneg _) h₁).trans hgap⟩

theorem cancel_pair {ps : Finset ℕ} {r n m : ℕ} {a J E : ℝ}
    (hp : ∀ p ∈ ps, Nat.Prime p ∧ exp (a*(1-4/J)) ≤ (p:ℝ) ∧ (p:ℝ) ≤ exp a)
    (hn : n ∈ bandProducts ps r) (hm : m ∈ neighbours (bandProducts ps r) (exp E) n) :
    ∃ c ∈ cancelLengths r (a*(1-4/J)) E, ∃ g ∈ bandProducts ps c,
      ∃ b ∈ bandProducts ps (r-c), ∃ y ∈ coprimeNeighbours ps (r-c) (exp E) b,
        g*b = n ∧ g*y = m := by
  obtain ⟨hm,hne,hgap⟩ := mem_filter.mp hm
  let g := Nat.gcd n m
  let b := n/g
  let y := m/g
  have hpr (p) (h : p ∈ ps) := (hp p h).1
  have hg : 0 < g := Nat.gcd_pos_of_pos_left m (band_pos hpr hn)
  have hn' : g*b = n := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hm' : g*y = m := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hby : y ≠ b := fun h => hne (hm'.symm.trans ((congrArg (g*·) h).trans hn'))
  obtain ⟨hgD,hbyD⟩ := split_gap hg hby (D := exp E) (by rw [hn',hm']; exact hgap)
  obtain ⟨c,hc,hgc,hb⟩ := band_divisor hpr hn (Nat.gcd_dvd_left n m)
  obtain ⟨c',_,hgc',hy⟩ := band_divisor hpr hm (Nat.gcd_dvd_right n m)
  have he : c' = c := (band_length hpr hgc').symm.trans (band_length hpr hgc)
  subst c'
  have hlow := (bandProduct_size (fun p h => (hp p h).2) hgc).1.trans hgD
  rw [← exp_natCast_mul, exp_le_exp] at hlow
  refine ⟨c,mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hc),hlow⟩,g,hgc,b,hb,y,
    mem_filter.mpr ⟨mem_filter.mpr ⟨hy,hby,hbyD⟩,?_⟩,hn',hm'⟩
  exact Nat.coprime_div_gcd_div_gcd hg

end ShellAnalysis.V08
