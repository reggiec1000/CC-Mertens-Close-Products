import ShellAnalysis.Paper2Rows
import ShellAnalysis.Paper2Projection
import ShellAnalysis.Paper2RowBounds

/-! # Paper 2 §3.2. Small common gcd and many neighbours

We first find the good row and its partners in a single gcd class.
The bound on that class's gcd then follows just from the partners,
so it is not necessary to estimate the size of the whole class twice.
-/
noncomputable section
namespace ShellAnalysis.Paper2
open Finset Real

def bothRows (B : Finset ℕ) (D : ℕ → Finset ℕ) (c₀ c : ℕ) :=
  B.filter fun b => c₀ ∈ D b ∧ c ∈ D b

theorem good_rows {B C : Finset ℕ} (D : ℕ → Finset ℕ)
    {N H R X l : ℝ} {q₀ : ℕ} (hn : 0 < N) (hh : 0 < H)
    (hb : (B.card:ℝ) = N) (hc : (C.card:ℝ) = H) (hr : 2 ≤ R) (hx : R ≤ X)
    (hl : 0 < l) (hw : R^11 ≤ X^l) (hq : 0 < q₀)
    (ht : (q₀.divisors.card:ℝ) ≤ R) (hD : ∀ b ∈ B, D b ⊆ C)
    (he : N*H ≤ (∑ b ∈ B, ((D b).card:ℝ))*R) (hC : gcdSum C l q₀ ≤ R*H^2) :
    ∃ g : ℕ, g ∣ q₀ ∧ (g:ℝ) ≤ X ∧ ∃ c₀ ∈ C, Nat.gcd c₀ q₀ = g ∧
      ∃ J ⊆ C, J.Nonempty ∧ H ≤ (2*(R^2)^2)*J.card ∧
        ∀ c ∈ J, Nat.gcd c q₀ = g ∧ N ≤ (2*(R^2)^2)*(bothRows B D c₀ c).card := by
  obtain ⟨g,hg,hg'⟩ := heavy_class D hq ht hD
  let T := C.filter fun c => Nat.gcd c q₀ = g
  have hTC : T ⊆ C := filter_subset _ _
  have htr : (T.card:ℝ) ≤ H := (Nat.cast_le.mpr (card_le_card hTC)).trans hc.le
  have hr1 : 1 ≤ R := by linarith
  have htr' : N*H ≤ R^2 * ∑ b ∈ B, ((D b ∩ T).card:ℝ) := by
    refine he.trans ((mul_le_mul_of_nonneg_right hg' (zero_le_one.trans hr1)).trans_eq ?_)
    change (R * ∑ b ∈ B, ((D b ∩ T).card:ℝ))*R = _
    ring
  obtain ⟨c₀,hc₀,J,hjt,hj,hrow⟩ :=
    dense_rows D hb hn hh (one_le_pow₀ hr1) htr htr'
  have hne : J.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h] at hj
    simp at hj
    exact hh.not_ge hj
  have hjc := hjt.trans hTC
  have hgc (c : ℕ) (h : c ∈ J) : Nat.gcd c q₀ = g := (mem_filter.mp (hjt h)).2
  have hgq := Nat.dvd_of_mem_divisors hg
  have hdiv (c : ℕ) (h : c ∈ J) : g ∣ c := hgc c h ▸ Nat.gcd_dvd_left _ _
  have hgX := divisor_scale hh (Nat.cast_nonneg _) (Nat.cast_nonneg _) hr hx hl hw hj
    ((class_cost hjc hdiv hgq hq hl).trans hC)
  exact ⟨g,hgq,hgX,c₀,hTC hc₀,(mem_filter.mp hc₀).2,J,hjc,hne,hj,
    fun c h => ⟨hgc c h,hrow c h⟩⟩

end ShellAnalysis.Paper2
