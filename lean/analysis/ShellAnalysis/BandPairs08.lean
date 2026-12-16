import ShellAnalysis.EnergyBands07
import ShellAnalysis.Localization

/-! # Paper 1, §4.1. Symmetric weights on nearby products

Group the first tuple by its product and keep all its orderings via
bandCoefficient at J = 1. Count a different second product only once.
The symmetry of the frequency test allows the arithmetic mean bound
on the two reciprocal weights, with no loss of a factor two.
-/
noncomputable section
namespace ShellAnalysis.V08
open Finset Real ShellAnalysis.V07

def bandOrders (ps : Finset ℕ) (r n : ℕ) : ℕ :=
  ((bandTuples ps r).filter (fun p => (∏ i, p i) = n)).card

theorem reciprocal_coefficient (ps : Finset ℕ) (r n : ℕ) :
    bandCoefficient ps 1 r n = (bandOrders ps r n : ℝ) * (1 / (n:ℝ)) := by
  unfold bandCoefficient bandOrders
  rw [← nsmul_eq_mul, ← sum_const]
  apply sum_congr rfl
  intro p hp
  have h : ∏ i, p i = n := (mem_filter.mp hp).2
  rw [prod_div_distrib, prod_const_one, ← Nat.cast_prod, h]

/-- The second factor is a count of distinct integers. -/
def neighbours (S : Finset ℕ) (D : ℝ) (n : ℕ) : Finset ℕ :=
  S.filter (fun m => m ≠ n ∧ |(n:ℝ) - m| ≤ D)

/-- Ordered first tuples weighted by 1/n, distinct second products,
and no diagonal. Both signs of n - m occur. -/
def nearbyWeight (ps : Finset ℕ) (r : ℕ) (D : ℝ) : ℝ :=
  ∑ n ∈ bandProducts ps r, bandCoefficient ps 1 r n *
    ((neighbours (bandProducts ps r) D n).card : ℝ)

theorem nearbyWeight_tuples (ps : Finset ℕ) (r : ℕ) (D : ℝ) :
    nearbyWeight ps r D = ∑ p ∈ bandTuples ps r,
      (∏ i, 1 / (p i : ℝ)) *
        ((neighbours (bandProducts ps r) D (∏ i, p i)).card:ℝ) := by
  let f (p : Fin r → ℕ) := ∏ i, p i
  have hmem : ∀ p ∈ bandTuples ps r, f p ∈ bandProducts ps r :=
    fun _ hp => mem_image_of_mem f hp
  rw [← sum_fiberwise_of_maps_to hmem]
  apply sum_congr rfl
  intro n _
  rw [bandCoefficient, sum_mul]
  apply sum_congr rfl
  intro p hp
  have h : ∏ i, p i = n := (mem_filter.mp hp).2
  rw [h]

theorem near_card (S : Finset ℕ) {D : ℝ} (hD : 0 ≤ D) (n : ℕ) :
    ((neighbours S D n).card:ℝ) ≤ 2 * D := by
  let s := Icc (n - ⌊D⌋₊) (n + ⌊D⌋₊)
  have hsub : neighbours S D n ⊆ s.erase n := by
    intro m hm
    obtain ⟨_,hne,hclose⟩ := mem_filter.mp hm
    obtain ⟨h₁,h₂⟩ := abs_le.mp hclose
    refine mem_erase.mpr ⟨hne,mem_Icc.mpr ⟨?_,?_⟩⟩
    · apply Nat.sub_le_iff_le_add.mpr
      rw [add_comm, ← Nat.sub_le_iff_le_add]
      rcases le_total m n with h|h
      · apply Nat.le_floor
        rwa [Nat.cast_sub h]
      · omega
    · rw [add_comm, ← Nat.sub_le_iff_le_add]
      rcases le_total n m with h|h
      · apply Nat.le_floor
        rw [Nat.cast_sub h]
        linarith only [h₁]
      · omega
  have hn : n ∈ s := mem_Icc.mpr ⟨Nat.sub_le _ _, Nat.le_add_right _ _⟩
  have hc : (neighbours S D n).card ≤ 2 * ⌊D⌋₊ := by
    refine (card_le_card hsub).trans ?_
    rw [card_erase_of_mem hn, Nat.card_Icc]
    omega
  refine (Nat.cast_le.mpr hc).trans ?_
  push_cast
  exact mul_le_mul_of_nonneg_left (Nat.floor_le hD) (by norm_num)

theorem nearbyWeight_trivial (ps : Finset ℕ) (r : ℕ) {D : ℝ} (hD : 0 ≤ D) :
    nearbyWeight ps r D ≤ (∑ p ∈ ps, 1 / (p:ℝ))^r * (2*D) := by
  rw [← bandCoefficient_mass, sum_mul]
  exact sum_le_sum fun n _ => mul_le_mul_of_nonneg_left (near_card _ hD n)
    (bandCoefficient_nonneg _ zero_le_one _ _)

end ShellAnalysis.V08
