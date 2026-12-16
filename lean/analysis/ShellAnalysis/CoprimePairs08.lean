import ShellAnalysis.BandPairs08
import Mathlib.Data.Int.Interval

/-! # Paper 1, §4.1. Weighted covers of coprime pairs

Count the reduced partner as an integer, independently of how many
moduli can divide it. The shift is signed and nonzero.
-/
noncomputable section
namespace ShellAnalysis.V08
open Finset Real ShellAnalysis.V07

/-- The target map may cover an element more than once. Charge its
weight to a single preimage, with nonnegative weights elsewhere. -/
theorem sum_covered {α β : Type*} [DecidableEq α] (S : Finset α) (U : Finset β)
    (f : β → α) (w : α → ℝ) (v : β → ℝ) (hv : ∀ y ∈ U, 0 ≤ v y)
    (h : ∀ x ∈ S, ∃ y ∈ U, f y = x ∧ w x ≤ v y) :
    ∑ x ∈ S, w x ≤ ∑ y ∈ U, v y := by
  calc
    _ ≤ ∑ x ∈ S, ∑ y ∈ U, if f y = x then v y else 0 := by
      apply sum_le_sum
      intro x hx
      obtain ⟨y,hy,hxy,hv'⟩ := h x hx
      have hu (z) (hz : z ∈ U) : 0 ≤ if f z = x then v z else 0 := by
        split
        · exact hv z hz
        · exact le_rfl
      exact hv'.trans ((ite_eq_left hxy).symm.le.trans (single_le_sum hu hy))
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun y hy => ?_
      by_cases ht : f y ∈ S
      · simp [ht]
      · simpa [ht] using hv y hy

def coprimeNeighbours (ps : Finset ℕ) (u : ℕ) (D : ℝ) (b : ℕ) : Finset ℕ :=
  (neighbours (bandProducts ps u) D b).filter fun m => Nat.Coprime b m

def coprimeWeight (ps : Finset ℕ) (u : ℕ) (D : ℝ) : ℝ :=
  ∑ b ∈ bandProducts ps u, bandCoefficient ps 1 u b *
    ((coprimeNeighbours ps u D b).card:ℝ)

def signedOffsets (D : ℝ) : Finset ℤ :=
  (Icc (-(⌊D⌋₊:ℤ)) (⌊D⌋₊:ℤ)).erase 0

theorem offsets_card {D : ℝ} (hd : 0 ≤ D) :
    ((signedOffsets D).card : ℝ) ≤ 2*D := by
  have hz : (0:ℤ) ∈ Icc (-(⌊D⌋₊:ℤ)) (⌊D⌋₊:ℤ) := mem_Icc.mpr (by omega)
  have he : (signedOffsets D).card = 2 * ⌊D⌋₊ := by
    rw [signedOffsets, card_erase_of_mem hz, Int.card_Icc]
    omega
  rw [he, Nat.cast_mul, Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left (Nat.floor_le hd) (by norm_num)

theorem mem_offsets {D : ℝ} {b m : ℕ} (hne : m ≠ b) (hd : |(b:ℝ) - m| ≤ D) :
    (b:ℤ) - m ∈ signedOffsets D := by
  have hu : ((b:ℤ) - m).natAbs ≤ ⌊D⌋₊ := by
    apply Nat.le_floor
    rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
    exact hd
  exact mem_erase.mpr ⟨by omega, mem_Icc.mpr (by omega)⟩

private theorem congruent_offset {b m d : ℕ} (h : d ∣ m) :
    (b : ZMod d) = (((b:ℤ) - m : ℤ) : ZMod d) := by
  obtain ⟨j,rfl⟩ := h
  simp [Nat.cast_mul]

/-- For fixed b, the shift determines the second integer. Every eligible
second integer has some divisor in the prescribed family of moduli. -/
theorem coprime_row (ps : Finset ℕ) (u : ℕ) (D : ℝ) (M : Finset ℕ)
    (hc : ∀ m ∈ bandProducts ps u, ∃ d ∈ M, d ∣ m) (b : ℕ) :
    ((coprimeNeighbours ps u D b).card:ℝ) ≤
      ∑ t ∈ signedOffsets D, ∑ d ∈ M,
        if (b : ZMod d) = (t : ZMod d) ∧ Nat.Coprime b d then (1:ℝ) else 0 := by
  let v := fun p : ℤ × ℕ =>
    if (b : ZMod p.2) = (p.1 : ZMod p.2) ∧ Nat.Coprime b p.2 then (1:ℝ) else 0
  let f := fun p : ℤ × ℕ => ((b:ℤ) - p.1).toNat
  have hv : ∀ p ∈ signedOffsets D ×ˢ M, 0 ≤ v p := by
    intros
    unfold v
    split <;> norm_num
  have h := sum_covered (coprimeNeighbours ps u D b) _ f (fun _ => (1:ℝ)) v hv (by
    intro m hm
    obtain ⟨hm,hcop⟩ := mem_filter.mp hm
    obtain ⟨hm,hne,hgap⟩ := mem_filter.mp hm
    obtain ⟨d,hd,hdiv⟩ := hc m hm
    refine ⟨((b:ℤ)-m,d),mem_product.mpr ⟨mem_offsets hne hgap,hd⟩,?_,?_⟩
    · simp [f]
    · have hu := hcop.of_dvd_right hdiv
      simp only [v, ite_eq_left (And.intro (congruent_offset (b := b) hdiv) hu), le_rfl])
  rw [sum_product] at h
  simpa only [sum_const, nsmul_eq_mul, mul_one, v] using h

end ShellAnalysis.V08
