import ShellAnalysis.PasData08
import Mathlib.NumberTheory.Divisors

/-! # Paper 1, §6.1. The discrepancy in primitive-character notation

Pascadi (2025), equation (4.1), groups primitive characters by conductors
dividing the current modulus. On units the level change is reduction to
that conductor. On nonunits the unit indicator must be retained even if
some reduced arguments become units at smaller conductors.
-/
noncomputable section
namespace ShellAnalysis.V08
open Finset V07 Real
open scoped Classical

private theorem pas_fibre {d f : ℕ} [NeZero d] {L : ℝ}
    (h : f ∣ d) (hle : (f:ℝ) ≤ exp L) :
    ((smallChars d L).filter fun χ => χ.conductor = f) =
      (primitives f).image (DirichletCharacter.changeLevel h) := by
  ext χ
  constructor
  · intro hχ
    have he := (mem_filter.mp hχ).2
    subst f
    exact mem_image.mpr ⟨χ.primitiveCharacter, mem_filter.mpr
      ⟨mem_univ _, χ.primitiveCharacter_isPrimitive⟩, χ.changeLevel_primitiveCharacter⟩
  · intro hχ
    obtain ⟨ψ,hψ,rfl⟩ := mem_image.mp hχ
    have he : (DirichletCharacter.changeLevel h ψ).conductor = f := by
      rw [DirichletCharacter.conductor_changeLevel]
      exact (mem_filter.mp hψ).2
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, he.symm ▸ hle⟩,he⟩

/-- Each primitive character occurs once, including conductor one.
The dependent conditional supplies the proof for the reduction map. -/
theorem pas_small_primitive {d : ℕ} [NeZero d] (L : ℝ) (k : ZMod d) :
    (∑ χ ∈ smallChars d L, χ k) =
      (if IsUnit k then (1:ℂ) else 0) *
        ∑ f ∈ d.divisors.filter (fun f : ℕ => (f:ℝ) ≤ exp L),
          if h : f ∣ d then ∑ ψ ∈ primitives f, ψ (ZMod.castHom h (ZMod f) k) else 0 := by
  by_cases hk : IsUnit k
  · rw [ite_eq_left hk,one_mul]
    have hm : ∀ χ ∈ smallChars d L,
        χ.conductor ∈ d.divisors.filter fun f : ℕ => (f:ℝ) ≤ exp L :=
      fun χ hχ => mem_filter.mpr ⟨Nat.mem_divisors.mpr
        ⟨χ.conductor_dvd_level,NeZero.ne d⟩,(mem_filter.mp hχ).2⟩
    rw [← sum_fiberwise_of_maps_to (g := fun χ : DirichletCharacter ℂ d => χ.conductor) hm]
    refine sum_congr rfl fun f hf => ?_
    obtain ⟨hd,hle⟩ := mem_filter.mp hf
    have h := Nat.dvd_of_mem_divisors hd
    rw [pas_fibre h hle, sum_image (DirichletCharacter.changeLevel_injective (R := ℂ) h).injOn,
      dite_eq_left h]
    refine sum_congr rfl fun ψ _ => ?_
    exact DirichletCharacter.changeLevel_eq_cast_of_dvd ψ h hk.unit
  · rw [ite_eq_right hk,zero_mul]
    exact sum_eq_zero fun χ _ => MulChar.map_nonunit χ hk

/-- With t a unit, this is Pascadi's discrepancy at k = n/t, D = exp L. -/
theorem shiftKernel_primitive {d : ℕ} [NeZero d] {t : ℤ}
    (ht : IsUnit (t:ZMod d)) (L : ℝ) (n : ℕ) :
    let k := (n:ZMod d) * (t:ZMod d)⁻¹
    shiftKernel d L t n =
      (if k = 1 then 1 else 0) -
      ((1/(d.totient:ℝ):ℝ):ℂ) * ((if IsUnit k then (1:ℂ) else 0) *
        ∑ f ∈ d.divisors.filter (fun f : ℕ => (f:ℝ) ≤ exp L),
          if h : f ∣ d then ∑ ψ ∈ primitives f, ψ (ZMod.castHom h (ZMod f) k) else 0) := by
  dsimp only
  rw [shiftKernel_unit ht, pas_small_primitive]

end ShellAnalysis.V08
