import ShellAnalysis.EnergyBands07

/-!
# Paper 1 §4.3. Regrouping the band moment by conductor

At positive level d, the characters of conductor f are exactly the lifts
of primitive characters at f when f divides d. The level-one character
is included, so the regrouping preserves the principal contribution.
-/
noncomputable section
namespace ShellAnalysis.V08
open Finset Real ShellAnalysis.V07
open scoped Classical

private theorem conductor_fiber {d : ℕ} [NeZero d] (f : ℕ)
    (w : DirichletCharacter ℂ d → ℝ) :
    (∑ χ : DirichletCharacter ℂ d with χ.conductor = f, w χ) =
      ∑ χ ∈ primitives f, if h : f ∣ d then w (DirichletCharacter.changeLevel h χ)
        else 0 := by
  by_cases h : f ∣ d
  · have him : (univ.filter fun χ : DirichletCharacter ℂ d => χ.conductor = f) =
        (primitives f).image (DirichletCharacter.changeLevel h) := by
      ext χ
      simp only [mem_filter, mem_univ, true_and, mem_image]
      constructor
      · intro he
        subst f
        exact ⟨χ.primitiveCharacter, mem_filter.mpr
          ⟨mem_univ _, χ.primitiveCharacter_isPrimitive⟩, χ.changeLevel_primitiveCharacter⟩
      · rintro ⟨ψ,hψ,rfl⟩
        rw [DirichletCharacter.conductor_changeLevel]
        exact (mem_filter.mp hψ).2
    rw [him, sum_image (DirichletCharacter.changeLevel_injective (R := ℂ) h).injOn]
    simp only [dite_eq_left h]
  · have hn (χ : DirichletCharacter ℂ d) : χ.conductor ≠ f := by
      intro he
      exact h (he ▸ χ.conductor_dvd_level)
    rw [sum_filter]
    simp [h,hn]

/-- The band moment is unchanged by summing first over primitive characters.
The set S may contain additional indices, which contribute zero. -/
theorem conductor_decomposition (ps D : Finset ℕ) (J : ℝ) (u : ℕ) (S : Finset ℕ)
    (hd : ∀ d ∈ D, 0 < d) (hs : ∀ d ∈ D, ∀ f : ℕ, f ∣ d → f ∈ S) :
    bandMoment ps D J u = ∑ f ∈ S, ∑ χ ∈ primitives f, ∑ d ∈ D,
      if h : f ∣ d then (1 / (d.totient : ℝ)) *
        ‖bandSum ps J (DirichletCharacter.changeLevel h χ)‖ ^ u else 0 := by
  let w (d : ℕ) (χ : DirichletCharacter ℂ d) :=
    (1 / (d.totient : ℝ)) * ‖bandSum ps J χ‖ ^ u
  have hlevel (d : ℕ) (hm : d ∈ D) :
      (∑ χ : DirichletCharacter ℂ d, w d χ) = ∑ f ∈ S, ∑ χ ∈ primitives f,
        if h : f ∣ d then w d (DirichletCharacter.changeLevel h χ) else 0 := by
    let _ : NeZero d := ⟨(hd d hm).ne'⟩
    have hf : ∀ χ ∈ (univ : Finset (DirichletCharacter ℂ d)), χ.conductor ∈ S :=
      fun χ _ => hs d hm _ χ.conductor_dvd_level
    rw [← sum_fiberwise_of_maps_to (g := fun χ : DirichletCharacter ℂ d => χ.conductor) hf]
    exact sum_congr rfl fun f _ => conductor_fiber f (w d)
  unfold bandMoment
  simp only [mul_sum]
  refine (sum_congr rfl hlevel).trans ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem conductor_cover (ps D : Finset ℕ) (J : ℝ) (u : ℕ) (S : Finset ℕ)
    (hd : ∀ d ∈ D, 0 < d) (hs : ∀ d ∈ D, ∀ f : ℕ, f ∣ d → f ∈ S) :
    bandMoment ps D J u ≤ ∑ f ∈ S, ∑ χ ∈ primitives f, ∑ d ∈ D,
      if h : f ∣ d then (1 / (d.totient : ℝ)) *
        ‖bandSum ps J (DirichletCharacter.changeLevel h χ)‖ ^ u else 0 :=
  (conductor_decomposition ps D J u S hd hs).le

end ShellAnalysis.V08
