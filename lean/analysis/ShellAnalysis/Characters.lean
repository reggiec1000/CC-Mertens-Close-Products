import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Shell.Orthogonality
import Shell.FixedModulus

/-!
# The complete family of complex Dirichlet characters

Specialise the finite argument in `Shell.Orthogonality` to all characters
modulo a positive integer. The separation step uses the duality theorem
for finite abelian groups, independently of the orthogonality sum.
-/

noncomputable section

namespace ShellAnalysis.Characters

variable {d : ℕ}

/-- The real coordinates of an actual Dirichlet character, evaluated on naturals. -/
def phase (χ : DirichletCharacter ℂ d) : Shell.Phase ℝ where
  re n := (χ (n : ZMod d)).re
  im n := (χ (n : ZMod d)).im
  re_one := by simp
  im_one := by simp
  re_mul a b := by rw [Nat.cast_mul, map_mul, Complex.mul_re]
  im_mul a b := by rw [Nat.cast_mul, map_mul, Complex.mul_im]

/-- Enumerate each character once, with no prescribed ordering. -/
def chars (d : ℕ) : List (DirichletCharacter ℂ d) := Finset.univ.toList

/-- Each character receives mass 1/φ(d). -/
def weight (_ : DirichletCharacter ℂ d) : ℝ := 1 / (d.totient : ℝ)

theorem mem_chars (χ : DirichletCharacter ℂ d) : χ ∈ chars d :=
  Finset.mem_toList.mpr (Finset.mem_univ _)

theorem chars_nodup (d : ℕ) : (chars d).Nodup := Finset.nodup_toList _

theorem weight_nonneg (χ : DirichletCharacter ℂ d) : 0 ≤ weight χ :=
  div_nonneg zero_le_one (Nat.cast_nonneg _)

theorem periodic (χ : DirichletCharacter ℂ d) (i j : ℕ) (h : i % d = j % d) :
    (phase χ).re i = (phase χ).re j ∧ (phase χ).im i = (phase χ).im j := by
  have heq := (ZMod.natCast_eq_natCast_iff' i j d).mpr h
  exact ⟨congrArg (fun a => (χ a).re) heq, congrArg (fun a => (χ a).im) heq⟩

theorem translate_perm (ψ : DirichletCharacter ℂ d) :
    ((chars d).map (fun χ => ψ * χ)).Perm (chars d) := by
  have h := Group.mulLeft_bijective ψ
  apply (List.perm_ext_iff_of_nodup ((chars_nodup d).map h.injective)
    (chars_nodup d)).mpr
  intro χ
  obtain ⟨η, hη⟩ := h.surjective χ
  exact ⟨fun _ => mem_chars χ, fun _ => List.mem_map.mpr ⟨η, mem_chars η, hη⟩⟩

private theorem enough (n : ℕ) [NeZero n] : HasEnoughRootsOfUnity ℂ n where
  prim := ⟨_, Complex.isPrimitiveRoot_exp n (NeZero.ne n)⟩
  cyc := rootsOfUnity.isCyclic ℂ n

theorem chars_length (d : ℕ) [NeZero d] : (chars d).length = d.totient := by
  let _ : HasEnoughRootsOfUnity ℂ (Monoid.exponent (ZMod d)ˣ) := enough _
  rw [chars, Finset.length_toList, Finset.card_univ, ← Nat.card_eq_fintype_card]
  exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ d

theorem normalized (d : ℕ) [NeZero d] :
    Shell.Finite.total (chars d) weight = 1 := by
  unfold weight
  rw [Shell.Coefficients.total_const, chars_length, one_div]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne d.totient))

/-- On a unit, conjugating the value gives the inverse character's value.
On a nonunit, every character vanishes. -/
theorem unitLaw (χ : DirichletCharacter ℂ d) : (phase χ).unitLaw d := by
  intro n
  change (χ (n : ZMod d)).re ^ 2 + (χ (n : ZMod d)).im ^ 2 =
    if Nat.gcd n d = 1 then 1 else 0
  by_cases h : Nat.gcd n d = 1
  · have hu : IsUnit (n : ZMod d) := (ZMod.isUnit_iff_coprime n d).mpr h
    have he : star (χ (n : ZMod d)) * χ (n : ZMod d) = 1 := by
      rw [MulChar.star_apply', ← MulChar.mul_apply, inv_mul_cancel, MulChar.one_apply hu]
    rw [ite_eq_left h]
    simpa only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      neg_mul, sub_neg_eq_add, Complex.one_re, sq] using congrArg Complex.re he
  · have hu : ¬IsUnit (n : ZMod d) := fun hu => h ((ZMod.isUnit_iff_coprime n d).mp hu)
    simp [h, MulChar.map_nonunit χ hu]

/-- A character distinguishing i⁻¹j from 1 separates the two residue classes. -/
theorem separates [NeZero d] (i j : ℕ) (hi : Nat.gcd i d = 1) (hij : i % d ≠ j % d) :
    ∃ ψ ∈ chars d, (phase ψ).re i ≠ (phase ψ).re j ∨
      (phase ψ).im i ≠ (phase ψ).im j := by
  let _ : HasEnoughRootsOfUnity ℂ (Monoid.exponent (ZMod d)ˣ) := enough _
  have hu : IsUnit (i : ZMod d) := (ZMod.isUnit_iff_coprime i d).mpr hi
  have hne : (i : ZMod d) ≠ (j : ZMod d) :=
    fun he => hij ((ZMod.natCast_eq_natCast_iff' i j d).mp he)
  have hn : (i : ZMod d)⁻¹ * (j : ZMod d) ≠ 1 :=
    fun he => hne ((ZMod.inv_mul_eq_one_of_isUnit hu _).mp he)
  obtain ⟨ψ, hψ⟩ :=
    DirichletCharacter.exists_apply_ne_one_of_hasEnoughRootsOfUnity ℂ hn
  have hval : ψ (i : ZMod d) ≠ ψ (j : ZMod d) := by
    intro he
    apply hψ
    rw [map_mul, ← he, ← map_mul, ZMod.inv_mul_of_unit _ hu, map_one]
  refine ⟨ψ, mem_chars ψ, ?_⟩
  by_cases hr : (phase ψ).re i = (phase ψ).re j
  · exact Or.inr (fun hm => hval (Complex.ext hr hm))
  · exact Or.inl hr

/-- The complete complex character family satisfies the finite hypotheses. -/
theorem family (d : ℕ) [NeZero d] :
    Shell.Orthogonality.Family d (chars d) weight phase where
  normalized := normalized d
  units χ _ := unitLaw χ
  periodic χ _ := periodic χ
  separates i j hi _ hij := separates i j hi hij
  translate ψ _ := by
    refine ⟨fun χ => ψ * χ, translate_perm ψ, ?_⟩
    intro χ _
    refine ⟨rfl, ?_⟩
    intro n
    exact ⟨Complex.mul_re _ _, Complex.mul_im _ _⟩

/-- Orthogonality including nonunits, in the normalization of the short moment. -/
theorem orth (d : ℕ) [NeZero d] (i j : ℕ) :
    Shell.Finite.total (chars d) (fun χ => weight χ * (phase χ).gram i j) =
      Shell.Moment.kernel ℝ d i j :=
  (family d).orth i j

section Smooth

open Shell.FixedModulus
variable {P L : ℕ}

/-- The smoothed prime sum, in the ordinary complex notation. -/
def charSum (S : Smooth ℝ P L) (χ : DirichletCharacter ℂ d) : ℂ :=
  ∑ p ∈ S.ps.toFinset, (S.w p : ℂ) * χ (p : ZMod d)

theorem norm_charSum_sq (S : Smooth ℝ P L) (χ : DirichletCharacter ℂ d) :
    ‖charSum S χ‖ ^ 2 =
      Shell.Power.lin S.ps S.w (phase χ).re ^ 2 +
      Shell.Power.lin S.ps S.w (phase χ).im ^ 2 := by
  rw [charSum, Complex.sq_norm, Complex.normSq_apply, Complex.re_sum, Complex.im_sum]
  simp only [List.sum_toFinset _ S.nodup, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
    Shell.Power.lin, Shell.Finite.total, phase, sq]

/-- The principal character is the indicator of units. -/
theorem principal_le (S : Smooth ℝ P L) (d : ℕ) :
    ‖charSum S (1 : DirichletCharacter ℂ d)‖ ≤ Shell.Finite.total S.ps S.w := by
  rw [charSum, Shell.Finite.total, ← List.sum_toFinset _ S.nodup]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro p hp
  have hp' := S.pos p (List.mem_toFinset.mp hp)
  by_cases hu : IsUnit (p : ZMod d)
  · simp [MulChar.one_apply hu, Complex.norm_real, Real.norm_of_nonneg hp']
  · simpa [MulChar.map_nonunit _ hu] using hp'

open scoped Classical

/-- Only the principal character is exceptional. -/
def nonprincipal (χ : DirichletCharacter ℂ d) : Bool := decide (χ ≠ 1)

theorem principal_mass (d : ℕ) :
    Shell.Finite.total (chars d) (fun χ => if nonprincipal χ then 0 else weight χ) =
      1 / (d.totient : ℝ) := by
  rw [Shell.Finite.total, ← List.sum_toFinset _ (chars_nodup d)]
  simp [nonprincipal, weight, mem_chars]

/-- Construct the fixed-modulus data from an actual nonprincipal estimate.
The other two bounds contain no character sums. -/
def toData [NeZero d] (S : Smooth ℝ P L) {X M ρ : ℝ}
    (bound : ∀ χ : DirichletCharacter ℂ d, χ ≠ 1 → ‖charSum S χ‖ ≤ M)
    (major : Shell.Finite.total S.ps S.w ≤ X) (mass : 1 / (d.totient : ℝ) ≤ ρ) :
    Data (DirichletCharacter ℂ d) S d X M ρ where
  chars := chars d
  μ := weight
  z := phase
  x χ := ‖charSum S χ‖
  keep := nonprincipal
  family := family d
  weight_pos χ _ := weight_nonneg χ
  abs_pos χ _ := norm_nonneg _
  norm χ _ := norm_charSum_sq S χ
  bound χ _ h := bound χ (of_decide_eq_true h)
  exception χ _ h := by
    have he : χ = 1 := by simpa [nonprincipal] using h
    rw [he]
    exact (principal_le S d).trans major
  mass := (principal_mass d).le.trans mass

end Smooth

end ShellAnalysis.Characters
