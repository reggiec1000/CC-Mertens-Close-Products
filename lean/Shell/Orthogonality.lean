import Shell.Phase
import Shell.Coefficients

/-!
# Character orthogonality in real coordinates

The character family is given by its elementary properties. In particular,
translation by a character permutes the weighted list, and distinct units
are separated. Orthogonality follows by translating the two coordinates
of the average of χ(i) times the conjugate of χ(j).
-/

namespace Shell.Orthogonality
open Lean.Grind Shell.Finite

variable {R ι : Type} [CommRing R]

/-- Properties of a complete weighted character family modulo d.
Translation preserves weights. No orthogonality relation is assumed. -/
structure Family (d : Nat) (chars : List ι) (weight : ι → R) (phase : ι → Phase R) : Prop where
  normalized : total chars weight = 1
  units : ∀ χ ∈ chars, (phase χ).unitLaw d
  periodic : ∀ χ ∈ chars, ∀ i j, i % d = j % d →
    (phase χ).re i = (phase χ).re j ∧ (phase χ).im i = (phase χ).im j
  separates : ∀ i j, Nat.gcd i d = 1 → Nat.gcd j d = 1 → i % d ≠ j % d →
    ∃ ψ ∈ chars, (phase ψ).re i ≠ (phase ψ).re j ∨ (phase ψ).im i ≠ (phase ψ).im j
  translate : ∀ ψ ∈ chars, ∃ t : ι → ι, (chars.map t).Perm chars ∧
    ∀ χ ∈ chars, weight (t χ) = weight χ ∧ ∀ n,
      (phase (t χ)).re n = (phase ψ).re n * (phase χ).re n -
        (phase ψ).im n * (phase χ).im n ∧
      (phase (t χ)).im n = (phase ψ).re n * (phase χ).im n +
        (phase ψ).im n * (phase χ).re n

variable {d : Nat} {chars : List ι} {weight : ι → R} {phase : ι → Phase R}

private theorem total_perm {xs ys : List ι} (h : xs.Perm ys) (f : ι → R) :
    total xs f = total ys f := by
  induction h with
  | nil => rfl
  | cons x _ ih => rw [total_cons, total_cons, ih]
  | swap x y xs => simp only [total_cons, AddCommMonoid.add_left_comm (f y) (f x)]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Sum one coordinate of a linear transformation over a permutation. -/
private theorem translate_sum (t : ι → ι) (hperm : (chars.map t).Perm chars)
    (f g : ι → R) (a b : R) (h : ∀ χ ∈ chars, f (t χ) = a * f χ + b * g χ) :
    total chars f = a * total chars f + b * total chars g := by
  rw [← scale, ← scale, ← total_add]
  calc
    _ = total (chars.map t) f := (total_perm hperm f).symm
    _ = _ := by rw [Coefficients.total_map]; exact Finite.congr _ h

/-- The imaginary part paired with the real part `Phase.gram`. -/
def skew (χ : Phase R) (i j : Nat) : R :=
  χ.im i * χ.re j - χ.re i * χ.im j

private theorem Family.fixed (F : Family d chars weight phase)
    (ψ : ι) (hψ : ψ ∈ chars) (i j : Nat) :
    let x := total chars (fun χ => weight χ * (phase χ).gram i j)
    let y := total chars (fun χ => weight χ * skew (phase χ) i j)
    let a := (phase ψ).gram i j
    let b := skew (phase ψ) i j
    x = a*x + (-b)*y ∧ y = b*x + a*y := by
  obtain ⟨t, hperm, ht⟩ := F.translate ψ hψ
  let f := fun χ => weight χ * (phase χ).gram i j
  let g := fun χ => weight χ * skew (phase χ) i j
  let a := (phase ψ).gram i j
  let b := skew (phase ψ) i j
  constructor
  · apply translate_sum t hperm f g a (-b)
    intro χ hχ
    obtain ⟨hw, hm⟩ := ht χ hχ
    unfold f g a b Phase.gram skew
    rw [hw, (hm i).1, (hm i).2, (hm j).1, (hm j).2]
    grind
  · have h : total chars g = a * total chars g + b * total chars f := by
      apply translate_sum t hperm g f a b
      intro χ hχ
      obtain ⟨hw, hm⟩ := ht χ hχ
      unfold f g a b Phase.gram skew
      rw [hw, (hm i).1, (hm i).2, (hm j).1, (hm j).2]
      grind
    rw [Semiring.add_comm] at h
    exact h

private theorem Family.same (F : Family d chars weight phase)
    (i j : Nat) (h : i % d = j % d) :
    total chars (fun χ => weight χ * (phase χ).gram i j) = Moment.kernel R d i j := by
  let c := Moment.kernel R d i j
  calc
    _ = total chars (fun χ => c * weight χ) := by
      apply Finite.congr
      intro χ hχ
      obtain ⟨hre, him⟩ := F.periodic χ hχ i j h
      have hu := F.units χ hχ i
      unfold c Moment.kernel Phase.gram
      rw [← hre, ← him, CommSemiring.mul_comm]
      simp only [h, true_and]
      rw [← hu]
      grind
    _ = c := by rw [scale, F.normalized, Semiring.mul_one]

variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]

private theorem nonunit (χ : Phase R) (hu : χ.unitLaw d) (i : Nat)
    (hi : Nat.gcd i d ≠ 1) : χ.re i = 0 ∧ χ.im i = 0 := by
  have h := hu i
  rw [ite_eq_right hi] at h
  have hr : 0 ≤ χ.re i ^ 2 := OrderedRing.sq_nonneg
  have hm : 0 ≤ χ.im i ^ 2 := OrderedRing.sq_nonneg
  constructor
  · apply Classical.byContradiction
    intro hne
    have := OrderedRing.sq_pos hne
    grind
  · apply Classical.byContradiction
    intro hne
    have := OrderedRing.sq_pos hne
    grind

/-- Distinct unit vectors have inner product strictly below one. -/
private theorem gram_lt (x y u v : R) (hx : x^2 + y^2 = 1) (hu : u^2 + v^2 = 1)
    (h : x ≠ u ∨ y ≠ v) : x*u + y*v < 1 := by
  have h₁ : 0 ≤ (x-u)^2 := OrderedRing.sq_nonneg
  have h₂ : 0 ≤ (y-v)^2 := OrderedRing.sq_nonneg
  rcases h with h | h
  · have hpos : 0 < (x-u)^2 := OrderedRing.sq_pos (by grind)
    grind
  · have hpos : 0 < (y-v)^2 := OrderedRing.sq_pos (by grind)
    grind

/-- A fixed vector has squared length equal to a times its squared length. -/
private theorem fixed_zero (x y a b : R) (ha : a < 1)
    (hx : x = a*x + (-b)*y) (hy : y = b*x + a*y) : x = 0 := by
  have he : x^2 + y^2 = a * (x^2 + y^2) := by grind
  apply Classical.byContradiction
  intro hne
  have h₁ := OrderedRing.sq_pos hne
  have h₂ : 0 ≤ y^2 := OrderedRing.sq_nonneg
  have hpos : 0 < x^2 + y^2 := by grind
  have hlt := OrderedRing.mul_lt_mul_of_pos_right ha hpos
  rw [Semiring.one_mul, ← he] at hlt
  exact Std.lt_irrefl hlt

/-- Real character orthogonality, including nonunits and equal residues. -/
theorem Family.orth (F : Family d chars weight phase) (i j : Nat) :
    total chars (fun χ => weight χ * (phase χ).gram i j) = Moment.kernel R d i j := by
  by_cases hij : i % d = j % d
  · exact F.same i j hij
  simp only [Moment.kernel, hij, false_and, ite_false]
  by_cases hu : Nat.gcd i d = 1 ∧ Nat.gcd j d = 1
  · obtain ⟨ψ, hψ, hne⟩ := F.separates i j hu.1 hu.2 hij
    have hi := F.units ψ hψ i
    have hj := F.units ψ hψ j
    rw [ite_eq_left hu.1] at hi
    rw [ite_eq_left hu.2] at hj
    have hlt := gram_lt _ _ _ _ hi hj hne
    obtain ⟨hx, hy⟩ := F.fixed ψ hψ i j
    exact fixed_zero _ _ _ _ hlt hx hy
  · rw [← total_zero (R := R) chars]
    apply Finite.congr
    intro χ hχ
    by_cases hi : Nat.gcd i d = 1
    · have hj : Nat.gcd j d ≠ 1 := fun h => hu ⟨hi, h⟩
      obtain ⟨hre, him⟩ := nonunit _ (F.units χ hχ) j hj
      simp [Phase.gram, hre, him, Semiring.mul_zero, Semiring.add_zero]
    · obtain ⟨hre, him⟩ := nonunit _ (F.units χ hχ) i hi
      simp [Phase.gram, hre, him, Semiring.zero_mul, Semiring.add_zero, Semiring.mul_zero]

end Shell.Orthogonality
