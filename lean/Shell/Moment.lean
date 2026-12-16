import Shell.Finite

/-!
# Diagonal reduction in the fixed-modulus argument (§3.4)

Given a power expansion and a complete orthogonality relation, collapse
a short moment to its diagonal. For the higher moment only the selected
characters need a pointwise bound. Shell.Power and Shell.Orthogonality derive
the expansion and orthogonality used here. Shell.FixedModulus combines them.
-/
namespace Shell.Moment
open Lean.Grind
open Shell.Finite

/-- Includes the endpoint d. Two distinct positive integers ≤ d cannot
be congruent modulo d, including when one has residue zero. -/
theorem unique_residue {i j d : Nat} (hi : 0 < i) (hi' : i ≤ d)
    (hj : 0 < j) (hj' : j ≤ d) : i % d = j % d ↔ i = j := by
  by_cases a : i = d <;> by_cases b : j = d
  · simp [a, b]
  · rw [a, Nat.mod_self, Nat.mod_eq_of_lt (show j < d by omega)]
    omega
  · rw [b, Nat.mod_self, Nat.mod_eq_of_lt (show i < d by omega)]
    omega
  · rw [Nat.mod_eq_of_lt (show i < d by omega), Nat.mod_eq_of_lt (show j < d by omega)]

variable {R ι : Type} [CommRing R]

/-- Complete real character kernel, with nonunits omitted. -/
def kernel (R : Type) [CommRing R] (d i j : Nat) : R :=
  if i % d = j % d ∧ Nat.gcd i d = 1 then 1 else 0

/-- An expanded square with coefficients indexed by the product integer. -/
def quadratic (ns : List Nat) (c : Nat → R) (K : Nat → Nat → R) : R :=
  total ns fun i => total ns fun j => (c i * c j) * K i j

/-- The Gram matrix is the real part of χ(i) times the conjugate of χ(j).
The two identities are inputs, not assertions about arbitrary functions. -/
theorem average {d v : Nat} (ns : List Nat) (c : Nat → R)
    (chars : List ι) (weight x : ι → R) (gram : ι → Nat → Nat → R)
    (expand : ∀ χ ∈ chars, x χ ^ (2*v) = quadratic ns c (gram χ))
    (orth : ∀ i ∈ ns, ∀ j ∈ ns,
      total chars (fun χ => weight χ * gram χ i j) = kernel R d i j) :
    total chars (fun χ => weight χ * x χ ^ (2*v)) = quadratic ns c (kernel R d) := by
  let f := fun χ i j => (c i * c j) * (weight χ * gram χ i j)
  calc
    _ = total chars (fun χ => total ns fun i => total ns (f χ i)) := by
      apply Finite.congr
      intro χ hχ
      rw [expand χ hχ, quadratic, ← scale]
      apply Finite.congr
      intro i _
      rw [← scale]
      apply Finite.congr
      intro j _
      unfold f
      grind
    _ = total ns (fun i => total chars (fun χ => total ns (f χ i))) :=
      swap chars ns (fun χ i => total ns (f χ i))
    _ = quadratic ns c (kernel R d) := by
      unfold quadratic
      apply Finite.congr
      intro i hi
      rw [swap chars ns (fun χ => f χ i)]
      apply Finite.congr
      intro j hj
      unfold f
      rw [scale, orth i hi j hj]

theorem diagonal {d : Nat} {ns : List Nat} (nd : ns.Nodup)
    (range : ∀ n ∈ ns, 0 < n ∧ n ≤ d) (c : Nat → R) :
    quadratic ns c (kernel R d) =
      total ns (fun i => if Nat.gcd i d = 1 then c i ^ 2 else 0) := by
  unfold quadratic
  apply Finite.congr
  intro i hi
  let val := if Nat.gcd i d = 1 then c i ^ 2 else 0
  calc
    _ = total ns (fun j => if i = j then val else 0) := by
      apply Finite.congr
      intro j hj
      have ri := range i hi
      have rj := range j hj
      unfold kernel val
      simp only [unique_residue ri.1 ri.2 rj.1 rj.2]
      by_cases hij : i = j
      · subst j
        by_cases hc : Nat.gcd i d = 1 <;> simp [hc, Semiring.mul_zero, Semiring.mul_one,
          Semiring.pow_succ, Semiring.pow_zero, Semiring.one_mul]
      · simp [hij, Semiring.mul_zero]
    _ = val := by rw [pick ns nd, ite_eq_left hi]

variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]

/-- Cut the nonprincipal sum at power 2v, bound the remaining factors
pointwise, then enlarge only the short sum to all characters. -/
theorem extract {u v : Nat} (hu : 2*v ≤ u) (chars : List ι)
    (keep : ι → Bool) (weight x : ι → R) (M : R) (hm : 0 ≤ M)
    (hw : ∀ χ ∈ chars, 0 ≤ weight χ) (hx : ∀ χ ∈ chars, 0 ≤ x χ)
    (bound : ∀ χ ∈ chars, keep χ = true → x χ ≤ M) :
    total chars (fun χ => if keep χ then weight χ * x χ ^ u else 0) ≤
      M ^ (u-2*v) * total chars (fun χ => weight χ * x χ ^ (2*v)) := by
  rw [← scale]
  apply Finite.mono
  intro χ hχ
  have hx' := hx χ hχ
  have hbase := OrderedRing.mul_nonneg (hw χ hχ) (pow_nonneg hx' (2*v))
  split
  · rename_i hkeep
    have hp := OrderedRing.mul_le_mul_of_nonneg_right
      (pow_mono hx' (bound χ hχ hkeep) (u-2*v)) hbase
    have heq : x χ ^ u = x χ ^ (u-2*v) * x χ ^ (2*v) := by
      rw [← Semiring.pow_add, Nat.sub_add_cancel hu]
    rw [heq]
    exact Std.le_trans (Std.le_of_eq (by grind)) hp
  · exact OrderedRing.mul_nonneg (pow_nonneg hm _) hbase

/-- Fixed-modulus inequality. The right side is the full squared coefficient
norm times the saving from the remaining powers. -/
theorem fixed_modulus {d u v : Nat} (hu : 2*v ≤ u)
    (ns : List Nat) (nd : ns.Nodup) (range : ∀ n ∈ ns, 0 < n ∧ n ≤ d)
    (c : Nat → R) (chars : List ι) (keep : ι → Bool) (weight x : ι → R)
    (gram : ι → Nat → Nat → R) (M : R) (hm : 0 ≤ M)
    (hw : ∀ χ ∈ chars, 0 ≤ weight χ) (hx : ∀ χ ∈ chars, 0 ≤ x χ)
    (bound : ∀ χ ∈ chars, keep χ = true → x χ ≤ M)
    (expand : ∀ χ ∈ chars, x χ ^ (2*v) = quadratic ns c (gram χ))
    (orth : ∀ i ∈ ns, ∀ j ∈ ns,
      total chars (fun χ => weight χ * gram χ i j) = kernel R d i j) :
    total chars (fun χ => if keep χ then weight χ * x χ ^ u else 0) ≤
      M ^ (u-2*v) * total ns (fun i => c i ^ 2) := by
  have hl := extract hu chars keep weight x M hm hw hx bound
  rw [average ns c chars weight x gram expand orth, diagonal nd range] at hl
  apply Std.le_trans hl
  apply OrderedRing.mul_le_mul_of_nonneg_left _ (pow_nonneg hm _)
  apply Finite.mono
  intro i _
  split
  · exact Std.le_refl _
  · exact OrderedRing.sq_nonneg

end Shell.Moment
