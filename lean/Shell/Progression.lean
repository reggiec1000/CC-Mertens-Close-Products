import Shell.Aggregate
import Shell.Power

/-!
# The passage from a residue class to a character moment (§3.2)

The prime list for smoothing can be larger than the band. We allow weights
at least one on the band and nonnegative outside. A complete character
identity then bounds a progression by the *unscaled* u-th absolute moment.
-/
namespace Shell.Progression
open Lean.Grind Shell.Finite Shell.Coefficients Shell.Power
attribute [local instance] Semiring.natCast

variable {R ι : Type} [CommRing R]
variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem cast_total {α : Type} (xs : List α) (f : α → Nat) :
    (((xs.map f).sum : Nat) : R) = (total xs (fun i => (f i : R)) : R) := by
  induction xs with
  | nil => exact Semiring.natCast_zero
  | cons x xs ih => rw [List.map_cons, List.sum_cons, Semiring.natCast_add, total_cons, ih]

theorem tuple_lower (xs : List Nat) (w : Nat → R) (h : ∀ p ∈ xs, 1 ≤ w p) :
    1 ≤ tupleWeight w xs := by
  induction xs with
  | nil => simp [tupleWeight, Std.le_refl]
  | cons p xs ih =>
    obtain ⟨hp, hxs⟩ := List.forall_mem_cons.mp h
    have step := OrderedRing.mul_le_mul_of_nonneg_left (ih hxs)
      (Std.le_trans OrderedRing.zero_le_one hp)
    rw [Semiring.mul_one] at step
    exact Std.le_trans hp step

theorem tuple_nonneg (xs : List Nat) (w : Nat → R) (h : ∀ p ∈ xs, 0 ≤ w p) :
    0 ≤ tupleWeight w xs := by
  induction xs with
  | nil => exact OrderedRing.zero_le_one
  | cons p xs ih =>
    obtain ⟨hp, hxs⟩ := List.forall_mem_cons.mp h
    exact OrderedRing.mul_nonneg hp (ih hxs)

omit [Std.LawfulOrderLT R] in
theorem total_nonneg {α : Type} (xs : List α) (f : α → R)
    (h : ∀ a ∈ xs, 0 ≤ f a) : 0 ≤ total xs f := by
  rw [← total_zero (R := R) xs]
  exact Finite.mono xs h

/-- A weighted sum over the smoothed support majorizes the original count. -/
theorem smooth {P u d h : Nat} (ps : List Nat) (w : Nat → R)
    (cover : Examples.primes P ⊆ ps) (pos : ∀ p ∈ ps, 0 ≤ w p)
    (onBand : ∀ p ∈ Examples.primes P, 1 ≤ w p) :
    ((Aggregate.reduced P u d h).length : R) ≤
      total (tuples ps u) (fun xs => tupleWeight w xs * Moment.kernel R d h xs.prod) := by
  let target := Aggregate.reduced P u d h
  have hnd : target.Nodup :=
    List.Nodup.sublist List.filter_sublist (tuples_nodup (Aggregate.primes_nodup P) u)
  have sub : target ⊆ (tuples ps u).filter (fun xs => decide (xs ∈ target)) := by
    intro xs hx
    obtain ⟨hl, hall⟩ := mem_tuples.mp (List.mem_filter.mp hx).1
    exact List.mem_filter.mpr ⟨mem_tuples.mpr ⟨hl, fun p hp => cover (hall p hp)⟩,
      decide_eq_true hx⟩
  have count := hnd.length_le_of_subset sub
  have cast {a b : Nat} (hab : a ≤ b) : (a : R) ≤ b := by
    have hn : (0:R) ≤ ((b-a : Nat) : R) := OrderedRing.natCast_nonneg
    have hh := OrderedAdd.add_le_add (Std.le_refl (a:R)) hn
    rw [Semiring.add_zero, ← Semiring.natCast_add, Nat.add_sub_of_le hab] at hh
    exact hh
  apply Std.le_trans (cast count)
  have ind (ys : List (List Nat)) :
      ((ys.filter (fun xs => decide (xs ∈ target))).length : R) =
        total ys (fun xs => if xs ∈ target then (1:R) else 0) := by
    induction ys with
    | nil => exact Semiring.natCast_zero
    | cons x xs ih =>
      by_cases hx : x ∈ target
      · simp [hx]
        rw [Semiring.natCast_succ, ih, Semiring.add_comm]
      · simp [hx, ih, AddCommMonoid.zero_add]
  rw [ind]
  apply Finite.mono
  intro xs hx
  by_cases hm : xs ∈ target
  · obtain ⟨hxs, hclass⟩ := List.mem_filter.mp hm
    obtain ⟨hg, he⟩ := decide_eq_true_iff.mp hclass
    have low := tuple_lower xs w (fun p hp => onBand p ((mem_tuples.mp hxs).2 p hp))
    simpa [hm, Moment.kernel, he, hg, Semiring.mul_one] using low
  · rw [ite_eq_right hm]
    apply OrderedRing.mul_nonneg (tuple_nonneg xs w (fun p hp => pos p ((mem_tuples.mp hx).2 p hp)))
    unfold Moment.kernel
    split
    · exact OrderedRing.zero_le_one
    · exact Std.le_refl _

/-- One admissible shift at one modulus. The weights on the character
family will be 1/φ(d) in the application. -/
theorem residue_le {P u d h : Nat} (ps : List Nat) (w : Nat → R)
    (cover : Examples.primes P ⊆ ps) (pos : ∀ p ∈ ps, 0 ≤ w p)
    (onBand : ∀ p ∈ Examples.primes P, 1 ≤ w p)
    (chars : List ι) (μ x : ι → R) (z : ι → Phase R)
    (hμ : ∀ χ ∈ chars, 0 ≤ μ χ) (hx : ∀ χ ∈ chars, 0 ≤ x χ)
    (norm : ∀ χ ∈ chars, x χ ^ 2 = lin ps w (z χ).re ^ 2 + lin ps w (z χ).im ^ 2)
    (unit : ∀ χ ∈ chars, (z χ).unitLaw d)
    (orth : ∀ i j, total chars (fun χ => μ χ * (z χ).gram i j) = Moment.kernel R d i j) :
    ((Aggregate.reduced P u d h).length : R) ≤ total chars (fun χ => μ χ * x χ ^ u) := by
  by_cases hh : Nat.gcd h d = 1
  · apply Std.le_trans (smooth ps w cover pos onBand)
    have heq :
        total (tuples ps u) (fun xs => tupleWeight w xs * Moment.kernel R d h xs.prod) =
        total chars (fun χ => μ χ *
          total (tuples ps u) (fun xs => tupleWeight w xs * (z χ).gram xs.prod h)) := by
      simp only [← scale]
      rw [swap chars (tuples ps u)
        (fun χ xs => μ χ * (tupleWeight w xs * (z χ).gram xs.prod h))]
      apply Finite.congr
      intro xs _
      rw [← orth, ← scale]
      apply Finite.congr
      intro χ _
      unfold Phase.gram
      grind
    rw [heq]
    apply Finite.mono
    intro χ hχ
    apply OrderedRing.mul_le_mul_of_nonneg_left _ (hμ χ hχ)
    apply projection_le _ _ _ _ _ _ (hx χ hχ) (norm χ hχ)
    exact (unit χ hχ h).trans (ite_eq_left hh)
  · have hzero : Aggregate.reduced P u d h = [] := by
      simp [Aggregate.reduced, hh]
    rw [hzero, List.length_nil, Semiring.natCast_zero]
    apply total_nonneg
    exact fun χ hχ => OrderedRing.mul_nonneg (hμ χ hχ) (pow_nonneg (hx χ hχ) u)

end Shell.Progression
