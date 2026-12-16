import Std

/-!
Finite sums and order facts used for the fixed-modulus argument.
The scalars are arbitrary linearly ordered commutative rings.
-/
namespace Shell.Finite
open Lean.Grind

variable {R α β : Type} [CommRing R]

def total (xs : List α) (f : α → R) : R := (xs.map f).sum

@[simp] theorem total_nil (f : α → R) : total [] f = 0 := rfl
@[simp] theorem total_cons (x : α) (xs : List α) (f : α → R) :
    total (x :: xs) f = f x + total xs f := by simp [total]

theorem congr (xs : List α) {f g : α → R} (h : ∀ x ∈ xs, f x = g x) :
    total xs f = total xs g := by
  unfold total
  rw [List.map_congr_left h]

theorem total_zero (xs : List α) : total xs (fun _ => (0 : R)) = 0 := by
  induction xs <;> simp_all [AddCommMonoid.zero_add]

theorem total_add (xs : List α) (f g : α → R) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs with
  | nil => simp [AddCommMonoid.zero_add]
  | cons x xs ih => simp only [total_cons, ih]; grind

theorem scale (xs : List α) (c : R) (f : α → R) :
    total xs (fun x => c * f x) = c * total xs f := by
  induction xs with
  | nil => simp [Semiring.mul_zero]
  | cons x xs ih => simp only [total_cons, ih, Semiring.left_distrib]

theorem swap (xs : List α) (ys : List β) (f : α → β → R) :
    total xs (fun x => total ys (f x)) =
      total ys (fun y => total xs (fun x => f x y)) := by
  induction xs with
  | nil => simp [total_zero]
  | cons x xs ih =>
    simp only [total_cons, ih]
    exact (total_add ys (f x) (fun y => total xs (fun z => f z y))).symm

theorem pick (xs : List Nat) (nd : xs.Nodup) (i : Nat) (v : R) :
    total xs (fun j => if i = j then v else 0) = if i ∈ xs then v else 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hn := List.nodup_cons.mp nd
    rw [total_cons, ih hn.2]
    by_cases h : i = x
    · subst i
      simp [hn.1, AddCommMonoid.add_zero]
    · simp [h, AddCommMonoid.zero_add]

variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]

omit [Std.LawfulOrderLT R] in
theorem mono (xs : List α) {f g : α → R} (h : ∀ x ∈ xs, f x ≤ g x) :
    total xs f ≤ total xs g := by
  induction xs with
  | nil => exact Std.le_refl _
  | cons x xs ih =>
    rw [total_cons, total_cons]
    exact OrderedAdd.add_le_add (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

theorem pow_nonneg {x : R} (hx : 0 ≤ x) (n : Nat) : 0 ≤ x ^ n := by
  induction n with
  | zero => rw [Semiring.pow_zero]; exact OrderedRing.zero_le_one
  | succ n ih => rw [Semiring.pow_succ]; exact OrderedRing.mul_nonneg ih hx

theorem pow_mono {x y : R} (hx : 0 ≤ x) (h : x ≤ y) (n : Nat) : x ^ n ≤ y ^ n := by
  induction n with
  | zero => rw [Semiring.pow_zero, Semiring.pow_zero]; exact Std.le_refl _
  | succ n ih =>
    rw [Semiring.pow_succ, Semiring.pow_succ]
    exact Std.le_trans (OrderedRing.mul_le_mul_of_nonneg_right ih hx)
      (OrderedRing.mul_le_mul_of_nonneg_left h (pow_nonneg (Std.le_trans hx h) n))

end Shell.Finite
