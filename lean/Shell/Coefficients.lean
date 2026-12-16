import Shell.Finite
import Shell.Multiplicity

/-!
# Squared coefficient norm for a prime sum raised to a power (§3.4)

An ordered tuple contributes the product of its weights to the coefficient
indexed by its integer product. Cauchy's inequality within each fibre costs
at most v! by prime factorisation. Summing over any distinct indices uses
each tuple at most once. The weights may have either sign.
-/

namespace Shell.Coefficients
open Lean.Grind Shell.Finite
attribute [local instance] Semiring.natCast

/-- All ordered choices, allowing the same prime at different positions. -/
def tuples (ps : List Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | v + 1 => ps.flatMap fun p => (tuples ps v).map (List.cons p)

theorem mem_tuples {ps xs : List Nat} {v : Nat} :
    xs ∈ tuples ps v ↔ xs.length = v ∧ ∀ p ∈ xs, p ∈ ps := by
  induction v generalizing xs with
  | zero => cases xs <;> simp [tuples]
  | succ v ih =>
    rw [tuples, List.mem_flatMap]
    constructor
    · rintro ⟨p, hp, hm⟩
      obtain ⟨ys, hy, rfl⟩ := List.mem_map.mp hm
      obtain ⟨hlen, hys⟩ := ih.mp hy
      exact ⟨by rw [List.length_cons, hlen], List.forall_mem_cons.mpr ⟨hp, hys⟩⟩
    · rintro ⟨hlen, hall⟩
      cases xs with
      | nil => contradiction
      | cons p ys =>
        obtain ⟨hp, hys⟩ := List.forall_mem_cons.mp hall
        exact ⟨p, hp, List.mem_map.mpr ⟨ys, ih.mpr ⟨Nat.succ.inj hlen, hys⟩, rfl⟩⟩

theorem tuples_nodup {ps : List Nat} (hp : ps.Nodup) (v : Nat) :
    (tuples ps v).Nodup := by
  induction v with
  | zero => simp [tuples]
  | succ v ih =>
    rw [tuples, List.nodup_iff_pairwise_ne, List.pairwise_flatMap]
    constructor
    · intro p _
      rw [List.pairwise_map]
      exact List.Pairwise.imp (fun h heq => h (List.cons.inj heq).2)
        (List.nodup_iff_pairwise_ne.mp ih)
    · apply List.Pairwise.imp _ (List.nodup_iff_pairwise_ne.mp hp)
      intro p q hne xs hx ys hy
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
      exact fun heq => hne (List.cons.inj heq).1

/-- The fibre of the product map over n. -/
def fibre (ps : List Nat) (v n : Nat) : List (List Nat) :=
  (tuples ps v).filter fun xs => decide (xs.prod = n)

theorem fibre_length (ps : List Nat) (v n : Nat)
    (hp : ps.Nodup) (hprime : ∀ p ∈ ps, Factors.IsPrime p) :
    (fibre ps v n).length ≤ Multiplicity.factorial v := by
  unfold fibre
  apply Multiplicity.count_le (n := n) _ (List.Nodup.sublist List.filter_sublist (tuples_nodup hp v))
  · exact fun _ hx => (mem_tuples.mp (List.mem_filter.mp hx).1).1
  · intro xs hx p h
    exact hprime p ((mem_tuples.mp (List.mem_filter.mp hx).1).2 p h)
  · exact fun _ hx => decide_eq_true_iff.mp (List.mem_filter.mp hx).2

variable {R α β : Type} [CommRing R]

def tupleWeight (w : Nat → R) (xs : List Nat) : R := (xs.map w).prod

/-- Coefficient of n in the v-th power. -/
def coeff (ps : List Nat) (v : Nat) (w : Nat → R) (n : Nat) : R :=
  total (fibre ps v n) (tupleWeight w)

theorem total_map (xs : List α) (f : α → β) (g : β → R) :
    total (xs.map f) g = total xs (fun x => g (f x)) := by
  simp [total, List.map_map, Function.comp_def]

theorem total_append (xs ys : List α) (f : α → R) :
    total (xs ++ ys) f = total xs f + total ys f := by
  induction xs with
  | nil => simp [AddCommMonoid.zero_add]
  | cons x xs ih => simp [ih, Semiring.add_assoc]

theorem total_flatMap (xs : List α) (f : α → List β) (g : β → R) :
    total (xs.flatMap f) g = total xs (fun x => total (f x) g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, total_cons, ← ih, total_append]

theorem total_fibre (ps : List Nat) (v n : Nat) (f : List Nat → R) :
    total (fibre ps v n) f =
      total (tuples ps v) (fun xs => if xs.prod = n then f xs else 0) := by
  unfold fibre
  induction tuples ps v with
  | nil => rfl
  | cons xs ts ih =>
    by_cases h : xs.prod = n <;> simp [h, ih, AddCommMonoid.zero_add]

/-- Regroup the ordered tuples by product against an arbitrary test function. -/
theorem sum_coeff (ps ns : List Nat) (v : Nat) (w a : Nat → R)
    (hn : ns.Nodup) (cover : ∀ xs ∈ tuples ps v, xs.prod ∈ ns) :
    total ns (fun n => coeff ps v w n * a n) =
      total (tuples ps v) (fun xs => tupleWeight w xs * a xs.prod) := by
  let f := fun n (xs : List Nat) =>
    if xs.prod = n then tupleWeight w xs * a xs.prod else 0
  calc
    _ = total ns (fun n => total (tuples ps v) (f n)) := by
      apply Finite.congr
      intro n _
      rw [coeff, total_fibre, CommSemiring.mul_comm, ← scale]
      apply Finite.congr
      intro xs _
      by_cases h : xs.prod = n
      · simp [f, h, CommSemiring.mul_comm]
      · simp [f, h, Semiring.mul_zero]
    _ = total (tuples ps v) (fun xs => total ns (fun n => f n xs)) :=
      swap ns (tuples ps v) f
    _ = _ := by
      apply Finite.congr
      intro xs hx
      unfold f
      rw [pick ns hn, ite_eq_left (cover xs hx)]

/-- Expansion before grouping by product. -/
theorem total_tuples (ps : List Nat) (v : Nat) (w : Nat → R) :
    total (tuples ps v) (tupleWeight w) = (total ps w) ^ v := by
  induction v with
  | zero => simp [tuples, tupleWeight, Semiring.pow_zero, Semiring.add_zero]
  | succ v ih =>
    rw [tuples, total_flatMap, Semiring.pow_succ, ← scale]
    apply Finite.congr
    intro p _
    rw [total_map, CommSemiring.mul_comm, ← ih, ← scale]
    apply Finite.congr
    intro ys _
    simp [tupleWeight]

theorem tupleWeight_sq (w : Nat → R) (xs : List Nat) :
    tupleWeight w xs ^ 2 = tupleWeight (fun p => w p ^ 2) xs := by
  induction xs with
  | nil => simp [tupleWeight, Semiring.pow_succ, Semiring.pow_zero, Semiring.one_mul]
  | cons x xs ih =>
    unfold tupleWeight at *
    rw [List.map_cons, List.prod_cons, CommSemiring.mul_pow, ih, List.map_cons, List.prod_cons]

theorem total_const (xs : List α) (x : R) :
    total xs (fun _ => x) = (xs.length : R) * x := by
  induction xs with
  | nil => rw [total_nil, List.length_nil, Semiring.natCast_zero, Semiring.zero_mul]
  | cons _ xs ih =>
    rw [total_cons, ih, List.length_cons, Semiring.natCast_succ, Semiring.right_distrib,
      Semiring.one_mul, Semiring.add_comm]

variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]

/-- The cross terms in the inductive Cauchy bound, from (x - y)² ≥ 0. -/
private theorem cross (xs : List α) (f : α → R) (x : R) :
    x * total xs f + x * total xs f ≤
      (xs.length : R) * x ^ 2 + total xs (fun y => f y ^ 2) := by
  rw [← scale, ← total_const, ← total_add, ← total_add]
  apply Finite.mono
  intro y _
  have hs : 0 ≤ (x - f y) ^ 2 := OrderedRing.sq_nonneg
  grind

/-- Cauchy's inequality for a finite sum, without division. -/
theorem cauchy (xs : List α) (f : α → R) :
    total xs f ^ 2 ≤ (xs.length : R) * total xs (fun y => f y ^ 2) := by
  induction xs with
  | nil => rw [total_nil, List.length_nil, Semiring.natCast_zero, Semiring.zero_mul]; grind
  | cons x xs ih =>
    rw [total_cons, total_cons, List.length_cons, Semiring.natCast_succ]
    have h := cross xs f (f x)
    grind

private theorem cast_mono {a b : Nat} (h : a ≤ b) : (a : R) ≤ b := by
  have hz : (0 : R) ≤ ((b - a : Nat) : R) := OrderedRing.natCast_nonneg
  have hc := OrderedAdd.add_le_add (Std.le_refl (a : R)) hz
  rw [Semiring.add_zero, ← Semiring.natCast_add, Nat.add_sub_of_le h] at hc
  exact hc

/-- The contribution of one product integer. -/
theorem coeff_sq_le (ps : List Nat) (v : Nat) (w : Nat → R) (n : Nat)
    (hp : ps.Nodup) (hprime : ∀ p ∈ ps, Factors.IsPrime p) :
    coeff ps v w n ^ 2 ≤ (Multiplicity.factorial v : R) *
      total (fibre ps v n) (fun xs => tupleWeight w xs ^ 2) := by
  apply Std.le_trans (cauchy (fibre ps v n) (tupleWeight w))
  apply OrderedRing.mul_le_mul_of_nonneg_right (cast_mono (fibre_length ps v n hp hprime))
  rw [← total_zero (R := R) (fibre ps v n)]
  exact Finite.mono _ (fun _ _ => OrderedRing.sq_nonneg)

/-- The squared coefficient norm on any list of distinct product indices. -/
theorem norm_le (ps ns : List Nat) (v : Nat) (w : Nat → R)
    (hp : ps.Nodup) (hprime : ∀ p ∈ ps, Factors.IsPrime p) (hn : ns.Nodup) :
    total ns (fun n => coeff ps v w n ^ 2) ≤
      (Multiplicity.factorial v : R) * (total ps (fun p => w p ^ 2)) ^ v := by
  have h := Finite.mono ns (fun n _ => coeff_sq_le ps v w n hp hprime)
  rw [scale] at h
  apply Std.le_trans h
  apply OrderedRing.mul_le_mul_of_nonneg_left _ OrderedRing.natCast_nonneg
  simp only [total_fibre]
  rw [swap ns (tuples ps v) (fun n xs => if xs.prod = n then tupleWeight w xs ^ 2 else 0),
    ← total_tuples]
  apply Finite.mono
  intro xs _
  rw [pick ns hn, ← tupleWeight_sq]
  split
  · exact Std.le_refl _
  · exact OrderedRing.sq_nonneg

end Shell.Coefficients
