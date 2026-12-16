import Shell.Finite

/-!
Finite first moments from a sequence of upper tail estimates (§5).
The intended values are y = exp W and b j = exp (B j). The proof works for
arbitrary scalar values y. It needs nonnegative weights and thresholds.
All sums count each occurrence in the input list, including repetitions.
-/
namespace Shell.Bins
open Lean.Grind Shell.Finite
attribute [local instance] Semiring.natCast

variable {R α : Type} [CommRing R] [LT R] [DecidableLT R]
variable (xs : List α) (w y : α → R)

/-- Weight of the strict upper tail. A tie belongs to the lower interval. -/
def tail (a : R) : R :=
  total xs (fun i => if a < y i then w i else 0)

/-- First moment over values at most a. -/
def truncated (a : R) : R :=
  total xs (fun i => if a < y i then 0 else y i * w i)

/-- First moment on (a, b]. -/
def bin (a b : R) : R :=
  total xs (fun i => if a < y i then (if b < y i then 0 else y i * w i) else 0)

variable [LE R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R]

theorem split_bin {a b : R} (hab : a ≤ b) :
    truncated xs w y b = truncated xs w y a + bin xs w y a b := by
  unfold truncated bin
  rw [← total_add]
  apply Finite.congr
  intro i _
  by_cases ha : a < y i
  · simp [ha, AddCommMonoid.zero_add]
  · have hb := Std.not_lt.mpr (Std.le_trans (Std.not_lt.mp ha) hab)
    simp [ha, hb, AddCommMonoid.add_zero]

theorem covered {b : R} (h : ∀ i ∈ xs, y i ≤ b) :
    truncated xs w y b = total xs (fun i => y i * w i) := by
  apply Finite.congr
  intro i hi
  simp [Std.not_lt.mpr (h i hi)]

variable [OrderedRing R]

theorem base_le (hw : ∀ i ∈ xs, 0 ≤ w i) {a : R} (ha : 0 ≤ a) :
    truncated xs w y a ≤ a * total xs w := by
  unfold truncated
  rw [← scale]
  apply Finite.mono
  intro i hi
  split
  · exact OrderedRing.mul_nonneg ha (hw i hi)
  · next h => exact OrderedRing.mul_le_mul_of_nonneg_right (Std.not_lt.mp h) (hw i hi)

theorem bin_le (hw : ∀ i ∈ xs, 0 ≤ w i) {a b : R} (hb : 0 ≤ b) :
    bin xs w y a b ≤ b * tail xs w y a := by
  unfold bin tail
  rw [← scale]
  apply Finite.mono
  intro i hi
  by_cases ha : a < y i
  · simp only [ha, ite_true]
    split
    · exact OrderedRing.mul_nonneg hb (hw i hi)
    · next h => exact OrderedRing.mul_le_mul_of_nonneg_right (Std.not_lt.mp h) (hw i hi)
  · simp [ha, Semiring.mul_zero, Std.le_refl]

/-- Exactly n steps from b 0 to b n. Only the first n tail bounds are used. -/
theorem truncated_le (hw : ∀ i ∈ xs, 0 ≤ w i) (b : Nat → R) (n : Nat) (budget : R)
    (hbase : 0 ≤ b 0) (hmono : ∀ j, j < n → b j ≤ b (j+1))
    (htail : ∀ j, j < n → b (j+1) * tail xs w y (b j) ≤ budget) :
    0 ≤ b n ∧ truncated xs w y (b n) ≤ b 0 * total xs w + (n : R) * budget := by
  induction n with
  | zero =>
    rw [Semiring.natCast_zero, Semiring.zero_mul, AddCommMonoid.add_zero]
    exact ⟨hbase, base_le xs w y hw hbase⟩
  | succ n ih =>
    obtain ⟨hn, htr⟩ := ih (fun j hj => hmono j (by omega)) (fun j hj => htail j (by omega))
    have hstep := hmono n (Nat.lt_succ_self n)
    have hnext := Std.le_trans hn hstep
    have hbin := Std.le_trans (bin_le xs w y hw hnext) (htail n (Nat.lt_succ_self n))
    refine ⟨hnext, ?_⟩
    rw [split_bin xs w y hstep, Semiring.natCast_succ, Semiring.right_distrib,
      Semiring.one_mul, ← AddCommMonoid.add_assoc]
    exact OrderedAdd.add_le_add htr hbin

/-- A covering top threshold turns the truncated estimate into a full first
moment bound. The statement includes n = 0 and equal adjacent thresholds. -/
theorem moment_le (hw : ∀ i ∈ xs, 0 ≤ w i) (b : Nat → R) (n : Nat) (budget : R)
    (hbase : 0 ≤ b 0) (hmono : ∀ j, j < n → b j ≤ b (j+1))
    (htop : ∀ i ∈ xs, y i ≤ b n)
    (htail : ∀ j, j < n → b (j+1) * tail xs w y (b j) ≤ budget) :
    total xs (fun i => y i * w i) ≤ b 0 * total xs w + (n : R) * budget := by
  rw [← covered xs w y htop]
  exact (truncated_le xs w y hw b n budget hbase hmono htail).2

end Shell.Bins
