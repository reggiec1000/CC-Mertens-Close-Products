import Shell.Examples
import Shell.Finite

/-!
# The finite Rankin bound (§3.3)

Enlarge the family of distinct products to the list obtained by letting
each allowed factor occur independently from zero to ℓ times. Repetitions
in this larger list are harmless because the weights are nonnegative.
The finite geometric sums are bounded directly by their Euler factors.
-/
namespace Shell.Rankin
open Lean.Grind Shell.Finite

/-- Append the multiples of p, then p², up to p^ℓ. -/
def layers (p : Nat) (ys : List Nat) : Nat → List Nat
  | 0 => ys
  | n+1 => ys ++ (layers p ys n).map (p * ·)

def box (ℓ : Nat) : List Nat → List Nat
  | [] => [1]
  | p :: ps => layers p (box ℓ ps) ℓ

theorem in_layers {p n i ℓ : Nat} {ys : List Nat} (hi : i ≤ ℓ) (hn : n ∈ ys) :
    p^i * n ∈ layers p ys ℓ := by
  induction ℓ generalizing i with
  | zero =>
    have : i = 0 := by omega
    simp [this, layers, hn]
  | succ ℓ ih =>
    rw [layers, List.mem_append]
    cases i with
    | zero => exact Or.inl (by simpa using hn)
    | succ i =>
      exact Or.inr (List.mem_map.mpr ⟨p^i*n, ih (by omega),
        by rw [Nat.pow_succ, Nat.mul_comm (p^i) p, Nat.mul_assoc]⟩)

/-- Split off all occurrences of one allowed factor. -/
theorem split_factor {p : Nat} {ps xs : List Nat} (h : xs ⊆ p :: ps) :
    ∃ i ys, i ≤ xs.length ∧ ys.length ≤ xs.length ∧ ys ⊆ ps ∧ xs.prod = p^i * ys.prod := by
  induction xs with
  | nil => exact ⟨0, [], by simp⟩
  | cons x xs ih =>
    obtain ⟨i, ys, hi, hy, hsub, hprod⟩ := ih (fun _ hx => h (List.mem_cons_of_mem _ hx))
    rcases List.mem_cons.mp (h List.mem_cons_self) with rfl | hx
    · exact ⟨i+1, ys, by simp [hi], by simp; omega, hsub,
        by rw [List.prod_cons, hprod, Nat.pow_succ, Nat.mul_comm (x^i) x, Nat.mul_assoc]⟩
    · exact ⟨i, x :: ys, by simp; omega, by simp [hy],
        List.cons_subset.mpr ⟨hx, hsub⟩,
        by rw [List.prod_cons, List.prod_cons, hprod, Nat.mul_left_comm]⟩

theorem in_box {ps xs : List Nat} {ℓ : Nat} (hlen : xs.length ≤ ℓ) (hs : xs ⊆ ps) :
    xs.prod ∈ box ℓ ps := by
  induction ps generalizing xs with
  | nil =>
    cases xs with
    | nil => simp [box]
    | cons x xs => exact False.elim (by simpa using hs List.mem_cons_self)
  | cons p ps ih =>
    obtain ⟨i, ys, hi, hy, hsub, hprod⟩ := split_factor hs
    rw [box, hprod]
    exact in_layers (Nat.le_trans hi hlen) (ih (Nat.le_trans hy hlen) hsub)

variable {R : Type} [Field R]
attribute [local instance] Semiring.natCast

def euler (ps : List Nat) (w : Nat → R) : R :=
  (ps.map fun p => (1-w p)⁻¹).prod

theorem total_append (xs ys : List Nat) (w : Nat → R) :
    total (xs ++ ys) w = total xs w + total ys w := by
  induction xs with
  | nil => simp [AddCommMonoid.zero_add]
  | cons x xs ih => simp only [List.cons_append, total_cons, ih, AddCommMonoid.add_assoc]

theorem total_multiples (p : Nat) (ys : List Nat) (w : Nat → R)
    (hm : ∀ a b, w (a*b) = w a * w b) :
    total (ys.map (p * ·)) w = w p * total ys w := by
  induction ys with
  | nil => simp [Semiring.mul_zero]
  | cons y ys ih => simp only [List.map_cons, total_cons, hm, ih, Semiring.left_distrib]

theorem total_ones (xs : List Nat) :
    total xs (fun _ => (1 : R)) = (xs.length : R) := by
  induction xs with
  | nil => simp [Semiring.natCast_zero]
  | cons x xs ih =>
    rw [total_cons, ih, List.length_cons, Semiring.natCast_succ, AddCommMonoid.add_comm]

variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]
variable {w : Nat → R}

theorem layers_nonneg {p : Nat} {ys : List Nat} (ℓ : Nat)
    (hm : ∀ a b, w (a*b) = w a * w b) (hp : 0 ≤ w p)
    (hy : ∀ y ∈ ys, 0 ≤ w y) :
    ∀ n ∈ layers p ys ℓ, 0 ≤ w n := by
  induction ℓ with
  | zero => exact hy
  | succ ℓ ih =>
    intro n hn
    rcases List.mem_append.mp hn with h | h
    · exact hy n h
    · obtain ⟨m, hmem, rfl⟩ := List.mem_map.mp h
      rw [hm]
      exact OrderedRing.mul_nonneg hp (ih m hmem)

theorem box_nonneg {ps : List Nat} (ℓ : Nat)
    (h1 : w 1 = 1) (hm : ∀ a b, w (a*b) = w a * w b)
    (hw : ∀ p ∈ ps, 0 ≤ w p ∧ w p < 1) :
    ∀ n ∈ box ℓ ps, 0 ≤ w n := by
  induction ps with
  | nil =>
    intro n hn
    have : n = 1 := by simpa [box] using hn
    rw [this, h1]
    exact OrderedRing.zero_le_one
  | cons p ps ih =>
    obtain ⟨hp, hr⟩ := List.forall_mem_cons.mp hw
    exact layers_nonneg ℓ hm hp.1 (ih hr)

/-- The recurrence for a finite geometric sum is bounded by the fixed
point B/(1-w p). No convergence statement is needed. -/
theorem layers_le {p : Nat} {ys : List Nat} {B : R} (ℓ : Nat)
    (hm : ∀ a b, w (a*b) = w a * w b) (hp : 0 ≤ w p ∧ w p < 1)
    (hB : 0 ≤ B) (hy : total ys w ≤ B) :
    total (layers p ys ℓ) w ≤ (1-w p)⁻¹ * B := by
  have hinv := Field.mul_inv_cancel (show 1-w p ≠ 0 by grind)
  have hsign : 0 ≤ (1-w p)⁻¹ := by
    apply Std.not_lt.mp
    intro h
    have := OrderedRing.mul_lt_mul_of_pos_left h (show 0 < 1-w p by grind)
    grind
  have hfix : B + w p * ((1-w p)⁻¹ * B) = (1-w p)⁻¹ * B := by
    have := congrArg (fun x => x * B) hinv
    grind
  induction ℓ with
  | zero =>
    rw [layers]
    have := OrderedRing.mul_nonneg hp.1 (OrderedRing.mul_nonneg hsign hB)
    grind
  | succ ℓ ih =>
    rw [layers, total_append, total_multiples _ _ _ hm]
    have hs := OrderedRing.mul_le_mul_of_nonneg_left ih hp.1
    exact Std.le_trans (OrderedAdd.add_le_add hy hs) (Std.le_of_eq hfix)

theorem box_le {ps : List Nat} (ℓ : Nat)
    (h1 : w 1 = 1) (hm : ∀ a b, w (a*b) = w a * w b)
    (hw : ∀ p ∈ ps, 0 ≤ w p ∧ w p < 1) :
    total (box ℓ ps) w ≤ euler ps w := by
  induction ps with
  | nil =>
    simp only [box, total_cons, total_nil, AddCommMonoid.add_zero, h1,
      euler, List.map_nil, List.prod_nil]
    exact Std.le_refl _
  | cons p ps ih =>
    obtain ⟨hp, hr⟩ := List.forall_mem_cons.mp hw
    have hpos := Finite.mono (f := fun _ => 0) (box ℓ ps) (box_nonneg ℓ h1 hm hr)
    rw [total_zero] at hpos
    rw [box, euler, List.map_cons, List.prod_cons]
    exact layers_le ℓ hm hp (Std.le_trans hpos (ih hr)) (ih hr)

omit [Std.LawfulOrderLT R] in
theorem term_le {ys : List Nat} {n : Nat}
    (h : n ∈ ys) (hy : ∀ y ∈ ys, 0 ≤ w y) :
    w n ≤ total ys (fun y => if y = n then w y else 0) := by
  induction ys with
  | nil => simp at h
  | cons x ys ih =>
    obtain ⟨hx, hr⟩ := List.forall_mem_cons.mp hy
    rw [total_cons]
    by_cases he : x = n
    · have hz : total ys (fun _ => (0 : R)) ≤
          total ys (fun y => if y = n then w y else 0) := by
        apply Finite.mono
        intro y hy'
        split
        · exact hr y hy'
        · exact Std.le_refl _
      rw [total_zero] at hz
      rw [ite_eq_left he, he]
      have hsum := OrderedAdd.add_le_add (Std.le_refl (w n)) hz
      rwa [AddCommMonoid.add_zero] at hsum
    · rw [ite_eq_right he, AddCommMonoid.zero_add]
      exact ih ((List.mem_cons.mp h).resolve_left (Ne.symm he)) hr

omit [Std.LawfulOrderLT R] in
/-- The list on the left contains distinct integers. The list on the
right may overcount them, as happens when enumerating factorizations. -/
theorem subset_le {xs ys : List Nat} (hn : xs.Nodup) (hs : xs ⊆ ys)
    (hy : ∀ y ∈ ys, 0 ≤ w y) : total xs w ≤ total ys w := by
  calc
    total xs w ≤ total xs (fun x => total ys (fun y => if y = x then w y else 0)) :=
      Finite.mono xs (fun _ hx => term_le (hs hx) hy)
    _ = total ys (fun y => total xs (fun x => if y = x then w y else 0)) :=
      swap xs ys (fun x y => if y = x then w y else 0)
    _ ≤ total ys w := by
      apply Finite.mono
      intro y hmem
      rw [pick xs hn]
      split
      · exact Std.le_refl _
      · exact hy y hmem

/-- A finite Rankin estimate for *any* list of distinct integers
represented as products of at most ℓ allowed factors. In the draft
w(n) = n^(-(1-k)) and U is the (1-k)-th power of the size cutoff. -/
theorem count_le (xs ps : List Nat) (ℓ : Nat) (w : Nat → R) (U : R)
    (hn : xs.Nodup)
    (hs : ∀ n ∈ xs, ∃ factors : List Nat,
      factors.length ≤ ℓ ∧ factors ⊆ ps ∧ factors.prod = n)
    (h1 : w 1 = 1) (hm : ∀ a b, w (a*b) = w a * w b)
    (hw : ∀ p ∈ ps, 0 ≤ w p ∧ w p < 1)
    (hu : 0 ≤ U) (hmajor : ∀ n ∈ xs, 1 ≤ U * w n) :
    (xs.length : R) ≤ U * euler ps w := by
  have hsub : xs ⊆ box ℓ ps := by
    intro n h
    obtain ⟨ys, hlen, hs', rfl⟩ := hs n h
    exact in_box hlen hs'
  have hsum := Std.le_trans (subset_le hn hsub (box_nonneg ℓ h1 hm hw)) (box_le ℓ h1 hm hw)
  have hcount := Finite.mono (f := fun _ => 1) (g := fun n => U*w n) xs hmajor
  rw [total_ones, scale] at hcount
  exact Std.le_trans hcount (OrderedRing.mul_le_mul_of_nonneg_left hsum hu)

/-- Specialization to the executable set of distinct band products,
including repetitions within a tuple and the empty product. -/
theorem products_le (P ℓ : Nat) (w : Nat → R) (U : R)
    (h1 : w 1 = 1) (hm : ∀ a b, w (a*b) = w a * w b)
    (hw : ∀ p ∈ Examples.primes P, 0 ≤ w p ∧ w p < 1)
    (hu : 0 ≤ U) (hmajor : ∀ n ∈ Examples.products P ℓ, 1 ≤ U * w n) :
    ((Examples.products P ℓ).length : R) ≤ U * euler (Examples.primes P) w := by
  apply count_le _ _ ℓ w U (Examples.products_nodup P ℓ) _ h1 hm hw hu hmajor
  intro n hn
  obtain ⟨xs, hlen, hprod, hp, hb⟩ := (Examples.products_iff P ℓ n).mp hn
  exact ⟨xs, Nat.le_of_eq hlen, fun p h =>
    Examples.mem_primes.mpr ⟨hp p h, hb p h⟩, hprod⟩

/-- The moduli above a conductor f in (3.3). -/
def above (P ℓ f : Nat) : List Nat :=
  (Examples.products P ℓ).filter fun d => decide (f ∣ d)

theorem mem_above {P ℓ f d : Nat} :
    d ∈ above P ℓ f ↔ d ∈ Examples.products P ℓ ∧ f ∣ d := by
  simp only [above, List.mem_filter, decide_eq_true_iff]

/-- Distinct moduli give distinct complementary factors d/f. -/
theorem quotients_nodup (P ℓ f : Nat) : ((above P ℓ f).map (· / f)).Nodup := by
  have hn : (above P ℓ f).Nodup :=
    List.Nodup.sublist List.filter_sublist (Examples.products_nodup P ℓ)
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
  apply List.Pairwise.imp_of_mem _ (List.nodup_iff_pairwise_ne.mp hn)
  intro x y hx hy hne heq
  apply hne
  exact (Nat.div_mul_cancel (mem_above.mp hx).2).symm.trans
    ((congrArg (· * f) heq).trans (Nat.div_mul_cancel (mem_above.mp hy).2))

/-- Count d by applying the Rankin majorant to d/f. The bound U in this
version corresponds to (Q/f)^(1-k), recovering the conductor dependence. -/
theorem above_le (P ℓ f : Nat) (w : Nat → R) (U : R)
    (h1 : w 1 = 1) (hm : ∀ a b, w (a*b) = w a * w b)
    (hw : ∀ p ∈ Examples.primes P, 0 ≤ w p ∧ w p < 1)
    (hu : 0 ≤ U) (hmajor : ∀ d ∈ above P ℓ f, 1 ≤ U * w (d/f)) :
    ((above P ℓ f).length : R) ≤ U * euler (Examples.primes P) w := by
  rw [← List.length_map (· / f)]
  refine count_le _ _ ℓ w U (quotients_nodup P ℓ f) ?_ h1 hm hw hu ?_
  · intro n hn
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hn
    obtain ⟨hd', hdvd⟩ := mem_above.mp hd
    obtain ⟨xs, hlen, hprod, hp, hb⟩ := (Examples.products_iff P ℓ d).mp hd'
    obtain ⟨ys, zs, hy, _, hsize, hys, _⟩ :=
      Factors.split xs hp hb (hprod.trans (Nat.div_mul_cancel hdvd).symm)
    exact ⟨ys, by omega, fun p h => Examples.mem_primes.mpr (hys p h), hy⟩
  · intro n hn
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hn
    exact hmajor d hd

/-- Weighted form of (3.3). Substitute the pointwise upper bound C on
the reciprocal totient and an upper bound on the Euler product. -/
theorem above_sum_le (P ℓ f : Nat) (w mass : Nat → R) (U C : R)
    (h1 : w 1 = 1) (hm : ∀ a b, w (a*b) = w a * w b)
    (hw : ∀ p ∈ Examples.primes P, 0 ≤ w p ∧ w p < 1)
    (hu : 0 ≤ U) (hmajor : ∀ d ∈ above P ℓ f, 1 ≤ U * w (d/f))
    (hc : 0 ≤ C) (hbound : ∀ d ∈ above P ℓ f, mass d ≤ C) :
    total (above P ℓ f) mass ≤ C * (U * euler (Examples.primes P) w) := by
  have hcount := above_le P ℓ f w U h1 hm hw hu hmajor
  have hsum : total (above P ℓ f) mass ≤ total (above P ℓ f) (fun _ => C * 1) := by
    rw [Semiring.mul_one]
    exact Finite.mono _ hbound
  rw [scale, total_ones] at hsum
  exact Std.le_trans hsum (OrderedRing.mul_le_mul_of_nonneg_left hcount hc)

end Shell.Rankin
