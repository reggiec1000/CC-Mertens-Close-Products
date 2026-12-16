import Shell.Ordered
import Shell.Coefficients

/-!
# Aggregating the close pairs (§3.2)

The first product is an ordered tuple. A Boolean mask records which positions
cancel with the smaller product. The remaining positions still form an ordered
tuple when the congruence count is made. The second product is recovered as
an integer and only then expanded to all its orderings.
-/

namespace Shell.Aggregate
open Shell.Examples Shell.Multiplicity

/-- List every ordered tuple of band primes, allowing repeated entries. -/
abbrev tuples (P u : Nat) := Coefficients.tuples (primes P) u

theorem primes_nodup (P : Nat) : (primes P).Nodup :=
  List.Nodup.sublist List.filter_sublist List.nodup_range

theorem length_tuples (P u : Nat) : (tuples P u).length = (primes P).length ^ u := by
  induction u with
  | zero => rfl
  | succ u ih =>
    change (Coefficients.tuples (primes P) (u+1)).length = _
    rw [Coefficients.tuples, List.length_flatMap, Nat.pow_succ']
    unfold tuples at ih
    simp only [List.length_map, ih]
    change ((primes P).map (Function.const Nat ((primes P).length ^ u))).sum = _
    rw [List.map_const, List.sum_replicate_nat]

theorem mem_tuples {P u : Nat} {xs : List Nat} :
    xs ∈ tuples P u ↔ xs.length = u ∧ ∀ p ∈ xs, p ∈ primes P :=
  Coefficients.mem_tuples

/-- Stronger than membership in a product set, this retains the given ordering. -/
theorem band_of_tuple {P r : Nat} {xs : List Nat} (hx : xs ∈ tuples P r) :
    Bridge.BandProduct P r xs.prod := by
  obtain ⟨hl, hmem⟩ := mem_tuples.mp hx
  exact ⟨xs, hl, rfl, fun p hp => (mem_primes.mp (hmem p hp)).1,
    fun p hp => (mem_primes.mp (hmem p hp)).2⟩

theorem tuple_pos {P r : Nat} {xs : List Nat} (hx : xs ∈ tuples P r) : 0 < xs.prod := by
  have hmem := (mem_tuples.mp hx).2
  clear hx
  induction xs with
  | nil => exact Nat.zero_lt_one
  | cons p xs ih =>
    obtain ⟨hp, hy⟩ := List.forall_mem_cons.mp hmem
    exact Nat.mul_pos (Nat.lt_trans Nat.zero_lt_one (mem_primes.mp hp).1.1) (ih hy)

/-- A true bit selects a cancelled position of the first tuple. -/
def masks : Nat → List (List Bool)
  | 0 => [[]]
  | r + 1 => (masks r).map (true :: ·) ++ (masks r).map (false :: ·)

theorem length_masks (r : Nat) : (masks r).length = 2 ^ r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [masks, List.length_append, List.length_map, List.length_map, ih, Nat.pow_succ,
      Nat.mul_two]

theorem slots {w : List Bool} {r : Nat} (hw : w ∈ masks r) :
    w.count true + w.count false = r := by
  induction r generalizing w with
  | zero =>
    have : w = [] := List.mem_singleton.mp hw
    subst w
    rfl
  | succ r ih =>
    rw [masks, List.mem_append] at hw
    rcases hw with h | h <;> obtain ⟨w, hw, rfl⟩ := List.mem_map.mp h <;>
      have := ih hw <;> simp <;> omega

/-- Interleave a cancelled and a surviving tuple in the prescribed positions. -/
def merge : List Bool → List Nat → List Nat → List Nat
  | true :: w, p :: ys, zs => p :: merge w ys zs
  | false :: w, ys, p :: zs => p :: merge w ys zs
  | _, _, _ => []

/-- Split any factorization of the product while retaining enough information
to recover the entire original tuple in order. -/
theorem encode {P g b : Nat} (xs : List Nat) (hx : ∀ p ∈ xs, p ∈ primes P)
    (heq : xs.prod = g * b) :
    ∃ w ∈ masks xs.length, ∃ ys ∈ tuples P (w.count true),
      ∃ zs ∈ tuples P (w.count false), merge w ys zs = xs ∧ ys.prod = g ∧ zs.prod = b := by
  induction xs generalizing g b with
  | nil =>
    exact ⟨[], List.mem_cons_self, [], List.mem_cons_self, [], List.mem_cons_self, rfl,
      (Nat.eq_one_of_mul_eq_one_right heq.symm).symm,
      (Nat.eq_one_of_mul_eq_one_left heq.symm).symm⟩
  | cons p xs ih =>
    obtain ⟨hp, ht⟩ := List.forall_mem_cons.mp hx
    have hprime := (mem_primes.mp hp).1
    have hpos := Nat.lt_trans Nat.zero_lt_one hprime.1
    rw [List.prod_cons] at heq
    have hd : p ∣ g * b := ⟨xs.prod, heq.symm⟩
    rcases hprime.2 g b hd with ⟨g', rfl⟩ | ⟨b', rfl⟩
    · rw [Nat.mul_assoc] at heq
      obtain ⟨w, hw, ys, hy, zs, hz, hm, hg, hb⟩ :=
        ih ht (Nat.mul_left_cancel hpos heq)
      refine ⟨true :: w, ?_, p :: ys, ?_, zs, ?_, ?_, ?_, hb⟩
      · rw [List.length_cons, masks]
        exact List.mem_append_left _ (List.mem_map.mpr ⟨w, hw, rfl⟩)
      · exact mem_tuples.mpr ⟨by simp [(mem_tuples.mp hy).1],
          List.forall_mem_cons.mpr ⟨hp, (mem_tuples.mp hy).2⟩⟩
      · simpa [List.count_cons] using hz
      · rw [merge, hm]
      · rw [List.prod_cons, hg]
    · rw [Nat.mul_left_comm g p] at heq
      obtain ⟨w, hw, ys, hy, zs, hz, hm, hg, hb⟩ :=
        ih ht (Nat.mul_left_cancel hpos heq)
      refine ⟨false :: w, ?_, ys, ?_, p :: zs, ?_, ?_, hg, ?_⟩
      · rw [List.length_cons, masks]
        exact List.mem_append_right _ (List.mem_map.mpr ⟨w, hw, rfl⟩)
      · simpa [List.count_cons] using hy
      · exact mem_tuples.mpr ⟨by simp [(mem_tuples.mp hz).1],
          List.forall_mem_cons.mpr ⟨hp, (mem_tuples.mp hz).2⟩⟩
      · rw [merge, hm]
      · rw [List.prod_cons, hb]

/-- A surviving ordered tuple in the required reduced residue class. -/
def reduced (P u d h : Nat) : List (List Nat) :=
  (tuples P u).filter fun zs => decide (Nat.gcd h d = 1 ∧ zs.prod % d = h % d)

/-- Sum of the ordered progression counts, before applying character orthogonality.
Only positive shifts are needed since the larger product comes first. -/
def progressions (P ℓ D u : Nat) : Nat :=
  ((List.range' 1 D).map fun h =>
    ((products P ℓ).map fun d => (reduced P u d h).length).sum).sum

/-- The integer counterpart of the bound required uniformly in j. -/
def Budget (P r ℓ D B : Nat) : Prop :=
  ∀ j u : Nat, j + u = r → P^j ≤ 2^j * D → ℓ ≤ u →
    (primes P).length^j * progressions P ℓ D u ≤ B

/-- Restrict the masks before summing, to avoid asking for estimates at
irrelevant lengths. The first test follows from g ≤ D. -/
def admissible (P r ℓ D : Nat) : List (List Bool) :=
  (masks r).filter fun w => decide
    (P^(w.count true) ≤ 2^(w.count true) * D ∧ ℓ ≤ w.count false)

/-- A mask and the cancelled prime list are fixed. Each surviving tuple and
shift produce a single candidate smaller integer, independently of d. -/
def block (P ℓ D : Nat) (w : List Bool) (ys : List Nat) : List (List Nat × Nat) :=
  (List.range' 1 D).flatMap fun h =>
    (products P ℓ).flatMap fun d =>
      (reduced P (w.count false) d h).map fun zs =>
        (merge w ys zs, ys.prod * (zs.prod - h))

def candidates (P r ℓ D : Nat) : List (List Nat × Nat) :=
  (admissible P r ℓ D).flatMap fun w =>
    (tuples P (w.count true)).flatMap (block P ℓ D w)

/-- The exact mask sum. Every mask with j true bits costs the number of
ordered cancelled tuples times the progression sum at the remaining length. -/
def maskSum (P r ℓ D : Nat) : Nat :=
  ((admissible P r ℓ D).map fun w =>
    (primes P).length^(w.count true) * progressions P ℓ D (w.count false)).sum

theorem block_length (P ℓ D : Nat) (w : List Bool) (ys : List Nat) :
    (block P ℓ D w ys).length = progressions P ℓ D (w.count false) := by
  simp [block, progressions, List.length_flatMap]

theorem candidates_length (P r ℓ D : Nat) :
    (candidates P r ℓ D).length = maskSum P r ℓ D := by
  unfold candidates maskSum
  rw [List.length_flatMap]
  apply congrArg List.sum
  apply List.map_congr_left
  intro w _
  rw [List.length_flatMap]
  simp only [block_length]
  change ((tuples P (w.count true)).map
    (Function.const (List Nat) (progressions P ℓ D (w.count false)))).sum = _
  rw [List.map_const, List.sum_replicate_nat, length_tuples]

theorem maskSum_le {P r ℓ D B : Nat} (budget : Budget P r ℓ D B) :
    maskSum P r ℓ D ≤ 2^r * B := by
  have hcount : (admissible P r ℓ D).length ≤ 2^r :=
    Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq (length_masks r))
  apply Nat.le_trans _ (Nat.mul_le_mul_right B hcount)
  unfold maskSum
  generalize hx : admissible P r ℓ D = ws
  have hmem : ∀ w ∈ ws, w ∈ admissible P r ℓ D := by rw [hx]; exact fun _ h => h
  clear hx hcount
  induction ws with
  | nil => simp
  | cons w ws ih =>
    obtain ⟨hw, ht⟩ := List.forall_mem_cons.mp hmem
    obtain ⟨hm, hd⟩ := List.mem_filter.mp hw
    obtain ⟨hj, hu⟩ := decide_eq_true_iff.mp hd
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact Nat.add_le_add (ih ht) (budget _ _ (slots hm) hj hu)

/-- A smaller integer need only be a product of r band primes, regardless of
how many different choices of the second ordered tuple it represents. -/
def Mixed (P r D : Nat) (x : List Nat × Nat) : Prop :=
  x.1 ∈ tuples P r ∧ 0 < x.2 ∧ x.2 < x.1.prod ∧ x.1.prod - x.2 ≤ D ∧
    Bridge.BandProduct P r x.2

theorem mem_candidates {P r ℓ D : Nat} (hp : 1 < P) (room : 2^r * D * P^ℓ ≤ P^r)
    {x : List Nat × Nat} (hx : Mixed P r D x) : x ∈ candidates P r ℓ D := by
  obtain ⟨xs, m⟩ := x
  obtain ⟨hxs, hm, hlt, hgap, hband⟩ := hx
  have red := ClosePairs.reduce hm hlt hgap
  obtain ⟨hlen, hxpr⟩ := mem_tuples.mp hxs
  obtain ⟨w, hw, ys, hy, zs, hz, hmerge, hg, hb⟩ := encode xs hxpr red.left
  rw [hlen] at hw
  have hj : P^(w.count true) ≤ 2^(w.count true) * D := by
    obtain ⟨hyl, hyp⟩ := mem_tuples.mp hy
    have hlo := (Divisors.prodBounds (P := P) ys
      (fun p h => (mem_primes.mp (hyp p h)).2)).2
    rw [hyl, hg] at hlo
    exact Nat.le_trans hlo (Nat.mul_le_mul_left _ red.g_le)
  have hu : ℓ ≤ w.count false := by
    obtain ⟨hzl, hzp⟩ := mem_tuples.mp hz
    rw [← hzl]
    apply Factors.lengthLower zs hp (fun p h => (mem_primes.mp (hzp p h)).2)
    rw [hb]
    exact Nat.le_trans (Bridge.surviving_size red hband room) (Nat.le_of_lt red.lt)
  have ha : w ∈ admissible P r ℓ D :=
    List.mem_filter.mpr ⟨hw, decide_eq_true ⟨hj, hu⟩⟩
  obtain ⟨d, hd, _, _, _, hc, he⟩ := Bridge.witness red hband hp room (Nat.le_refl _)
  let h := xs.prod / Nat.gcd xs.prod m - m / Nat.gcd xs.prod m
  have hpos : 0 < h := red.h_pos
  have hle : h ≤ D := red.h_le
  have hrange : h ∈ List.range' 1 D :=
    List.mem_range'.mpr ⟨h - 1, by omega, by rw [Nat.one_mul]; omega⟩
  have hr : zs ∈ reduced P (w.count false) d h :=
    List.mem_filter.mpr ⟨hz, decide_eq_true ⟨hc, by rw [hb]; exact he⟩⟩
  refine List.mem_flatMap.mpr ⟨w, ha, List.mem_flatMap.mpr ⟨ys, hy, ?_⟩⟩
  refine List.mem_flatMap.mpr ⟨h, hrange, List.mem_flatMap.mpr
    ⟨d, (products_iff P ℓ d).mpr hd, List.mem_map.mpr ⟨zs, hr, ?_⟩⟩⟩
  rw [hmerge, hg, hb]
  exact congrArg (fun n => (xs, n))
    ((congrArg (Nat.gcd xs.prod m * ·) red.recover.symm).trans red.right.symm)

/-- Sum over all first tuples and distinct smaller integers, with one term
per allowed cancellation mask and no charge for a complementary factor. -/
theorem mixed_sum {P r ℓ D : Nat} (hp : 1 < P) (room : 2^r * D * P^ℓ ≤ P^r)
    (pairs : List (List Nat × Nat)) (nd : pairs.Nodup)
    (close : ∀ x ∈ pairs, Mixed P r D x) :
    pairs.length ≤ maskSum P r ℓ D := by
  rw [← candidates_length]
  exact nd.length_le_of_subset (fun x hx => mem_candidates hp room (close x hx))

theorem mixed_count {P r ℓ D B : Nat} (hp : 1 < P) (room : 2^r * D * P^ℓ ≤ P^r)
    (pairs : List (List Nat × Nat)) (nd : pairs.Nodup)
    (close : ∀ x ∈ pairs, Mixed P r D x) (budget : Budget P r ℓ D B) :
    pairs.length ≤ 2^r * B :=
  Nat.le_trans (mixed_sum hp room pairs nd close) (maskSum_le budget)

/-- Restore all orderings of the second integer only. -/
def restore (P r : Nat) (x : List Nat × Nat) : List (List Nat × List Nat) :=
  (Coefficients.fibre (primes P) r x.2).map fun ys => (x.1, ys)

theorem restore_le (P r : Nat) (x : List Nat × Nat) :
    (restore P r x).length ≤ factorial r := by
  rw [restore, List.length_map]
  exact Coefficients.fibre_length _ _ _ (primes_nodup P)
    (fun _ hp => (mem_primes.mp hp).1)

theorem mem_restore {P r : Nat} {xs ys : List Nat} (hy : ys ∈ tuples P r) :
    (xs, ys) ∈ restore P r (xs, ys.prod) :=
  List.mem_map.mpr ⟨ys, List.mem_filter.mpr ⟨hy, decide_eq_true rfl⟩, rfl⟩

/-- The larger product is first. Repeated primes inside a tuple are allowed. -/
def Oriented (P r D : Nat) (x : List Nat × List Nat) : Prop :=
  x.1 ∈ tuples P r ∧ x.2 ∈ tuples P r ∧ x.2.prod < x.1.prod ∧ x.1.prod - x.2.prod ≤ D

def forward (P r ℓ D : Nat) : List (List Nat × List Nat) :=
  (candidates P r ℓ D).flatMap (restore P r)

theorem mem_forward {P r ℓ D : Nat} (hp : 1 < P) (room : 2^r * D * P^ℓ ≤ P^r)
    {x : List Nat × List Nat} (hx : Oriented P r D x) : x ∈ forward P r ℓ D := by
  obtain ⟨hxs, hys, hlt, hgap⟩ := hx
  have hm : Mixed P r D (x.1, x.2.prod) :=
    ⟨hxs, tuple_pos hys, hlt, hgap, band_of_tuple hys⟩
  exact List.mem_flatMap.mpr ⟨_, mem_candidates hp room hm, mem_restore hys⟩

theorem forward_le (P r ℓ D : Nat) :
    (forward P r ℓ D).length ≤ maskSum P r ℓ D * factorial r := by
  rw [← candidates_length]
  exact Ordered.blocks_le _ _ _ (restore_le P r)

theorem ordered_count {P r ℓ D B : Nat} (hp : 1 < P) (room : 2^r * D * P^ℓ ≤ P^r)
    (pairs : List (List Nat × List Nat)) (nd : pairs.Nodup)
    (close : ∀ x ∈ pairs, Oriented P r D x) (budget : Budget P r ℓ D B) :
    pairs.length ≤ 2^r * B * factorial r := by
  have hs : pairs ⊆ forward P r ℓ D := fun x hx => mem_forward hp room (close x hx)
  exact Nat.le_trans (nd.length_le_of_subset hs)
    (Nat.le_trans (forward_le P r ℓ D) (Nat.mul_le_mul_right _ (maskSum_le budget)))

/-- Pairs of equal integer product may have different orderings. -/
def diagonal (P r : Nat) : List (List Nat × List Nat) :=
  (tuples P r).flatMap fun xs => restore P r (xs, xs.prod)

theorem diagonal_le (P r : Nat) :
    (diagonal P r).length ≤ (primes P).length^r * factorial r := by
  rw [← length_tuples]
  exact Ordered.blocks_le _ (fun xs => restore P r (xs, xs.prod)) _ (fun _ => restore_le P r _)

/-- The Cartesian square, with each ordered tuple pair represented once. -/
def square (P r : Nat) : List (List Nat × List Nat) :=
  (tuples P r).flatMap fun xs => (tuples P r).map (xs, ·)

theorem square_nodup (P r : Nat) : (square P r).Nodup := by
  have nd := Coefficients.tuples_nodup (primes_nodup P) r
  rw [square, List.nodup_iff_pairwise_ne, List.pairwise_flatMap]
  constructor
  · intro xs _
    rw [List.pairwise_map]
    exact List.Pairwise.imp (fun h heq => h (Prod.mk.inj heq).2)
      (List.nodup_iff_pairwise_ne.mp nd)
  · apply List.Pairwise.imp _ (List.nodup_iff_pairwise_ne.mp nd)
    intro a b hne x hx y hy heq
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
    exact hne (Prod.mk.inj heq).1

/-- Both orientations and the diagonal. The two truncated differences
together express the absolute difference of the products. -/
def closePairs (P r D : Nat) : List (List Nat × List Nat) :=
  (square P r).filter fun x =>
    decide (x.1.prod - x.2.prod ≤ D ∧ x.2.prod - x.1.prod ≤ D)

theorem mem_closePairs {P r D : Nat} {xs ys : List Nat} :
    (xs, ys) ∈ closePairs P r D ↔ xs ∈ tuples P r ∧ ys ∈ tuples P r ∧
      xs.prod - ys.prod ≤ D ∧ ys.prod - xs.prod ≤ D := by
  simp [closePairs, square, and_assoc]

/-- Exact finite reduction of the full ordered count to an explicit mask sum.
The factor two only applies to the off-diagonal. -/
theorem total_sum {P r ℓ D : Nat} (hp : 1 < P) (room : 2^r * D * P^ℓ ≤ P^r) :
    (closePairs P r D).length ≤
      ((primes P).length^r + 2 * maskSum P r ℓ D) * factorial r := by
  have nd : (closePairs P r D).Nodup :=
    List.Nodup.sublist List.filter_sublist (square_nodup P r)
  have cover : closePairs P r D ⊆ diagonal P r ++
      (forward P r ℓ D ++ (forward P r ℓ D).map Prod.swap) := by
    rintro ⟨xs, ys⟩ hxy
    obtain ⟨hx, hy, hdiff, hdiff'⟩ := mem_closePairs.mp hxy
    by_cases h : xs.prod = ys.prod
    · apply List.mem_append_left
      refine List.mem_flatMap.mpr ⟨xs, hx, ?_⟩
      rw [h]
      exact mem_restore hy
    · apply List.mem_append_right
      rcases Nat.lt_or_gt_of_ne h with hlt | hgt
      · have rev : Oriented P r D (ys, xs) := ⟨hy, hx, hlt, hdiff'⟩
        exact List.mem_append_right _
          (List.mem_map.mpr ⟨_, mem_forward hp room rev, rfl⟩)
      · exact List.mem_append_left _ (mem_forward hp room ⟨hx, hy, hgt, hdiff⟩)
  apply Nat.le_trans (nd.length_le_of_subset cover)
  rw [List.length_append, List.length_append, List.length_map, Nat.add_mul, Nat.two_mul,
    Nat.add_mul]
  exact Nat.add_le_add (diagonal_le P r)
    (Nat.add_le_add (forward_le P r ℓ D) (forward_le P r ℓ D))

/-- Uniform version of the ordered close-pair bound before the character step. -/
theorem total_count {P r ℓ D B : Nat} (hp : 1 < P) (room : 2^r * D * P^ℓ ≤ P^r)
    (budget : Budget P r ℓ D B) :
    (closePairs P r D).length ≤
      ((primes P).length^r + 2 * (2^r * B)) * factorial r := by
  apply Nat.le_trans (total_sum hp room)
  exact Nat.mul_le_mul_right _ (Nat.add_le_add_left (Nat.mul_le_mul_left 2
    (maskSum_le budget)) _)

end Shell.Aggregate
