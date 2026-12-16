import Std

/-!
The passage from distinct smaller products to a sum of progression counts
in §3.2. A single right product may supply several admissible moduli.
Counting all those witnesses preserves an upper bound.
-/

namespace Shell.Counting

/-- Positive offsets through `D` that put `b` in a reduced class modulo `d`. -/
def offsets (b D d : Nat) : List Nat :=
  (List.range (D + 1)).filter fun h =>
    decide (0 < h ∧ Nat.gcd h d = 1 ∧ b % d = h % d)

theorem mem_offsets {b D d h : Nat} :
    h ∈ offsets b D d ↔
      0 < h ∧ h ≤ D ∧ Nat.gcd h d = 1 ∧ b % d = h % d := by
  unfold offsets
  rw [List.mem_filter, List.mem_range, Nat.lt_succ_iff, decide_eq_true_iff]
  exact ⟨fun ⟨hD, hp, hr⟩ => ⟨hp, hD, hr⟩, fun ⟨hp, hD, hr⟩ => ⟨hD, hp, hr⟩⟩

/-- The sum counts each valid pair of offset and modulus, including repetitions
if the input list of moduli contains repetitions. -/
def progressionCount (b D : Nat) (mods : List Nat) : Nat :=
  (mods.map fun d => (offsets b D d).length).sum

/-- The map sending a smaller product to its offset loses no distinct products. -/
theorem offsets_nodup {b : Nat} {rights : List Nat} (hn : rights.Nodup)
    (hlt : ∀ r ∈ rights, r < b) :
    (rights.map (fun r => b - r)).Nodup := by
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
  apply List.Pairwise.imp_of_mem _ (List.nodup_iff_pairwise_ne.mp hn)
  intro r s hr hs hne heq
  apply hne
  calc
    r = b - (b - r) := (Nat.sub_sub_self (Nat.le_of_lt (hlt r hr))).symm
    _ = b - (b - s) := congrArg (fun h => b - h) heq
    _ = s := Nat.sub_sub_self (Nat.le_of_lt (hlt s hs))

/-- To bound the count, it is enough for each smaller product to have
at least one admissible modulus. No uniqueness of this witness is used. -/
theorem count_le {b D : Nat} {rights mods : List Nat} (hn : rights.Nodup)
    (eligible : ∀ r ∈ rights, r < b ∧ b - r ≤ D ∧
      ∃ d ∈ mods, Nat.gcd (b - r) d = 1 ∧ b % d = (b - r) % d) :
    rights.length ≤ progressionCount b D mods := by
  have hnodup := offsets_nodup (b := b) hn (fun r hr => (eligible r hr).1)
  have hsub : rights.map (fun r => b - r) ⊆ mods.flatMap (offsets b D) := by
    intro h hh
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hh
    obtain ⟨hlt, hD, d, hd, hcop, hres⟩ := eligible r hr
    exact List.mem_flatMap.mpr ⟨d, hd,
      mem_offsets.mpr ⟨Nat.sub_pos_of_lt hlt, hD, hcop, hres⟩⟩
  have bound := hnodup.length_le_of_subset hsub
  rw [List.length_map, List.length_flatMap] at bound
  exact bound

end Shell.Counting
