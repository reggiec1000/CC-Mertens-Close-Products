import ShellAnalysis.Energy07

/-!
# Paper 2 §3.4 — modular collisions

All sets here live in the actual residue ring. A multiplier in the grown
set need not be a unit. The upper bound counts the solutions by fixing
the two y-coordinates first, including the diagonal among those pairs.
-/

noncomputable section
namespace ShellAnalysis.Paper2
open Finset

variable {q : ℕ} [NeZero q]

/-- The set F + d·F as an image, with arbitrary multiplier d. -/
def dilateSums (F : Finset (ZMod q)) (d : ZMod q) : Finset (ZMod q) :=
  (F ×ˢ F).image fun p => p.1 + d * p.2

/-- Ordered pairs whose difference has large gcd with the modulus. -/
def largeGaps (F : Finset (ZMod q)) (G : ℝ) : Finset (ZMod q × ZMod q) :=
  (F ×ˢ F).filter fun y => G < (Nat.gcd q (y.1 - y.2).val : ℝ)

/-- A linear congruence has at most gcd(q,z) solutions in any multiplier
set. All solutions have the same remainder modulo q/gcd(q,z), so their
quotients on division by this number distinguish them. -/
theorem congruence_count (D : Finset (ZMod q)) (z b : ZMod q) :
    (D.filter fun d => d * z = b).card ≤ Nat.gcd q z.val := by
  let g := Nat.gcd q z.val
  let m := q / g
  have hq : 0 < q := NeZero.pos _
  have hgm : g * m = q := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hm : 0 < m := Nat.pos_of_mul_pos_left (hgm.symm ▸ hq)
  rw [← card_range (Nat.gcd q z.val)]
  apply card_le_card_of_injOn (fun d => d.val / m)
  · intro d _
    apply mem_range.mpr
    exact (Nat.div_lt_iff_lt_mul hm).mpr (d.val_lt.trans_eq hgm.symm)
  · intro d hd e he h
    have hde : d.val * z.val ≡ e.val * z.val [MOD q] := by
      rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, Nat.cast_mul,
        ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      exact (mem_filter.mp hd).2.trans (mem_filter.mp he).2.symm
    have heq : d.val % m = e.val % m := hde.cancel_right_div_gcd hq
    change d.val / m = e.val / m at h
    apply ZMod.val_injective q
    calc
      _ = d.val % m + m * (d.val / m) := (Nat.mod_add_div _ _).symm
      _ = e.val := by rw [heq, h, Nat.mod_add_div]

/-- Number of ordered quadruples giving the same residue for one d. -/
def modularCollisions (F : Finset (ZMod q)) (d : ZMod q) : ℝ :=
  ∑ y ∈ F ×ˢ F, ∑ x ∈ F ×ˢ F,
    if x.1 + d * y.1 = x.2 + d * y.2 then (1:ℝ) else 0

/-- Cauchy–Schwarz for the fibers of a finite map. -/
private theorem fiber_bound {α β : Type*} [DecidableEq β]
    (S : Finset α) (f : α → β) :
    (S.card : ℝ)^2 ≤ ((S.image f).card : ℝ) *
      ∑ x ∈ S, ∑ y ∈ S, if f x = f y then (1:ℝ) else 0 := by
  let r : β → ℝ := fun t => ∑ y ∈ S, if f y = t then (1:ℝ) else 0
  have hr : ∑ t ∈ S.image f, r t = (S.card:ℝ) := by
    unfold r
    simp_rw [← sum_filter]
    rw [sum_fiberwise_of_maps_to (fun _ h => mem_image_of_mem f h)]
    simp
  have hc := sum_mul_sq_le_sq_mul_sq (S.image f) (fun _ => (1:ℝ)) r
  simp only [one_mul, hr, one_pow, sum_const, nsmul_eq_mul, mul_one] at hc
  refine hc.trans_eq ?_
  congr 1
  calc
    _ = ∑ x ∈ S, r (f x) := by
      rw [← sum_fiberwise_of_maps_to (t := S.image f)
        (fun x h => mem_image_of_mem f h)]
      apply sum_congr rfl
      intro t ht
      rw [sum_congr (s₂ := S.filter fun x => f x = t) rfl
        (show ∀ x ∈ S.filter (fun x => f x = t), r (f x) = r t from
          fun x hx => congrArg r (mem_filter.mp hx).2)]
      simp only [sq, r, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    _ = _ := by
      refine sum_congr rfl fun x _ => ?_
      exact sum_congr rfl fun y _ => by simp only [eq_comm (a := f x) (b := f y)]

omit [NeZero q] in
theorem collision_lower (F : Finset (ZMod q)) (d : ZMod q) :
    (F.card : ℝ)^4 ≤ ((dilateSums F d).card:ℝ) * modularCollisions F d := by
  have h := fiber_bound (F ×ˢ F) (fun p => p.1 + d * p.2)
  rw [card_product, Nat.cast_mul, ← sq, ← pow_mul] at h
  refine h.trans_eq ?_
  unfold modularCollisions dilateSums
  congr 1
  simp only [sum_product]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]

omit [NeZero q] in
/-- Fixing d and the two y-coordinates, x determines x'. This estimate
applies even when the y-coordinates coincide. -/
private theorem per_multiplier (F : Finset (ZMod q)) (d a b : ZMod q) :
    (∑ x ∈ F ×ˢ F, if x.1 + d * a = x.2 + d * b then (1:ℝ) else 0) ≤ F.card := by
  let S := (F ×ˢ F).filter (fun x => x.1 + d*a = x.2 + d*b)
  have hcard : S.card ≤ F.card := by
    apply card_le_card_of_injOn Prod.fst
    · exact fun x hx => (mem_product.mp (mem_filter.mp hx).1).1
    · intro x hx y hy h
      apply Prod.ext h
      apply add_right_cancel (b := d*b)
      rw [← (mem_filter.mp hx).2, ← (mem_filter.mp hy).2, h]
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  exact Nat.cast_le.mpr hcard

/-- Alternatively, fixing x and x' leaves a congruence in d. -/
private theorem per_pair (D : Finset (ZMod q)) (x y u v : ZMod q) :
    (∑ d ∈ D, if x + d*y = u + d*v then (1:ℝ) else 0) ≤
      (Nat.gcd q (y-v).val : ℝ) := by
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  apply Nat.cast_le.mpr
  refine (card_le_card ?_).trans (congruence_count D (y-v) (u-x))
  intro d h
  obtain ⟨hd,he⟩ := mem_filter.mp h
  refine mem_filter.mpr ⟨hd,?_⟩
  rw [mul_sub, sub_eq_sub_iff_add_eq_add, add_comm _ x, he]

private theorem collision_upper (F D : Finset (ZMod q)) {G : ℝ} (hG : 0 ≤ G) :
    (∑ d ∈ D, modularCollisions F d) ≤
      (D.card:ℝ) * F.card * (largeGaps F G).card + (F.card:ℝ)^4 * G := by
  unfold modularCollisions
  rw [sum_comm]
  calc
    _ ≤ ∑ y ∈ F ×ˢ F, ((if G < (Nat.gcd q (y.1-y.2).val:ℝ)
          then (D.card:ℝ) * F.card else 0) + (F.card:ℝ)^2 * G) := by
      refine sum_le_sum fun y _ => ?_
      by_cases h : G < (Nat.gcd q (y.1-y.2).val:ℝ)
      · rw [ite_eq_left h]
        apply le_add_of_le_of_nonneg _ (by positivity)
        simpa only [sum_const, nsmul_eq_mul] using
          sum_le_sum (s := D) (fun d _ => per_multiplier F d y.1 y.2)
      · rw [ite_eq_right h, zero_add, sum_comm]
        have hs := sum_le_sum (s := F ×ˢ F)
          (fun x _ => (per_pair D x.1 y.1 x.2 y.2).trans (le_of_not_gt h))
        simpa only [sum_const, nsmul_eq_mul, card_product, Nat.cast_mul, sq] using hs
    _ = _ := by
      rw [sum_add_distrib, ← sum_filter, sum_const, sum_const,
        nsmul_eq_mul, nsmul_eq_mul, card_product, Nat.cast_mul]
      unfold largeGaps
      ring

/-- Finite form of the collision argument, before choosing the size
and gcd thresholds. Nonunits and the diagonal are both included. -/
theorem collision_bound (F D : Finset (ZMod q)) {M G : ℝ}
    (hM : 0 ≤ M) (hG : 0 ≤ G) (hs : ∀ d ∈ D, ((dilateSums F d).card:ℝ) ≤ M) :
    (D.card:ℝ) * F.card^4 ≤
      M * (D.card * F.card * (largeGaps F G).card + (F.card:ℝ)^4 * G) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (collision_upper F D hG) hM)
  rw [mul_sum, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun d hd => (collision_lower F d).trans ?_
  apply mul_le_mul_of_nonneg_right (hs d hd)
  unfold modularCollisions
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> norm_num

omit [NeZero q] in
/-- Markov's inequality for the gcd moment. The exponent may be an
arbitrary nonnegative real. -/
theorem largeGaps_le (F : Finset (ZMod q)) {G l : ℝ} (hG : 0 < G) (hl : 0 ≤ l) :
    ((largeGaps F G).card : ℝ) ≤
      (∑ y ∈ F ×ˢ F, (Nat.gcd q (y.1 - y.2).val : ℝ)^l) / G^l := by
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hG l)).mpr
  rw [← nsmul_eq_mul, ← sum_const]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (show largeGaps F G ⊆ F ×ˢ F
    from filter_subset _ _) (fun y _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _))
  exact sum_le_sum fun y hy => Real.rpow_le_rpow hG.le (mem_filter.mp hy).2.le hl

/-- The lower and upper collision estimates in one inequality, with the
gcd moment over F as the only remaining count of exceptional pairs. -/
theorem collision_gcd_moment (F D : Finset (ZMod q)) {M G l : ℝ}
    (hM : 0 ≤ M) (hG : 0 < G) (hs : ∀ d ∈ D, ((dilateSums F d).card:ℝ) ≤ M)
    (hl : 0 ≤ l) :
    (D.card:ℝ) * F.card^4 ≤ M * ((D.card:ℝ) * F.card *
      ((∑ y ∈ F ×ˢ F, (Nat.gcd q (y.1 - y.2).val : ℝ)^l) / G^l) + (F.card:ℝ)^4 * G) := by
  refine (collision_bound F D hM hG.le hs).trans (mul_le_mul_of_nonneg_left ?_ hM)
  exact add_le_add (mul_le_mul_of_nonneg_left (largeGaps_le F hG hl) (by positivity)) le_rfl

/-- Gcd comparison for the quotient modulus and the unit used to
normalize the chosen neighbours. On naturals, (a-b)+(b-a) is |a-b|. -/
theorem gcd_unit_le {q₀ : ℕ} (hq : q ∣ q₀) (hq₀ : 0 < q₀)
    (u : (ZMod q)ˣ) (a b : ℕ) :
    Nat.gcd q ((a:ZMod q) * u - (b:ZMod q) * u).val ≤
      Nat.gcd q₀ ((a-b)+(b-a)) := by
  let z := (a:ZMod q) * u - (b:ZMod q) * u
  let g := Nat.gcd q z.val
  have hqg : g ∣ q := Nat.gcd_dvd_left _ _
  have h₁ : a ≡ z.val * (↑u⁻¹:ZMod q).val + b [MOD q] := by
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_add, Nat.cast_mul,
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    unfold z
    rw [← sub_mul, mul_assoc, Units.mul_inv, mul_one, sub_add_cancel]
  have h₂ : a ≡ b [MOD g] := by
    have hzero : z.val * (↑u⁻¹:ZMod q).val ≡ 0 [MOD g] :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _)
    exact (h₁.of_dvd hqg).trans (by simpa using hzero.add_right b)
  exact Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hq₀)
    (Nat.dvd_gcd (hqg.trans hq) (dvd_add h₂.symm.dvd' h₂.dvd'))

/-- The gcd moment descends from B modulo q₀. Even if two natural
lifts give the same element of F, keeping all lifts is an upper bound. -/
theorem gcd_moment_le (F : Finset (ZMod q)) (B : Finset ℕ) {q₀ : ℕ}
    (hq : q ∣ q₀) (hq₀ : 0 < q₀) (u : (ZMod q)ˣ)
    (hF : F ⊆ B.image (fun b : ℕ => (b:ZMod q) * u)) {l : ℝ} (hl : 0 ≤ l) :
    (∑ y ∈ F ×ˢ F, (Nat.gcd q (y.1 - y.2).val : ℝ)^l) ≤
      ∑ p ∈ B ×ˢ B, (Nat.gcd q₀ ((p.1-p.2)+(p.2-p.1)) : ℝ)^l := by
  let f : ℕ × ℕ → ZMod q × ZMod q := fun p => ((p.1:ZMod q) * u, (p.2:ZMod q) * u)
  let w : ZMod q × ZMod q → ℝ := fun y => (Nat.gcd q (y.1-y.2).val:ℝ)^l
  have hw (y) : 0 ≤ w y := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hsub : F ×ˢ F ⊆ (B ×ˢ B).image f := by
    intro y hy
    obtain ⟨a,ha,h₁⟩ := mem_image.mp (hF (mem_product.mp hy).1)
    obtain ⟨b,hb,h₂⟩ := mem_image.mp (hF (mem_product.mp hy).2)
    exact mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,Prod.ext h₁ h₂⟩
  calc
    _ ≤ ∑ y ∈ (B ×ˢ B).image f, w y :=
      sum_le_sum_of_subset_of_nonneg hsub (fun y _ _ => hw y)
    _ ≤ ∑ p ∈ B ×ˢ B, w (f p) := sum_image_le_of_nonneg (fun y _ => hw y)
    _ ≤ _ := sum_le_sum fun p _ => Real.rpow_le_rpow (Nat.cast_nonneg _)
      (Nat.cast_le.mpr (gcd_unit_le hq hq₀ u p.1 p.2)) hl

/-- Complete finite collision comparison of §3.4 against the weighted
gcd sum for the original natural set and modulus. -/
theorem collision_from_lifts (F D : Finset (ZMod q)) (B : Finset ℕ) {q₀ : ℕ}
    (hq : q ∣ q₀) (hq₀ : 0 < q₀) (u : (ZMod q)ˣ)
    (hF : F ⊆ B.image (fun b : ℕ => (b:ZMod q) * u)) {M G l : ℝ}
    (hM : 0 ≤ M) (hG : 0 < G) (hs : ∀ d ∈ D, ((dilateSums F d).card:ℝ) ≤ M)
    (hl : 0 ≤ l) :
    (D.card:ℝ) * F.card^4 ≤ M * ((D.card:ℝ) * F.card *
      ((∑ p ∈ B ×ˢ B, (Nat.gcd q₀ ((p.1-p.2)+(p.2-p.1)):ℝ)^l) / G^l) +
        (F.card:ℝ)^4 * G) := by
  refine (collision_gcd_moment F D hM hG hs hl).trans (mul_le_mul_of_nonneg_left ?_ hM)
  exact add_le_add (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (gcd_moment_le F B hq hq₀ u hF hl) (by positivity))
    (by positivity)) le_rfl

end ShellAnalysis.Paper2
