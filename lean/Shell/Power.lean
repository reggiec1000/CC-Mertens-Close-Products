import Shell.Coefficients
import Shell.Phase
import Shell.Examples

/-!
# Power expansion for the fixed-modulus proof in §3.4

Work with a multiplicative character in real and imaginary coordinates.
The one-step squared modulus of its weighted prime sum is the sole
normalization needed to compute every even power.
-/
namespace Shell.Power
open Lean.Grind Shell.Finite Shell.Coefficients
variable {R : Type} [CommRing R]

def lin (ps : List Nat) (w a : Nat → R) : R :=
  total ps (fun p => w p * a p)

def component (ps : List Nat) (w : Nat → R) (v : Nat) (a : Nat → R) : R :=
  total (tuples ps v) fun xs => tupleWeight w xs * a xs.prod

theorem component_step (ps : List Nat) (w : Nat → R) (v : Nat)
    (a b c e f : Nat → R) (h : ∀ i j, a (i*j) = b i*c j + e i*f j) :
    component ps w (v+1) a =
      lin ps w b * component ps w v c + lin ps w e * component ps w v f := by
  unfold component lin
  rw [tuples, total_flatMap, CommSemiring.mul_comm (total ps _),
      CommSemiring.mul_comm (total ps _), ← scale, ← scale, ← total_add]
  apply Finite.congr
  intro p _
  rw [total_map, CommSemiring.mul_comm (total _ _), CommSemiring.mul_comm (total _ _),
      ← scale, ← scale, ← total_add]
  apply Finite.congr
  intro xs _
  simp only [List.prod_cons, tupleWeight, List.map_cons, h]
  grind

theorem component_re (ps : List Nat) (w : Nat → R) (v : Nat) (χ : Phase R) :
    component ps w (v+1) χ.re =
      lin ps w χ.re * component ps w v χ.re - lin ps w χ.im * component ps w v χ.im := by
  have h : lin ps w (fun p => -χ.im p) = (-1:R) * lin ps w χ.im := by
    unfold lin
    rw [← scale]
    apply Finite.congr
    intro p _
    grind
  rw [component_step ps w v χ.re χ.re χ.re (fun p => -χ.im p) χ.im
      (by intro i j; rw [χ.re_mul]; grind), h]
  grind

theorem component_im (ps : List Nat) (w : Nat → R) (v : Nat) (χ : Phase R) :
    component ps w (v+1) χ.im =
      lin ps w χ.re * component ps w v χ.im + lin ps w χ.im * component ps w v χ.re :=
  component_step ps w v χ.im χ.re χ.im χ.im χ.re χ.im_mul

theorem norm_power (ps : List Nat) (w : Nat → R) (χ : Phase R) (x : R)
    (hnorm : x ^ 2 = lin ps w χ.re ^ 2 + lin ps w χ.im ^ 2) (v : Nat) :
    x ^ (2*v) = component ps w v χ.re ^ 2 + component ps w v χ.im ^ 2 := by
  induction v with
  | zero =>
    simp only [Nat.mul_zero, Semiring.pow_zero, component, tuples, total_cons, total_nil,
      tupleWeight, List.map_nil, List.prod_nil, χ.re_one, χ.im_one]
    grind
  | succ v ih =>
    rw [Nat.mul_succ, Semiring.pow_add, ih, hnorm, component_re, component_im]
    grind

theorem quadratic_eq (ns : List Nat) (c : Nat → R) (χ : Phase R) :
    Moment.quadratic ns c χ.gram = lin ns c χ.re ^ 2 + lin ns c χ.im ^ 2 := by
  unfold Moment.quadratic lin
  have sq (x : R) : x ^ 2 = x * x := by grind
  rw [sq, sq, ← scale, ← scale, ← total_add]
  apply Finite.congr
  intro i _
  rw [CommSemiring.mul_comm (total ns _), CommSemiring.mul_comm (total ns _),
      ← scale, ← scale, ← total_add]
  apply Finite.congr
  intro j _
  unfold Phase.gram
  grind

/-- The input called expand in Moment.fixed_modulus, now derived from
multiplicativity for any complete, non-repeated list of product indices. -/
theorem expand (ps ns : List Nat) (v : Nat) (w : Nat → R) (χ : Phase R) (x : R)
    (hn : ns.Nodup) (cover : ∀ xs ∈ tuples ps v, xs.prod ∈ ns)
    (hnorm : x ^ 2 = lin ps w χ.re ^ 2 + lin ps w χ.im ^ 2) :
    x ^ (2*v) = Moment.quadratic ns (coeff ps v w) χ.gram := by
  rw [norm_power ps w χ x hnorm, quadratic_eq]
  unfold lin component
  rw [sum_coeff ps ns v w χ.re hn cover, sum_coeff ps ns v w χ.im hn cover]

/-- Use the distinct product indices actually attained by the v-tuples. -/
def support (ps : List Nat) (v : Nat) :=
  Examples.distinct ((tuples ps v).map List.prod)

theorem support_nodup (ps : List Nat) (v : Nat) : (support ps v).Nodup :=
  (Examples.distinct_spec _).1

theorem support_iff {ps : List Nat} {v n : Nat} : n ∈ support ps v ↔
    ∃ xs ∈ tuples ps v, xs.prod = n := by
  rw [support, (Examples.distinct_spec _).2, List.mem_map]

theorem support_range {ps : List Nat} {v L d : Nat}
    (hps : ∀ p ∈ ps, 0 < p ∧ p ≤ L) (hd : L ^ v ≤ d) :
    ∀ n ∈ support ps v, 0 < n ∧ n ≤ d := by
  intro n hn
  obtain ⟨xs, h, rfl⟩ := support_iff.mp hn
  obtain ⟨hl, hall⟩ := mem_tuples.mp h
  have aux (ys : List Nat) (hs : ∀ p ∈ ys, p ∈ ps) :
      0 < ys.prod ∧ ys.prod ≤ L ^ ys.length := by
    induction ys with
    | nil => simp
    | cons p ys ih =>
      obtain ⟨hp, hy⟩ := List.forall_mem_cons.mp hs
      obtain ⟨hp0,hpL⟩ := hps p hp
      obtain ⟨h0, hL⟩ := ih hy
      rw [List.prod_cons, List.length_cons, Nat.pow_succ']
      exact ⟨Nat.mul_pos hp0 h0, Nat.mul_le_mul hpL hL⟩
  have hr := aux xs hall
  rw [hl] at hr
  exact ⟨hr.1, Nat.le_trans hr.2 hd⟩

/-- The exact cutoff needed in §3.4, written without negative powers. -/
theorem short_of_modulus {P ℓ Q v d : Nat}
    (hp : 0 < P) (cut : 2^ℓ * (2*P)^v * P ≤ Q)
    (hd : Bridge.BandProduct P ℓ d) (hq : Q ≤ P^(ℓ+1)) :
    (2*P)^v ≤ d := by
  obtain ⟨xs, hl, hprod, _, hb⟩ := hd
  have h := (Divisors.selectPrefix (ℓ := ℓ) xs (Nat.le_of_eq hl.symm) hb hq).2.2.2
  rw [← hl, List.take_length, hprod, hl] at h
  exact Nat.le_of_mul_le_mul_left
    (Nat.le_of_mul_le_mul_right (Nat.le_trans cut h) hp)
    (Nat.pow_pos (by decide))

/-- Evaluate the weighted residue of the u-fold products using multiplicativity. -/
theorem projected (ps : List Nat) (w : Nat → R) (u h : Nat) (χ : Phase R) :
    total (tuples ps u) (fun xs => tupleWeight w xs * χ.gram xs.prod h) =
      χ.re h * component ps w u χ.re + χ.im h * component ps w u χ.im := by
  unfold component
  rw [← scale, ← scale, ← total_add]
  apply Finite.congr
  intro xs _
  unfold Phase.gram
  grind

variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]

/-- Real part of the u-th power after twisting by a unit value at h. -/
theorem projection_le (ps : List Nat) (w : Nat → R) (u h : Nat) (χ : Phase R)
    (x : R) (hx : 0 ≤ x) (hnorm : x ^ 2 = lin ps w χ.re ^ 2 + lin ps w χ.im ^ 2)
    (hunit : χ.re h ^ 2 + χ.im h ^ 2 = 1) :
    total (tuples ps u) (fun xs => tupleWeight w xs * χ.gram xs.prod h) ≤ x ^ u := by
  rw [projected]
  have hsq : (x ^ u) ^ 2 = component ps w u χ.re ^ 2 + component ps w u χ.im ^ 2 := by
    rw [← norm_power ps w χ x hnorm, Nat.two_mul, Semiring.pow_add]
    generalize x ^ u = y
    grind
  have proj (a b c e z : R) (h1 : a^2 + b^2 = 1) (h2 : z^2 = c^2 + e^2) (hz : 0 ≤ z) :
      a*c + b*e ≤ z := by
    have h3 : (a*c + b*e)^2 + (a*e - b*c)^2 = (a^2+b^2)*(c^2+e^2) := by grind
    rw [h1, ← h2, Semiring.one_mul] at h3
    have h4 : 0 ≤ (a*e - b*c)^2 := OrderedRing.sq_nonneg
    apply Std.not_lt.mp
    intro hh
    have hpos : 0 < a*c+b*e-z := by grind
    have hpos' : 0 < a*c+b*e+z := by grind
    have := OrderedRing.mul_lt_mul_of_pos_left hpos hpos'
    grind
  exact proj _ _ _ _ _ hunit hsq (pow_nonneg hx u)

end Shell.Power
