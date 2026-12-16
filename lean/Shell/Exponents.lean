import Std

/-!
# Exponent margins in the fixed-modulus proof (draft v03, §§3.4–5)

The statements use arbitrary linearly ordered fields. All logarithms and
asymptotic estimates enter as bounds on scalar parameters, so no formal
analytic estimates are asserted. The main theorem is `v03`.
-/
namespace Shell.Exponents
open Lean.Grind

variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]

/-- For one prime piece, use the following dimensionless coordinates.

* z = V/J, q = log Q/H, d = log 2/H, k = J/a.
* r, j, v denote the order, cancelled count and diagonal order multiplied
  by J/H. Thus the scaled number of extracted factors is r − j − 2v.
* decay = −log M/J, where M bounds the nonprincipal character sums.
* weight and diag are the errors in (3.3) and (3.4), in units of H.
* t is the local choice of s in §4.4. The extra V in the Markov base
  has coefficient b. order = actual order/m, base = −log(Markov base)/J,
  u = U/J and union is the cost of summing over pieces in units of mJ.
-/
structure Piece (R : Type) where
  k : R
  z : R
  q : R
  d : R
  r : R
  j : R
  v : R
  decay : R
  weight : R
  diag : R
  t : R
  b : R
  order : R
  base : R
  u : R
  union : R

/-- Explicit finite hypotheses for one piece. The two decay estimates
encode the GRH input after taking logarithms. The second is used only
in case (iii), for pieces satisfying the draft's lower bound on √P.
The common error allowance e is fixed before taking H large. -/
structure Inputs (p : Piece R) (s e : R) : Prop where
  k_pos : 0 < p.k
  z_pos : 0 < p.z
  z_small : p.z ≤ e
  uniform : 12*p.z ≤ e*p.k
  modulus : p.k*p.q = 3*p.z
  factor_two : p.d ≤ e*p.z
  choice : (p.k < 2/5 ∧ p.t = 2 ∧ p.b = 0) ∨
    (2/5 ≤ p.k ∧ p.t = s ∧ p.b = 1)
  rounded : (1 + (p.t-e)*p.z)*p.k ≤ p.r
  cancelled : p.j ≤ e*p.k/4
  diagonal : p.v ≤ 3*p.z
  weight_error : p.weight ≤ e*p.z
  diag_error : p.diag ≤ e*p.z
  low_grh : p.k ≤ 1/2 - 5*p.z → p.q ≤ 1 →
    1/2 - p.k - e*p.z ≤ p.k*p.decay
  high_grh : 1/2 - 5*p.z < p.k → 49/100 ≤ p.k → p.q+p.d ≤ 7*p.z →
    (1-e)*p.z ≤ p.decay
  cutoff : p.r ≤ p.order*p.k
  level : 1 - 2*p.z ≤ p.u
  markov : p.u + (p.b-e)*p.z ≤ p.base
  pieces : p.union ≤ e*p.z

/-- Both parts of the normalized log of D times the character sum are
strictly negative. The two opposite (1−k) log Q terms are the number
of moduli and the fixed-modulus moment. There is still slack after the
union over top-band pieces. -/
structure Bounds (p : Piece R) (τ e : R) : Prop where
  slack : 0 < e*p.z
  principal : p.d + p.t*p.z + p.weight - p.k*p.q ≤ -(e*p.z)
  nonprincipal : p.d + p.t*p.z + (p.weight + (1-p.k)*p.q) +
    (p.diag - (1-p.k)*p.q) - (p.r-p.j-2*p.v)*p.decay ≤ -(e*p.z)
  top : p.u + (1+2*τ)*p.z + e*p.z ≤ p.order*p.base - p.union

/-- The modulus choice has log Q ≤ H even at the small end of k. -/
theorem modulus_small {k z q e : R} (hk : 0 < k) (he : e ≤ 1/100)
    (hu : 12*z ≤ e*k) (hq : k*q = 3*z) : q ≤ 1 := by
  have := OrderedRing.mul_le_mul_of_nonneg_right he (Std.le_of_lt hk)
  apply Std.not_lt.mp
  intro h
  have := OrderedRing.mul_lt_mul_of_pos_left h hk
  grind

/-- In (iii), account for the factor 2 in log(2Q) as well. -/
theorem modulus_high {k z q d e : R} (hz : 0 < z) (hz' : z ≤ e)
    (he : e ≤ 1/100) (hk : 1/2 - 5*z < k) (hq : k*q = 3*z)
    (hd : d ≤ e*z) (hsmall : 12*z ≤ e*k) :
    49/100 ≤ k ∧ q+d ≤ 7*z := by
  have hk0 : 0 < k := by grind
  have h₁ := OrderedRing.mul_le_mul_of_nonneg_right he (Std.le_of_lt hk0)
  have hk' : 49/100 ≤ k := by grind
  have h₂ := OrderedRing.mul_le_mul_of_nonneg_right he (Std.le_of_lt hz)
  have h₃ := OrderedRing.mul_le_mul_of_nonneg_right hk' (Std.le_of_lt hz)
  refine ⟨hk', Std.not_lt.mp ?_⟩
  intro h
  have h₄ : 13/2*z < q := by grind
  have := OrderedRing.mul_lt_mul_of_pos_left h₄ hk0
  grind

/-- The floor error also gives the rounded order in units of m.
The same estimate leaves at least (1−e)k after removing j and 2v. -/
theorem orders {k t z e r j v order : R} (hk : 0 < k) (hz : 0 < z)
    (ht : e ≤ t) (hu : 12*z ≤ e*k) (hr : (1+(t-e)*z)*k ≤ r)
    (hj : j ≤ e*k/4) (hv : v ≤ 3*z) (hcut : r ≤ order*k) :
    (1-e)*k ≤ r-j-2*v ∧ 1+(t-e)*z ≤ order := by
  constructor
  · have h := OrderedRing.mul_nonneg (show 0 ≤ t-e by grind) (Std.le_of_lt hz)
    have := OrderedRing.mul_nonneg h (Std.le_of_lt hk)
    grind
  · apply Std.not_lt.mp
    intro h
    have := OrderedRing.mul_lt_mul_of_pos_right h hk
    grind

/-- Cases (i) and (ii). The loss in k times the decay is at most e z.
The unrounded saving 5 z can be weakened to 4 z uniformly. -/
theorem saving_low {k z e power decay : R} (hk : 0 < k) (hz : 0 < z)
    (he : e ≤ 1/100) (hcase : k ≤ 1/2 - 5*z) (hp : (1-e)*k ≤ power)
    (hd : 1/2 - k - e*z ≤ k*decay) : 4*z ≤ power*decay := by
  have h₁ := OrderedRing.mul_le_mul_of_nonneg_right he (Std.le_of_lt hz)
  have h₂ : 0 ≤ decay := by
    apply Std.not_lt.mp
    intro h
    have := OrderedRing.mul_lt_mul_of_pos_left h hk
    grind
  have h₃ := OrderedRing.mul_le_mul_of_nonneg_right hp h₂
  have h₄ := OrderedRing.mul_le_mul_of_nonneg_right he (show 0 ≤ k*decay by grind)
  grind

/-- Case (iii). The lower endpoint k > 1/2 − 5z is included in
the error bound. The saving approaches (1/2)z as e tends to zero. -/
theorem saving_high {k z e power decay : R} (hz : 0 < z) (hz' : z ≤ e)
    (he : e ≤ 1/100) (hcase : 1/2 - 5*z < k) (hp : (1-e)*k ≤ power)
    (hd : (1-e)*z ≤ decay) : (1/2 - 7*e)*z ≤ power*decay := by
  have h₁ := OrderedRing.mul_le_mul_of_nonneg_left
    (show 1/2-5*e ≤ k by grind) (show 0 ≤ 1-e by grind)
  have he0 : 0 ≤ e := by grind
  have h₂ := OrderedRing.mul_nonneg he0 he0
  have h₃ : 1/2 - 6*e ≤ power := by grind
  have h₄ := OrderedRing.mul_le_mul_of_nonneg_left hd (show 0 ≤ power by grind)
  have h₅ := OrderedRing.mul_le_mul_of_nonneg_right h₃ (show 0 ≤ 1-e by grind)
  have h₆ := OrderedRing.mul_le_mul_of_nonneg_right
    (show 1/2 - 7*e ≤ power*(1-e) by grind) (Std.le_of_lt hz)
  grind

/-- Principal and nonprincipal log bounds with a common slack.
Here d = log 2/H comes from D = 2 exp(t H z). -/
theorem character_bounds {k q d z t e w a power decay : R} (hk : 0 < k)
    (hz : 0 < z) (hz' : z ≤ e) (he : e ≤ 1/100) (hu : 12*z ≤ e*k)
    (hq : k*q = 3*z) (hd : d ≤ e*z) (hw : w ≤ e*z) (ha : a ≤ e*z)
    (ht : t ≤ 2) (ht' : 2/5 ≤ k → t+11*e ≤ 1/2)
    (hp : (1-e)*k ≤ power)
    (hlow : k ≤ 1/2-5*z → q ≤ 1 → 1/2-k-e*z ≤ k*decay)
    (hhigh : 1/2-5*z < k → 49/100 ≤ k → q+d ≤ 7*z → (1-e)*z ≤ decay) :
    d + t*z + w - k*q ≤ -(e*z) ∧
    d + t*z + (w + (1-k)*q) + (a - (1-k)*q) - power*decay ≤ -(e*z) := by
  have h₁ := OrderedRing.mul_le_mul_of_nonneg_right he (Std.le_of_lt hz)
  have h₂ := OrderedRing.mul_le_mul_of_nonneg_right ht (Std.le_of_lt hz)
  constructor
  · grind
  · by_cases h : 1/2-5*z < k
    · obtain ⟨hk', hq'⟩ := modulus_high hz hz' he h hq hd hu
      have h₃ := saving_high hz hz' he h hp (hhigh h hk' hq')
      have h₄ := OrderedRing.mul_le_mul_of_nonneg_right
        (ht' (by grind)) (Std.le_of_lt hz)
      grind
    · have hk' := Std.not_lt.mp h
      have := saving_low hk hz he hk' hp (hlow hk' (modulus_small hk he hu hq))
      grind

/-- Top bands (§4.4). The lower bound on the Markov base is measured
in units of J. This keeps the cross term between the rounded order
and the loss in the base, and pays for the union over pieces. -/
theorem top_band {τ t b z u order base union e : R} (hz : 0 < z) (hz' : z ≤ e)
    (he : e ≤ 1/100) (ht : e ≤ t) (ht' : t ≤ 2) (hb : 0 ≤ b)
    (hslack : 1 + 2*τ + 10*e ≤ b+t) (hr : 1+(t-e)*z ≤ order)
    (hu : 1-2*z ≤ u) (hbase : u+(b-e)*z ≤ base) (hunion : union ≤ e*z) :
    u + (1+2*τ)*z + e*z ≤ order*base - union := by
  have hz0 := Std.le_of_lt hz
  have he0 : 0 ≤ e := by grind
  have h₁ := OrderedRing.mul_le_mul_of_nonneg_right he hz0
  have h₂ := OrderedRing.mul_nonneg hb hz0
  have h₃ : 1-3*e ≤ base := by grind
  have h₄ := OrderedRing.mul_nonneg (show 0 ≤ t-e by grind) hz0
  have h₅ := OrderedRing.mul_le_mul_of_nonneg_left h₃ (show 0 ≤ order-1 by grind)
  have h₆ := OrderedRing.mul_le_mul_of_nonneg_right
    (show (t-e)*z ≤ order-1 by grind) (show 0 ≤ 1-3*e by grind)
  have h₇ := OrderedRing.mul_le_mul_of_nonneg_right
    (show t-e ≤ 2 by grind) (OrderedRing.mul_nonneg he0 hz0)
  have h₈ := OrderedRing.mul_le_mul_of_nonneg_right hslack hz0
  grind

/-- The same order and the same error allowance work in the character
estimate and the tail estimate. The conditions also allow a prescribed
s in (2τ, 1/2), provided e is sufficiently small. -/
theorem piece_bounds {τ s e : R} (hτ : 0 < τ) (he : 0 < e) (he' : e ≤ 1/100)
    (hs : 2*τ + 10*e ≤ s) (hs' : s + 11*e ≤ 1/2)
    (p : Piece R) (h : Inputs p s e) : Bounds p τ e := by
  have hc := h.choice
  have ht : e ≤ p.t := by grind
  have ht' : p.t ≤ 2 := by grind
  obtain ⟨hp, ho⟩ := orders h.k_pos h.z_pos ht h.uniform h.rounded
    h.cancelled h.diagonal h.cutoff
  obtain ⟨hpr, hnp⟩ := character_bounds h.k_pos h.z_pos h.z_small he' h.uniform
    h.modulus h.factor_two h.weight_error h.diag_error ht' (by grind) hp h.low_grh h.high_grh
  have hb := top_band (τ := τ) h.z_pos h.z_small he' ht ht'
    (show 0 ≤ p.b by grind) (by grind) ho h.level h.markov h.pieces
  exact ⟨OrderedRing.mul_pos he h.z_pos, hpr, hnp, hb⟩

/-- Cancellation of U between a level and its tail. Units are arbitrary
provided both logs use the same units. The step error is retained. -/
theorem bin_cost {m u shift c step gain z threshold tail : R}
    (hnext : threshold ≤ m*(u+shift+c) + step)
    (htail : tail ≤ -m*(u+(1+gain)*z)) :
    threshold + tail ≤ m*(shift-(1+gain)*z+c) + step := by
  grind

/-- Transfer the upper-level estimate from one piece to its log bin
cost, in units of J. The m e z reserve survives cancellation. -/
theorem Bounds.bin {τ e : R} {p : Piece R} (h : Bounds p τ e)
    {m shift c step threshold tail : R} (hm : 0 ≤ m)
    (hnext : threshold ≤ m*(p.u+shift+c) + step)
    (htail : tail ≤ -m*(p.order*p.base-p.union)) :
    threshold + tail ≤ m*(shift-(1+(2*τ+e))*p.z+c) + step := by
  have := OrderedRing.mul_le_mul_of_nonneg_left h.top hm
  apply bin_cost (gain := 2*τ+e) hnext
  grind

/-- In §5 the exponent of Z in the lower-level bound is admissible
also at τ = 1/4. The higher levels use the exact target exponent. -/
theorem bin_powers (τ : R) :
    (1 + τ - (3/2 + 1) ≤ -(1+τ) ↔ τ ≤ 1/4) ∧
    1 + τ - (1 + (1+2*τ)) = -(1+τ) := by
  grind

/-- The parameter choice of §6 gives a positive allowance e for each
fixed τ. All three GRH ranges, the top-band estimate, and the lower and
upper powers in §5 use that single allowance. The lower-level power
comparison even retains 64e of slack. -/
theorem v03 (τ : R) (hτ : 0 < τ) (hτ' : τ < 1/4) :
    let s := τ + 1/4
    let e := (1/4-τ)/32
    0 < e ∧ e ≤ 1/100 ∧ 2*τ < s ∧ s < 1/2 ∧
    (∀ p : Piece R, Inputs p s e → Bounds p τ e) ∧
    1 + τ - (3/2 + 1) + 64*e = -(1+τ) ∧
    1 + τ - (1 + (1+2*τ)) = -(1+τ) := by
  dsimp only
  refine ⟨by grind, by grind, by grind, by grind, ?_, by grind, (bin_powers τ).2⟩
  exact piece_bounds hτ (by grind) (by grind) (by grind) (by grind)

/-- In §3.5 let f = log F/H, between zero and log Q/H = 1/8.
The two ranges of the large sieve allow a uniform saving of z/4,
including the principal case f = 0 and the same factor 2 in D. -/
theorem sieve_low {k z f t e d w : R} (hk : 0 < k) (hz : 0 < z)
    (hz' : z ≤ e) (he : e ≤ 1/100) (hu : 12*z ≤ e*k)
    (hcase : k ≤ 1/2-5*z) (hf : 0 ≤ f) (hf' : f ≤ 1/8)
    (ht : t ≤ 2) (ht' : 2/5 ≤ k → t ≤ 1/2) (hd : d ≤ e*z) (hw : w ≤ e*z) :
    d + t*z + w - k/8 + (3*k-1)*f ≤ -(z/4) := by
  have h₁ := OrderedRing.mul_le_mul_of_nonneg_right he (Std.le_of_lt hz)
  have h₂ := OrderedRing.mul_le_mul_of_nonneg_right ht (Std.le_of_lt hz)
  by_cases hs : k < 1/3
  · have h₃ := OrderedRing.mul_le_mul_of_nonneg_right he (Std.le_of_lt hk)
    have h₄ := OrderedRing.mul_nonneg (show 0 ≤ 1-3*k by grind) hf
    grind
  · have h₃ := OrderedRing.mul_le_mul_of_nonneg_left hf' (show 0 ≤ 3*k-1 by grind)
    by_cases hm : 2/5 ≤ k
    · have h₄ := OrderedRing.mul_le_mul_of_nonneg_right (ht' hm) (Std.le_of_lt hz)
      grind
    · grind

end Shell.Exponents
