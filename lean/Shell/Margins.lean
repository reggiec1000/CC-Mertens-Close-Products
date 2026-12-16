import Std

/-!
# Exponent comparisons for the close-products argument

The variables here are rational bounds on the normalized exponents in the
v02 draft. In particular, `z` bounds V/J and `e` is an explicit error budget.
The estimates producing these bounds (prime sums, asymptotics, contours)
are separate mathematical inputs. Section numbers refer to the draft.
-/

namespace Shell.Margins

/-- The strict constraints on the moment order in the main proof. -/
theorem main_range (τ : Rat) :
    (0 < τ ∧ τ < 1/4) ↔ (0 < τ ∧ ∃ s : Rat, 2*τ < s ∧ s < 1/2) := by
  constructor
  · intro h
    exact ⟨h.1, τ + 1/4, by grind⟩
  · grind

/-- The analogous interval for the proof without the large sieve. -/
theorem short_range (τ : Rat) :
    (0 < τ ∧ τ < 1/10) ↔ (0 < τ ∧ ∃ s : Rat, 2*τ < s ∧ s < 1/5) := by
  constructor
  · intro h
    exact ⟨h.1, τ + 1/10, by grind⟩
  · grind

/-- In (3.5), 0 ≤ f ≤ w denotes 0 ≤ log F ≤ log Q in common units.
The two endpoint exponents suffice even when the slope changes sign. -/
theorem conductor_loss (k f w : Rat) (hf : 0 ≤ f) (hfw : f ≤ w) :
    -k*w + (3*k - 1)*f ≤ -w * min k (1 - 2*k) := by
  rw [Rat.min_def]
  split
  · have := Rat.mul_nonneg (show 0 ≤ 1 - 3*k by grind) hf
    grind
  · have := Rat.mul_nonneg (show 0 ≤ 3*k - 1 by grind) (show 0 ≤ w - f by grind)
    grind

/-- Section 3.4, case (i), in units of H. The condition 24 z ≤ k
follows eventually from the lower bound on k. The principal case is f = 0. -/
theorem small_k (k s z f e : Rat)
    (hz : 0 < z) (hz' : z ≤ 1/120) (hk : 24*z ≤ k) (hk' : k < 2/5)
    (hs : s ≤ 2) (hf : 0 ≤ f) (hf' : f ≤ 1/8) (he : e ≤ z/2) :
    s*z + (-k*(1/8) + (3*k-1)*f) + e ≤ -z/2 := by
  have h := conductor_loss k f (1/8) hf hf'
  have := Rat.mul_le_mul_of_nonneg_right hs (show 0 ≤ z by grind)
  rw [Rat.min_def] at h
  split at h <;> grind

/-- Section 3.4, case (ii), in units of H. -/
theorem middle_k (k s z f e : Rat)
    (hz : 0 < z) (hk : 2/5 ≤ k) (hk' : k ≤ 1/2 - 5*z)
    (hs : s < 1/2) (hf : 0 ≤ f) (hf' : f ≤ 1/8) (he : e ≤ z/4) :
    s*z + (-k*(1/8) + (3*k-1)*f) + e ≤ -z/2 := by
  have h := conductor_loss k f (1/8) hf hf'
  have := Rat.mul_lt_mul_of_pos_right hs hz
  rw [Rat.min_def] at h
  split at h <;> grind

/-- Section 3.5. The remaining power divided by H/J is at least
1/2 - e. The negative log of the GRH bound divided by V is at least 1 - e.
Their product is the saving in units of HV/J. -/
theorem extracted_saving (e power decay : Rat) (he : 0 ≤ e) (he' : e ≤ 1/2)
    (hp : 1/2 - e ≤ power) (hd : 1 - e ≤ decay) :
    1/2 - 2*e ≤ power * decay := by
  have h₁ := Rat.mul_nonneg (show 0 ≤ power - (1/2 - e) by grind)
    (show 0 ≤ decay by grind)
  have h₂ := Rat.mul_nonneg (show 0 ≤ 1/2 - e by grind)
    (show 0 ≤ decay - (1 - e) by grind)
  have h₃ := Rat.mul_nonneg he he
  grind

/-- Section 3.5, case (iii), in units of HV/J. The same positive
error budget e controls the conductor, extracted factors and overhead. -/
theorem last_range (k s f power decay e : Rat) (he : 0 < e)
    (hslack : s + 8*e ≤ 1/2) (hs : 0 < s)
    (hk : 1/2 - e ≤ k) (hk' : k ≤ 1/2 + e)
    (hf : 0 ≤ f) (hf' : f ≤ 2)
    (hp : 1/2 - e ≤ power) (hd : 1 - e ≤ decay) :
    s - 2*k + e ≤ -e ∧
    s + (-k*2 + (3*k-1)*f) - power*decay + e ≤ -e := by
  have h₁ := conductor_loss k f 2 hf hf'
  have h₂ := extracted_saving e power decay (by grind) (by grind) hp hd
  rw [Rat.min_def] at h₁
  split at h₁ <;> grind

/-- Section 3.6 below the split at 0.49. The principal exponent uses
HV/J as unit. The second inequality is in units of H, with all
lower-order costs bounded by e. -/
theorem short_low (k s e : Rat) (hk : k ≤ 49/100)
    (hs : s ≤ 2) (he : e ≤ 1/200) :
    s - 3 + e ≤ -1/2 ∧ -(1/2 - k) + e ≤ -1/200 := by
  grind

/-- Section 3.6 above the split at 0.49. Both exponents are in units of HV/J. -/
theorem short_high (k s e : Rat) (hk : 49/100 < k)
    (hs : s < 1/5) (he : e ≤ 1/200) :
    s - k/2 + e ≤ -1/25 ∧ s + (1-k)/2 - k + e ≤ -3/100 := by
  grind

/-- Section 4.4. Here r is the rounded moment order divided by m,
base is the negative log of the Markov base divided by J, u = U/J,
z = V/J. Use b = 1 for k ≥ 2/5 and b = 0 for the wider bands.
The input inequalities allow an order loss of e*z and a base loss
of e*z. The conclusion keeps the product of those errors. -/
theorem band_product (s b z u r base e : Rat)
    (hz : 0 < z) (he : 0 ≤ e) (he' : e ≤ 1) (hs : e ≤ s) (hs' : s ≤ 2)
    (hr : 1 + (s-e)*z ≤ r) (hb : 1-e ≤ base)
    (hbase : u + (b-e)*z ≤ base) :
    u + (b+s-4*e)*z ≤ r*base := by
  have h₀ := Rat.mul_nonneg (show 0 ≤ s-e by grind) (show 0 ≤ z by grind)
  have h₁ := Rat.mul_nonneg (show 0 ≤ r - 1 by grind) (show 0 ≤ base - (1-e) by grind)
  have h₂ := Rat.mul_nonneg (show 0 ≤ r - 1 - (s-e)*z by grind) (show 0 ≤ 1-e by grind)
  have h₃ := Rat.mul_nonneg (show 0 ≤ 2-s+e by grind) (Rat.mul_nonneg he (show 0 ≤ z by grind))
  grind

/-- The two local choices (s,1) and (2,0) give the stronger line of
(4.1) with a further e*z for the union over pieces. -/
theorem top_band (τ s b z u r base e : Rat)
    (hτ : 0 < τ) (hz : 0 < z) (he : 0 < e) (he' : e ≤ 1/10)
    (hchoice : (b = 1 ∧ 2*τ + 5*e ≤ s ∧ s < 1/2) ∨
               (b = 0 ∧ s = 2 ∧ τ ≤ 1/4))
    (hr : 1 + (s-e)*z ≤ r) (hb : 1-e ≤ base)
    (hbase : u + (b-e)*z ≤ base) :
    u + (1+2*τ)*z + e*z ≤ r*base := by
  have h := band_product s b z u r base e hz (by grind) (by grind)
    (by grind) (by grind) hr hb hbase
  have := Rat.mul_le_mul_of_nonneg_right
    (show 1 + 2*τ + e ≤ b+s-4*e by grind) (show 0 ≤ z by grind)
  grind

/-- Section 5, comparison of powers of Z. The lower-level estimate is
admissible even at the endpoint, the upper-level bound uses the full budget. -/
theorem bin_powers (τ : Rat) :
    (1 + τ - 5/2 ≤ -(1+τ) ↔ τ ≤ 1/4) ∧
    1 + τ - (2+2*τ) = -(1+τ) := by
  grind

/-- Section 5, costing a bin after using a tail bound. The arguments
threshold, cost and loss are scaled by the same positive factor. -/
theorem bin_cost (m u v shift gain c step threshold tail : Rat)
    (hnext : threshold ≤ m*(u+shift+c) + step)
    (htail : tail ≤ -m*(u+(1+gain)*v)) :
    threshold + tail ≤ m*(shift-(1+gain)*v+c) + step := by
  grind

/-- The draft's main choice leaves a single positive budget e that
works simultaneously in the exponent tests of §§3.5, 4.4 and 5. -/
theorem main_budget (τ : Rat) (hτ : 0 < τ) (hτ' : τ < 1/4) :
    let s := τ + 1/4
    let e := (1/4-τ)/8
    0 < e ∧ e ≤ 1/10 ∧ 0 < s ∧ s < 1/2 ∧ s + 8*e ≤ 1/2 ∧
    2*τ + 5*e ≤ s ∧ 1 + τ - 5/2 ≤ -(1+τ) := by
  grind

/-- The corresponding choice for §§3.6, 4.4 and 5. -/
theorem short_budget (τ : Rat) (hτ : 0 < τ) (hτ' : τ < 1/10) :
    let s := τ + 1/10
    let e := (1/10-τ)/20
    0 < e ∧ e ≤ 1/200 ∧ 0 < s ∧ s < 1/5 ∧
    2*τ + 5*e ≤ s ∧ 1 + τ - 5/2 ≤ -(1+τ) := by
  grind

end Shell.Margins
