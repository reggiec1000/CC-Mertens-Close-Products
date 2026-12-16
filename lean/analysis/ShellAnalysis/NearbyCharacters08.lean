import ShellAnalysis.CancelWeight08
import ShellAnalysis.ReducedMoment08
import ShellAnalysis.Critical08

/-! # Paper 1, §§4.1–4.2. From unequal products to the critical saving

Both orientations of a nonzero shift give the factor 2. This is the
only numerical factor needed before applying the character estimate.
-/
noncomputable section
namespace ShellAnalysis.V08
open Finset Real ShellAnalysis.V07

/-- The §4.1 congruence reduction for any covering family of moduli.
Each eligible second product only needs one divisor in M. -/
theorem nearby_characters (ps M : Finset ℕ) (r : ℕ) {a J E : ℝ}
    (hj : 0 < J)
    (hp : ∀ p ∈ ps, Nat.Prime p ∧ exp (a*(1-4/J)) ≤ (p:ℝ) ∧ (p:ℝ) ≤ exp a)
    (hm : ∀ d ∈ M, 0 < d)
    (hc : ∀ c ∈ cancelLengths r (a*(1-4/J)) E,
      ∀ m ∈ bandProducts ps (r-c), ∃ d ∈ M, d ∣ m) :
    nearbyWeight ps r (exp E) ≤
      2 * (∑ c ∈ cancelLengths r (a*(1-4/J)) E,
        (r.choose c:ℝ) * (∑ p ∈ ps, 1/(p:ℝ))^c * exp E *
          (1/J)^(r-c) * bandMoment ps M J (r-c)) := by
  refine (cancel_weight ps r hp).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun c h => ?_
  have hw : 0 ≤ ∑ p ∈ ps, 1/(p:ℝ) := sum_nonneg fun _ _ => by positivity
  refine (mul_le_mul_of_nonneg_left (coprime_moment ps (r-c) hj (exp_pos E).le M hm (hc c h))
    (by positivity)).trans_eq ?_
  ring

/-- The exact cancellation sum in §4.2 controls the original weighted
pair count. No unproved estimate for individual congruences is needed. -/
theorem critical_pair_bound (ps : Finset ℕ) {H a J E θ : ℝ}
    (ha : 0 < a) (hj : 20 ≤ J) (hh : 20*a ≤ H) (ht : 0 < θ)
    (hk : |J/a - 1/2| ≤ 1/10) (he : 0 ≤ E)
    (he' : E ≤ criticalLambda θ * (J/a) * H)
    (hp : ∀ p ∈ ps, Nat.Prime p ∧ exp (a*(1-4/J)) ≤ (p:ℝ) ∧ (p:ℝ) ≤ exp a) :
    let r := ⌊(H+E)/a⌋₊
    let I := cancelLengths r (a*(1-4/J)) E
    let v := ⌊H/(4*a)⌋₊
    let M := bandProducts ps ⌊(1-θ)*(v:ℝ)⌋₊
    let w := ∑ p ∈ ps, 1/(p:ℝ)
    4 * (r.factorial : ℝ) *
      (∑ c ∈ I, (r.choose c : ℝ) * w^c * exp E * (1/J)^(r-c) * bandMoment ps M J (r-c)) ≤
      4 * (r.factorial : ℝ) * ((w + 1/J)^r * exp (-(θ/5)*H/8)) →
    nearbyWeight ps r (exp E) ≤ 2 * ((w + 1/J)^r * exp (-(θ/5)*H/8)) := by
  intro r I v M w hsum
  have hj' : 0 < J := by linarith
  have hm : ∀ d ∈ M, 0 < d := fun _ hd => band_pos (fun p h => (hp p h).1) hd
  have hc : ∀ c ∈ I, ∀ m ∈ bandProducts ps (r-c), ∃ d ∈ M, d ∣ m := by
    intro c h m hmem
    have hu := (critical_orders ha hj hh ht hk he he' (c := c) (mem_filter.mp h).2).2.2
    exact band_prefix hmem hu.le
  have hfac : 0 < 4 * (r.factorial:ℝ) := by positivity
  exact (nearby_characters ps M r hj' hp hm hc).trans
    (mul_le_mul_of_nonneg_left (le_of_mul_le_mul_left hsum hfac) (by norm_num))

end ShellAnalysis.V08
