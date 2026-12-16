import ShellAnalysis.Paper2Upper
import ShellAnalysis.Paper2Divisor
import ShellAnalysis.Paper2Modular
import ShellAnalysis.Paper2Products

/-!
# From Paper 2 to Paper 1

The first statements isolate the specialization ProductEstimate used in
the application. The final statements derive it from the external input
Bourgain and carry that hypothesis through to the critical character sum.
-/
noncomputable section
namespace ShellAnalysis.Paper2
open Real Filter Finset V07 V08

/-- Paper 2, Corollary 3 on [3/2,3], including subsets. -/
theorem energy_of_products (h : ProductEstimate) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ X : ℝ in atTop, ∀ P : ℝ, 1 < P →
      3/2 ≤ log P / log (log X) → log P / log (log X) ≤ 3 →
      ∀ A : Finset ℕ, (∀ n ∈ A, SmoothTo X P n) →
        V07.energy A ≤ (psi X P:ℝ)^3 * X^(-ρ) :=
  corollary3 (divisor_closed h) smooth_count

/-- The complete input to the critical character estimate in Paper 1. -/
theorem smooth_of_products (h : ProductEstimate) : SmoothInput :=
  smooth_input (divisor_closed h) smooth_count

/-- Paper 1, Proposition 3.1 from the specified instance of Paper 2, Theorem 1. -/
theorem paper1_character_moment (h : ProductEstimate) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1/4 ∧ ∀ᶠ H : ℝ in atTop,
      let J := log H
      ∀ a : ℝ, 0 < a → |J/a - 1/2| ≤ 1/10 → ∀ ps : Finset ℕ,
      (∀ p ∈ ps, Nat.Prime p ∧ exp (a*(1-4/J)) ≤ (p:ℝ) ∧ (p:ℝ) ≤ exp a) →
      let v := ⌊H/(4*a)⌋₊
      let D := bandProducts ps ⌊(1-θ)*(v : ℝ)⌋₊
      ∀ u : ℕ, 2*v ≤ u → u ≤ 6*v → bandMoment ps D J u ≤ ((exp a)^v)^(-θ/5) :=
  proposition31 (smooth_of_products h)

/-- Includes the cancellation sum of Paper 1, §4.2 with the same θ. -/
theorem paper1_critical (h : ProductEstimate) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1/4 ∧ ∀ᶠ H : ℝ in atTop,
      let J := log H
      ∀ a : ℝ, 0 < a → |J/a - 1/2| ≤ 1/10 → ∀ ps : Finset ℕ,
      (∀ p ∈ ps, Nat.Prime p ∧ exp (a*(1-4/J)) ≤ (p:ℝ) ∧ (p:ℝ) ≤ exp a) →
      ∀ E : ℝ, 0 ≤ E → E ≤ criticalLambda θ * (J/a) * H →
      let v := ⌊H/(4*a)⌋₊
      let X := (exp a)^v
      let r := ⌊(H+E)/a⌋₊
      let I := (range (r+1)).filter fun c : ℕ => (c : ℝ) * (a * (1 - 4/J)) ≤ E
      let D := bandProducts ps ⌊(1-θ)*(v : ℝ)⌋₊
      let ω := ∑ p ∈ ps, 1 / (p : ℝ)
      (∀ u : ℕ, 2*v ≤ u → u ≤ 6*v → bandMoment ps D J u ≤ X ^ (-θ/5)) ∧
      4 * (r.factorial : ℝ) *
        (∑ c ∈ I, (r.choose c : ℝ) * ω^c * exp E * (1/J)^(r-c) * bandMoment ps D J (r-c)) ≤
        4 * (r.factorial : ℝ) * ((ω + 1/J)^r * exp (-(θ/5)*H/8)) :=
  uniform_critical (smooth_of_products h)

/-- Theorem 2 on [1/3,2/3] from Bourgain, via Theorem 1. -/
theorem divisor_of_bourgain (h : Bourgain) : DivisorClosed :=
  divisor_closed (product_estimate h)

/-- Paper 1's entire smooth-number input from Bourgain. -/
theorem smooth_of_bourgain (h : Bourgain) : SmoothInput :=
  smooth_of_products (product_estimate h)

/-- Paper 2, Corollary 3 for every subset in the range required by Paper 1. -/
theorem energy_of_bourgain (h : Bourgain) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ X : ℝ in atTop, ∀ P : ℝ, 1 < P →
      3/2 ≤ log P / log (log X) → log P / log (log X) ≤ 3 →
      ∀ A : Finset ℕ, (∀ n ∈ A, SmoothTo X P n) →
        V07.energy A ≤ (psi X P:ℝ)^3 * X^(-ρ) :=
  energy_of_products (product_estimate h)

/-- Paper 1, Proposition 3.1, with Bourgain as the only external input. -/
theorem paper1_character_of_bourgain (h : Bourgain) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1/4 ∧ ∀ᶠ H : ℝ in atTop,
      let J := log H
      ∀ a : ℝ, 0 < a → |J/a - 1/2| ≤ 1/10 → ∀ ps : Finset ℕ,
      (∀ p ∈ ps, Nat.Prime p ∧ exp (a*(1-4/J)) ≤ (p:ℝ) ∧ (p:ℝ) ≤ exp a) →
      let v := ⌊H/(4*a)⌋₊
      let D := bandProducts ps ⌊(1-θ)*(v : ℝ)⌋₊
      ∀ u : ℕ, 2*v ≤ u → u ≤ 6*v → bandMoment ps D J u ≤ ((exp a)^v)^(-θ/5) :=
  paper1_character_moment (product_estimate h)

/-- Paper 1, §4.2, with the same saving in both conclusions. -/
theorem paper1_critical_of_bourgain (h : Bourgain) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1/4 ∧ ∀ᶠ H : ℝ in atTop,
      let J := log H
      ∀ a : ℝ, 0 < a → |J/a - 1/2| ≤ 1/10 → ∀ ps : Finset ℕ,
      (∀ p ∈ ps, Nat.Prime p ∧ exp (a*(1-4/J)) ≤ (p:ℝ) ∧ (p:ℝ) ≤ exp a) →
      ∀ E : ℝ, 0 ≤ E → E ≤ criticalLambda θ * (J/a) * H →
      let v := ⌊H/(4*a)⌋₊
      let X := (exp a)^v
      let r := ⌊(H+E)/a⌋₊
      let I := (range (r+1)).filter fun c : ℕ => (c : ℝ) * (a * (1 - 4/J)) ≤ E
      let D := bandProducts ps ⌊(1-θ)*(v : ℝ)⌋₊
      let ω := ∑ p ∈ ps, 1 / (p : ℝ)
      (∀ u : ℕ, 2*v ≤ u → u ≤ 6*v → bandMoment ps D J u ≤ X ^ (-θ/5)) ∧
      4 * (r.factorial : ℝ) *
        (∑ c ∈ I, (r.choose c : ℝ) * ω^c * exp E * (1/J)^(r-c) * bandMoment ps D J (r-c)) ≤
        4 * (r.factorial : ℝ) * ((ω + 1/J)^r * exp (-(θ/5)*H/8)) :=
  paper1_critical (product_estimate h)

end ShellAnalysis.Paper2
