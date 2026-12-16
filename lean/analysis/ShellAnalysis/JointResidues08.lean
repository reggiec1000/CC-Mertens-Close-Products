import ShellAnalysis.JointData08
import ShellAnalysis.CancelWeight08

/-! # Paper 1, §6.1. The integer estimate used by §6.2

Fix an exponent θ for the moduli and retain a rate σ strictly between
η and θ. The positive gap σ−η pays for the sum over signed offsets. -/
noncomputable section
namespace ShellAnalysis.V08
open Finset V07 Real Filter

def edgePool (K H m : ℝ) : Finset ℕ :=
  (primeCutoff (H/m)).filter fun p => exp ((H/m)*(1-K/log m)) ≤ (p:ℝ)

def jointDivisors (ps : Finset ℕ) (P Q : ℝ) : Finset ℕ :=
  (Icc 1 ⌊Q⌋₊).filter fun d => Q/P < (d:ℝ) ∧ d.primeFactors ⊆ ps

def jointResidue (ps M : Finset ℕ) (k : ℕ) (t : ℤ) : ℝ :=
  ∑ d ∈ M, ∑ b ∈ bandProducts ps k,
    if (b:ZMod d) = (t:ZMod d) ∧ Nat.Coprime b d then bandCoefficient ps 1 k b else 0

/-- The required saving for one shift. Products of k ordered primes
carry the reciprocal of their product, including all repetitions. -/
def ResidueEstimate : Prop :=
  ∀ K l u η C : ℝ, 0 < K → 0 < l → l ≤ u → 0 < η → η < 66/107 → 0 < C →
    ∃ θ σ : ℝ, η < σ ∧ σ < θ ∧ θ < 66/107 ∧ ∀ᶠ H : ℝ in atTop,
      ∀ m : ℕ, ⌈H^(1/3:ℝ)⌉₊ ≤ m → m < ⌊2*H/log H⌋₊ →
        (m:ℝ)*(log H)^2/H ∈ Set.Icc l u →
        ∀ k : ℕ, |(k:ℝ) - m| ≤ C*m/log H →
          ∀ t ∈ signedOffsets (exp (η*m*log H)),
            jointResidue (edgePool K H m)
              (jointDivisors (edgePool K H m) (exp (H/m)) (exp (θ*H))) k t ≤
              (1/log H)^k * exp (-(σ*m*log H))

end ShellAnalysis.V08
