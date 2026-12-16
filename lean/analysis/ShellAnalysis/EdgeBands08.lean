import ShellAnalysis.EdgeJoint08
import ShellAnalysis.CoverData

/-! # Paper 1, §6.2. Prime bands and the mixed-moment hypothesis

The grid and leading variances are fixed before the tolerance for the
coefficients is chosen. The polynomials can vary with the block and level.
The coefficients include the sign and any attenuation, excluding p^(-1/2).
-/
noncomputable section
namespace ShellAnalysis.V08
open Real Set Filter

structure EdgeGrid (n : ℕ) where
  K : ℝ
  pos : 0 < K
  left : Fin n → ℝ
  right : Fin n → ℝ
  start : ∀ i, 0 ≤ left i
  width : ∀ i, left i < right i
  stop : ∀ i, right i ≤ K
  separate : Pairwise (fun i j => Disjoint (Ico (left i) (right i)) (Ico (left j) (right j)))
  cover : ∀ z ∈ Ico 0 K, ∃ i, z ∈ Ico (left i) (right i)

variable {n : ℕ}

def edgePrimes (G : EdgeGrid n) (H m : ℝ) (i : Fin n) : Finset ℕ :=
  (primeCutoff (H/m)).filter fun p =>
    log m * (1 - log p/(H/m)) ∈ Ico (G.left i) (G.right i)

def edgePoly (G : EdgeGrid n) (H m : ℝ) (β : ℕ → ℂ) (i : Fin n) (t : ℝ) :=
  ∑ p ∈ edgePrimes G H m i, scaled β p * wave p t

theorem continuous_edgePoly (G : EdgeGrid n) (H m : ℝ) (β : ℕ → ℂ) (i : Fin n) :
    Continuous (edgePoly G H m β i) := by
  unfold edgePoly wave
  fun_prop

def BandFit (G : EdgeGrid n) (D : Fin n → ℝ) (B δ H m : ℝ) (β : ℕ → ℂ) : Prop :=
  (∀ i, ∀ p ∈ edgePrimes G H m i, ‖β p‖ ≤ B) ∧
  ∀ i, |log m * (∑ p ∈ edgePrimes G H m i, ‖β p‖^2/(p:ℝ)) - D i| ≤ δ

/-- Uniform version of the mixed-moment estimate needed for integer levels.
The tolerance δ in the variance can depend on the allowed exponential
error ρ. The order window and every endpoint of the grid are fixed first. -/
def MixedMoments : Prop :=
  ∀ (n : ℕ) (G : EdgeGrid n) (D : Fin n → ℝ), (∀ i, 0 < D i) →
    ∀ B l u η C ρ : ℝ, 0 < B → 0 < l → l ≤ u → 0 < η → η < 66/107 →
    0 < C → 0 < ρ → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ H : ℝ in atTop,
      ∀ T : ℝ, 0 < T → log T = H →
      ∀ m : ℕ, ⌈H^(1/3:ℝ)⌉₊ ≤ m → m < ⌊2*H/log H⌋₊ →
        (m:ℝ)*(log H)^2/H ∈ Icc l u →
        ∀ β : ℕ → ℂ, BandFit G D B δ H m β →
          JointMoment T m η C ρ G.left D (edgePoly G H m β)

end ShellAnalysis.V08
