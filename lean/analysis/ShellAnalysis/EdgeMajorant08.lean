import ShellAnalysis.EdgeBands08
import ShellAnalysis.EdgeVariance08
import ShellAnalysis.EdgeShort08

/-! # Paper 1, §§6–7 and §8.3. Deterministic band data

Every local variance below is the integral of the actual profile. The
construction hypothesis includes the leading coefficient and variance
estimates and the short-band scalar budgets. There are no probability
or mixed-moment estimates in this hypothesis. -/
noncomputable section
namespace ShellAnalysis.V08
open Real Filter Set

variable {n : ℕ}

def gridVariance (G : EdgeGrid n) (i : Fin n) := gammaBand (G.left i) (G.right i)

theorem gridVariance_pos (G : EdgeGrid n) (i : Fin n) : 0 < gridVariance G i :=
  gammaBand_pos (G.start i) (G.width i)

theorem gridVariance_sum (G : EdgeGrid n) {ρ : ℝ} (hw : ∀ i, G.right i - G.left i ≤ ρ) :
    (∑ i, exp (-G.left i)*gridVariance G i) ≤ exp ρ*gammaVariance := by
  refine gammaBand_sum G.start ?_ hw
  intro i j h
  exact (G.separate h).mono Ioo_subset_Ico_self Ioo_subset_Ico_self

/-- Pointwise majorization on the block, including a reserve for the
higher powers. P is the edge polynomial and F is the short remainder. -/
def Dominates (T Y m ρ : ℝ) (P : Fin n → ℝ → ℂ) (F : ℝ → ℂ) : Prop :=
  ∀ t ∈ Icc T (2*T), zetaLog (1/2+1/Y) t ≤
    m*(log m + log (Y/log T) + gammaCost + ρ/2) + ‖F t‖ + ‖∑ i, P i t‖

theorem Dominates.cover {T Y m ρ : ℝ} {P : Fin n → ℝ → ℂ} {F : ℝ → ℂ}
    (h : Dominates T Y m ρ P F) (t : ℝ) (ht : t ∈ Icc T (2*T))
    (he : m*(log m + log (Y/log T) + 2 + gammaCost) < zetaLog (1/2+1/Y) t) :
    ρ*m/2 < ‖F t‖ ∨ (2-ρ)*m ≤ ‖∑ i, P i t‖ := by
  rcases lt_or_ge (ρ*m/2) ‖F t‖ with hf|hf
  · exact Or.inl hf
  · exact Or.inr (by linarith only [hf,h t ht,he])

/-- The grid, the coefficient bound B and the number of edge bands are
fixed before the variance tolerance δ. The short-polynomial majorant
constant A is supplied by the Fourier construction. -/
def BandConstruction : Prop :=
  ∀ b η : ℝ, 0 < b → b ≤ 1 → 0 < η → η < 66/107 →
    ∀ l u ρ A : ℝ, 0 < l → l ≤ u → 0 < ρ → ρ ≤ 1/2 → 0 < A →
    ∃ (n : ℕ) (G : EdgeGrid n) (B : ℝ), 0 < B ∧ (∀ i, G.right i - G.left i ≤ ρ) ∧
      ∀ δ : ℝ, 0 < δ → ∀ᶠ x : ℝ in atTop,
        let Y := sharpHeight b x
        ∀ T : ℝ, 0 < T → (log x)^(1/3:ℝ) ≤ log T → log T ≤ 2*log x+1 →
          let H := log T
          ∀ m : ℕ, ⌈H^(1/3:ℝ)⌉₊ ≤ m → m < ⌊2*H/log H⌋₊ →
            (m:ℝ)*(log H)^2/H ∈ Icc l u → Y/(H*log H) ∈ Icc l u →
            ∃ (β : ℕ → ℂ) (F : ℝ → ℂ), BandFit G (gridVariance G) B δ H m β ∧
              ShortRemainder A T m ρ (edgeRate gammaVariance η 0 H m) F ∧
              Dominates T Y m ρ (edgePoly G H m β) F

end ShellAnalysis.V08
