import ShellAnalysis.SharpEdgeCost08
import ShellAnalysis.SharpMoment08

/-! # Paper 1, eq. (admissible) of §8.1

Only integer levels in the summation are needed. The tolerance in the
rate is uniform on each fixed compact rectangle. Stating the inequality
for Lebesgue mass also covers an empty exceptional set. -/
noncomputable section
namespace ShellAnalysis.V08
open Real Filter Set MeasureTheory

def EdgeTail (b A v η : ℝ) : Prop :=
  ∀ l u ε : ℝ, 0 < l → l ≤ u → 0 < ε → ∀ᶠ x : ℝ in atTop,
    let Y := sharpHeight b x
    ∀ T : ℝ, 0 < T → (log x)^(1/3:ℝ) ≤ log T → log T ≤ 2*log x+1 →
      let H := log T
      ∀ m : ℕ, ⌈H^(1/3:ℝ)⌉₊ ≤ m → m < ⌊2*H/log H⌋₊ →
        (m:ℝ)*(log H)^2/H ∈ Icc l u → Y/(H*log H) ∈ Icc l u →
        (volume.restrict (Icc T (2*T))).real
          {t | (m:ℝ)*(log m + log (Y/H) + 2 + A) < zetaLog (1/2+1/Y) t} ≤
            T * exp (-edgeRate v η ε H m)

/-- The sharp probability estimate for the profile of §8.3.
EdgeTransfer08 derives this from mixed moments and the band construction. -/
def ProfileTail : Prop :=
  ∀ b η : ℝ, 0 < b → b ≤ 1 → 0 < η → η < 66/107 →
    EdgeTail b gammaCost gammaVariance η

end ShellAnalysis.V08
