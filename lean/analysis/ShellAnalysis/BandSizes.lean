import Shell.Sizes
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Numerical requirements on the rounded parameters in §3.4.
The loss in the short power, the saving from nonprincipal characters,
and the principal contribution have separate explicit budgets. -/

open Real
namespace ShellAnalysis

structure BandSizes (H : ℝ) (P r ℓ v D : ℕ) : Prop where
  hp : 1 < P
  hr : 1 ≤ r
  hH : 1 ≤ H
  hD : 1 ≤ D
  len : (P:ℝ)^r ≤ exp H * D
  sizes : Shell.Sizes.Tests P (2*P) r ℓ v D
  ell_le : ℓ ≤ r
  order : H / log P ≤ 2 * (r:ℝ)
  short_order : (v:ℝ) ≤ H / log P
  slack : ((ℓ:ℝ) - v) * log P ≤ 10*(r:ℝ)
  principal : log (D:ℝ) ≤ (ℓ:ℝ) * log H
  decay : ∀ j u : ℕ, j+u = r → P^j ≤ 2^j*D →
    log (D:ℝ) ≤ (↑(u-2*v):ℝ) * (log P/2 - log (((ℓ:ℝ)+1)*log P))

end ShellAnalysis
