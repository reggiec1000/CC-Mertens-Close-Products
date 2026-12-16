import ShellAnalysis.CloseProducts

/-!
# The prime estimates used in one band

All six estimates share a constant C. The normalization of the
nonprincipal estimate uses log(2d) ≤ (ℓ+1) log P for d ≤ P^ℓ.
-/

namespace ShellAnalysis
open Real Shell Shell.Examples Shell.FixedModulus ShellAnalysis.CloseProducts

structure PrimeEstimates (P ℓ : ℕ) (k H C : ℝ) where
  S : Smooth ℝ P (2*P)
  prime_count : ((primes P).length : ℝ) ≤ C * P / log P
  major : Shell.Finite.total S.ps S.w ≤ C * P / log P
  squares : Shell.Finite.total S.ps (fun p => S.w p ^ 2) ≤ C * P / log P
  nonprincipal : ∀ d ∈ products P ℓ, ∀ χ : DirichletCharacter ℂ d, χ ≠ 1 →
    ‖Characters.charSum S χ‖ ≤ (C * P / log P) * ((((ℓ : ℝ) + 1) * log P) / √P)
  euler : Rankin.euler (primes P) (rank (1-k)) ≤ exp (C * H / log P)
  mass : ∀ d ∈ products P ℓ, 1 / (d.totient : ℝ) ≤ (4 / (P : ℝ)) ^ ℓ

end ShellAnalysis
