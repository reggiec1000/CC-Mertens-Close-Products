import ShellAnalysis.Fourier

/-!
# A finite-parameter implication for Proposition 3.1

The hypotheses concern smoothing, character sums and scalar estimates only.
The conclusion is an integral of the complex prime polynomial for arbitrary
coefficients bounded by one. The maximum normalized cost R is shared by the
prime count and every cancellation length.
-/

noncomputable section
open Set MeasureTheory Real
open Shell Shell.Examples Shell.FixedModulus Shell.CloseMoment Shell.Aggregate
open ShellAnalysis.CloseProducts
namespace ShellAnalysis

/-- Data for one band and its order r. There is no large-T claim in this structure. -/
structure Band (P r : ℕ) (T R : ℝ) where
  L : ℕ
  ℓ : ℕ
  v : ℕ
  D : ℕ
  S : Smooth ℝ P L
  β : ℝ
  X : ℝ
  M : ℝ
  ρ : ℝ
  C : ℝ
  E : ℝ
  K : ℝ
  hp : 1 < P
  hr : 1 ≤ r
  hR : 0 ≤ R
  len : (P:ℝ)^r ≤ T*(D:ℝ)
  sizes : Sizes.Tests P L r ℓ v D
  hβ : 0 < β
  euler : Rankin.euler (primes P) (rank β) ≤ K
  major : Shell.Finite.total S.ps S.w ≤ X
  squares : Shell.Finite.total S.ps (fun p => S.w p ^ 2) ≤ C
  save : cutoff P ℓ β * ((Multiplicity.factorial v : ℝ) * C ^ v) ≤ E
  mass : ∀ d ∈ products P ℓ, 1 / (d.totient : ℝ) ≤ ρ
  nonprincipal : ∀ d ∈ products P ℓ, ∀ χ : DirichletCharacter ℂ d,
      χ ≠ 1 → ‖Characters.charSum S χ‖ ≤ M
  hX : 0 ≤ X
  hM : 0 ≤ M
  hρ : 0 ≤ ρ
  hK : 0 ≤ K
  prime_count : ((primes P).length : ℝ) ≤ R * P / log P
  scalar : ∀ j u : ℕ, j+u = r → P^j ≤ 2^j * D →
    ((primes P).length : ℝ)^j * (D * envelope X M ρ (cutoff P ℓ β) E K u v) ≤
      (R * P / log P)^r

private theorem count_cast (xs : List (List ℕ × List ℕ)) :
    Shell.Finite.total xs (fun _ => (1:ℝ)) = xs.length := by
  induction xs with
  | nil => simp [Shell.Finite.total]
  | cons x xs ih => rw [Shell.Finite.total_cons, ih, List.length_cons, Nat.cast_succ, add_comm]

private theorem factorial_eq (r : ℕ) : Multiplicity.factorial r = r.factorial := by
  induction r with
  | zero => rfl
  | succ r ih => rw [Multiplicity.factorial, ih, Nat.factorial_succ]

variable {P r : ℕ} {T R A : ℝ}

theorem Band.count (b : Band P r T R) :
    ((closePairs P r b.D).length : ℝ) ≤
      (r.factorial : ℝ) * (6 * (R * P / log P)) ^ r := by
  have nd : (closePairs P r b.D).Nodup :=
    List.Nodup.sublist List.filter_sublist (square_nodup P r)
  have hp : 1 < (P:ℝ) := Nat.one_lt_cast.mpr b.hp
  have hr := b.hR
  have hl := log_pos hp
  have h := CloseProducts.weighted b.S b.hp b.sizes b.hβ b.euler b.major b.squares
    b.save b.mass b.nonprincipal b.hX b.hM b.hρ b.hK (by positivity) b.scalar
    _ nd (fun _ h => h) (fun _ => 1) (show (0:ℝ) ≤ 1 by norm_num) (fun _ _ => le_rfl)
  rw [count_cast, one_mul, factorial_eq] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have htwo : (1:ℝ) ≤ 2^r := one_le_pow₀ (by norm_num)
  have hthree : (3:ℝ) ≤ 3^r := by
    simpa using pow_le_pow_right₀ (show (1:ℝ) ≤ 3 by norm_num) b.hr
  have hs : (1:ℝ) + 2*2^r ≤ 6^r := by
    rw [show (6:ℝ) = 3*2 by norm_num, mul_pow]
    exact (show (1:ℝ) + 2*2^r ≤ 3*2^r by linarith).trans
      (mul_le_mul_of_nonneg_right hthree (by positivity))
  refine (add_le_add (pow_le_pow_left₀ (by positivity) b.prime_count r) le_rfl).trans ?_
  rw [mul_pow 6, ← one_add_mul]
  exact mul_le_mul_of_nonneg_right hs (by positivity)

/-- A fixed choice of the majorant constant A works for every finite band
satisfying the indicated estimates, even when P^r exceeds T. -/
theorem prime_moment {μ : Measure ℝ} [IsFiniteMeasure μ] (ha : 0 < A)
    (ht : 0 < T) (h : Majorant μ A T) (d : Band P r T R)
    (b : ℕ → ℂ) (hb : ∀ p ∈ primes P, ‖b p‖ ≤ 1) :
    (∫ t in Icc T (2*T),
      ‖∑ p ∈ (primes P).toFinset, b p / (p : ℂ) ^ ((1:ℂ)/2 + (t:ℂ)*Complex.I)‖^(2*r)) / T
      ≤ (r.factorial:ℝ) * (12 * max A 1 * R / log P)^r := by
  simp_rw [← poly_scaled]
  have hp : 1 < (P:ℝ) := Nat.one_lt_cast.mpr d.hp
  have hp' : 0 < (P:ℝ) := zero_lt_one.trans hp
  have hl := log_pos hp
  have hr := d.hR
  have hA : A ≤ (max A 1)^r := (le_max_left A 1).trans (by
    simpa using pow_le_pow_right₀ (le_max_right A (1:ℝ)) d.hr)
  apply (localized (scaled b) (norm_scaled_le b hb) ht d.len h).trans
  refine (mul_le_mul hA (mul_le_mul_of_nonneg_left d.count (by positivity))
    (by positivity) (by positivity)).trans_eq ?_
  have eq : 12 * max A 1 * R / log P =
      max A 1 * (2 / (P:ℝ)) * (6 * (R * P / log P)) := by field_simp; ring
  rw [eq, mul_pow (max A 1 * (2/(P:ℝ))), mul_pow (max A 1)]
  ring

end ShellAnalysis
