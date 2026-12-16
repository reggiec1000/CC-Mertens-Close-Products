import ShellAnalysis.Result
import ShellAnalysis.Short
import ShellAnalysis.Transfer
import ShellAnalysis.Markov

/-!
# Putting the prime moments and the Mertens transfer together

The remaining work in §§2–4 is recorded as a deterministic covering
condition with a scalar inequality. Neither the probabilities of the
events nor the values of the integrals are hypotheses of that condition.
The separate contour and low-height inputs of §6 are still required.
-/

noncomputable section
namespace ShellAnalysis
open MeasureTheory Filter Set Real Shell.Examples

/-- The two moment estimates available to a single piece of a level set.
The constant A is the same for all pieces and comes from one Fourier kernel. -/
inductive Piece (A T : ℝ) : (ℝ → ℂ) → ℕ → ℝ → Prop
  | short (ps : List ℕ) (r : ℕ) (c : ℕ → ℂ)
      (nd : ps.Nodup) (hp : ∀ p ∈ ps, Shell.Factors.IsPrime p)
      (len : ∀ xs ∈ Shell.Coefficients.tuples ps r, (xs.prod : ℝ) ≤ T) :
      Piece A T (shortPoly ps c) r
        (A * (r.factorial : ℝ) * (∑ p ∈ ps.toFinset, ‖c p‖^2)^r)
  | long (P r : ℕ) (R : ℝ) (data : Band P r T R)
      (b : ℕ → ℂ) (hb : ∀ p ∈ primes P, ‖b p‖ ≤ 1) :
      Piece A T (poly P (scaled b)) r
        ((r.factorial : ℝ) * (12 * max A 1 * R / log P)^r)
  /-- A direct integral proof, for bands beyond the old dyadic construction. -/
  | integral {f : ℝ → ℂ} {r : ℕ} {cost : ℝ} (hc : Continuous f)
      (hb : (∫ t in Icc T (2*T), ‖f t‖^(2*r)) / T ≤ cost) :
      Piece A T f r cost

theorem Piece.bounds {μ : Measure ℝ} [IsFiniteMeasure μ] {A T cost : ℝ}
    {f : ℝ → ℂ} {r : ℕ} (p : Piece A T f r cost)
    (ha : 0 < A) (ht : 0 < T) (h : Majorant μ A T) :
    Continuous f ∧ (∫ t in Icc T (2*T), ‖f t‖^(2*r)) / T ≤ cost := by
  cases p with
  | integral hc hb => exact ⟨hc, hb⟩
  | short ps r c nd hp len =>
    exact ⟨by unfold shortPoly wave; fun_prop, short_moment ps r c nd hp ha ht len h⟩
  | long P r R d b hb =>
    refine ⟨by unfold poly wave; fun_prop, ?_⟩
    simp_rw [poly_scaled]
    exact prime_moment ha ht h d b hb

/-- A deterministic cover at one threshold, together with the total
Markov cost of the chosen polynomials. -/
def Cover (A T a rate : ℝ) (W : ℝ → ℝ) : Prop :=
  ∃ (ι : Type) (s : Finset ι) (f : ι → ℝ → ℂ) (u cost : ι → ℝ) (r : ι → ℕ),
    (∀ i ∈ s, 0 < u i) ∧ (∀ i ∈ s, Piece A T (f i) (r i) (cost i)) ∧
    (∀ t ∈ Icc T (2*T), a < W t → ∃ i ∈ s, u i < ‖f i t‖) ∧
    (∑ i ∈ s, cost i / (u i)^(2*r i)) ≤ exp (-rate)

/-- These are the levels of (4.1). The cover is required at each
nonterminal level. The terminal level must bound W pointwise. -/
def CoveredBlock (A τ D x T : ℝ) : Prop :=
  let L := log x
  let Z := log L
  let H := log T
  let J := log H
  let m₀ := ⌈H^(1/3 : ℝ)⌉₊
  let n := ⌊2*H/J⌋₊ - m₀
  let B := levels L Z H m₀ τ
  let W := zetaLog (shift τ x)
  (∀ t ∈ Icc T (2*T), W t ≤ B n) ∧
    ∀ j < n, Cover A T (B j) (rawRate τ D H ((m₀ : ℝ)+j)) W

theorem raw_of_cover {μ : Measure ℝ} [IsFiniteMeasure μ] {A T τ D x : ℝ}
    (ha : 0 < A) (ht : 0 < T) (h : Majorant μ A T)
    (hc : CoveredBlock A τ D x T) : RawTail τ D x T := by
  refine ⟨hc.1, ?_⟩
  intro j hj
  obtain ⟨ι, s, f, u, cost, r, hp, hpiece, cover, total⟩ := hc.2 j hj
  exact tail_union ht _ s f u cost r hp
    (fun i hi => ((hpiece i hi).bounds ha ht h).1)
    (fun i hi => ((hpiece i hi).bounds ha ht h).2) cover total

/-- Conditional end-to-end implication. The contour, low heights and
uniform construction of the covers are independent proof obligations.
Dirichlet GRH would be used to supply character estimates inside Band. -/
theorem mertens_of_pieces (rh : RiemannHypothesis) (τ : ℝ)
    (hτ : 0 ≤ τ) (hτ' : τ < 1/4) (C : ℝ) (hc : 0 < C)
    (hcontour : ∀ᶠ x : ℝ in atTop, (∃ n : ℕ, x = (n : ℝ) + 1/2) →
      |mertens x| ≤ C + verticalCost τ x)
    (hlow : ∀ᶠ x : ℝ in atTop, ∀ t ∈ Icc 0 (lowHeight x),
      invZeta (shift τ x) t ≤ exp (C * (log x ^ (1/3 : ℝ) * log (log x))))
    (hpieces : ∀ A : ℝ, 0 < A → ∃ D : ℝ, ∀ᶠ x : ℝ in atTop,
      ∀ T ∈ Icc (lowHeight x) (x^2), CoveredBlock A τ D x T) :
    ∃ B K : ℝ, 0 < B ∧ 0 < K ∧ ∀ᶠ x : ℝ in atTop,
      |mertens x| ≤ K * √x * exp (B * (√(log x) / (log (log x))^(1+τ))) := by
  obtain ⟨A, ha, h⟩ := exists_majorant
  obtain ⟨D, hd⟩ := hpieces A ha
  apply mertens_of_raw_tails rh τ hτ hτ' C D hc hcontour hlow
  filter_upwards [hd] with x hx
  intro T hu
  have ht : 0 < T := (exp_pos _).trans_le hu.1
  obtain ⟨μ, hμ, hm⟩ := h T ht
  exact raw_of_cover ha ht hm (hx T hu)

end ShellAnalysis
