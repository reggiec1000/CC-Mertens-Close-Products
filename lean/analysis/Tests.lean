import ShellAnalysis.ShortTransfer08
import ShellAnalysis.PrimeTransfer08
import ShellAnalysis.TaperTransfer08
import ShellAnalysis.PasTransfer08
import ShellAnalysis.ShiftTransfer08
import ShellAnalysis.JointTransfer08
import ShellAnalysis.EdgeTransfer08
import ShellAnalysis.SharpProfile08
import ShellAnalysis.SharpOrder08
import ShellAnalysis.SharpTransfer08
import ShellAnalysis.MajorantTransfer08
import ShellAnalysis.TheoremTwo08
import ShellAnalysis.CriticalIntegral08
import ShellAnalysis.BandIntegral08
import ShellAnalysis.PaperV08
import ShellAnalysis.Coefficient08

/-! A small nonvacuous instance of the long-moment hypotheses.
This tests all fields of Band at once, including the character norm.
It makes no assertion about a uniform choice of R for growing P. -/

open Shell Shell.Examples ShellAnalysis ShellAnalysis.CloseProducts
open MeasureTheory Set Real
namespace ShellAnalysis.Tests

private theorem ps5 : primes 5 = [3, 5] := by decide

private def smooth : FixedModulus.Smooth ℝ 5 5 where
  ps := primes 5
  w _ := 1
  nodup := Aggregate.primes_nodup 5
  prime _ h := (mem_primes.mp h).1
  support _ h :=
    ⟨Nat.zero_lt_one.trans (mem_primes.mp h).1.1, (mem_primes.mp h).2.2⟩
  cover := List.Subset.refl _
  pos _ _ := zero_le_one
  onBand _ _ := le_rfl

private theorem char_le {d : ℕ} (χ : DirichletCharacter ℂ d) :
    ‖Characters.charSum smooth χ‖ ≤ 2 := by
  have hi (n : ℕ) : ‖χ (n : ZMod d)‖ ≤ 1 := by
    have h := Characters.unitLaw χ n
    change (χ (n : ZMod d)).re ^ 2 + (χ (n : ZMod d)).im ^ 2 =
      if Nat.gcd n d = 1 then 1 else 0 at h
    have hs : ‖χ (n : ZMod d)‖ ^ 2 ≤ 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq, h]
      split <;> norm_num
    nlinarith
  rw [Characters.charSum]
  refine (norm_sum_le _ _).trans (le_trans (Finset.sum_le_sum
    (g := fun _ => (1:ℝ)) fun p _ => ?_) ?_)
  · simpa [smooth] using hi p
  · norm_num [smooth, ps5]

private theorem size : 2 * log 5 * (5 : ℝ) / log 5 = 10 := by
  have hl : 0 < log 5 := log_pos (by norm_num)
  field_simp
  ring

/-- The fifth power reaches 3125, twice T. The short order is one,
and the modulus has two factors. The band includes two distinct primes. -/
def exampleBand : Band 5 5 (3125/2) (2 * log 5) where
  L := 5
  ℓ := 2
  v := 1
  D := 2
  S := smooth
  β := 1
  X := 2
  M := 2
  ρ := 1
  C := 2
  E := 50
  K := 2
  hp := by decide
  hr := by decide
  hR := mul_nonneg (by norm_num) (log_nonneg (by norm_num))
  len := by norm_num
  sizes := ⟨by decide, by decide⟩
  hβ := by norm_num
  euler := by norm_num [Rankin.euler, ps5, rank, Real.rpow_neg]
  major := by norm_num [smooth, ps5, Shell.Finite.total]
  squares := by norm_num [smooth, ps5, Shell.Finite.total]
  save := by norm_num [cutoff, Multiplicity.factorial, Real.rpow_ofNat]
  mass d hd := by
    have ht := Nat.totient_pos.mpr (modulus_bounds hd).1
    exact div_le_self zero_le_one (by exact_mod_cast ht : (1 : ℝ) ≤ d.totient)
  nonprincipal _ _ χ _ := char_le χ
  hX := by norm_num
  hM := by norm_num
  hρ := by norm_num
  hK := by norm_num
  prime_count := by norm_num [ps5, size]
  scalar j u hl hg := by
    have hj : j ≤ 5 := by omega
    interval_cases j <;> norm_num at hg
    have hu : u = 5 := by omega
    subst u
    norm_num [ps5, CloseMoment.envelope, cutoff, Real.rpow_ofNat, size]

theorem long_instance :
    ∃ C : ℝ, 0 < C ∧ ∀ b : ℕ → ℂ, (∀ p ∈ primes 5, ‖b p‖ ≤ 1) →
    (∫ t in Icc (3125/2 : ℝ) (2*(3125/2)),
      ‖∑ p ∈ (primes 5).toFinset, b p / (p : ℂ) ^ ((1:ℂ)/2 + (t:ℂ)*Complex.I)‖^(2*5)) /
      (3125/2) ≤ (Nat.factorial 5:ℝ) * (C * (2*log 5) / log 5)^5 := by
  obtain ⟨C, hc, h⟩ := prime_moment_of_band
  exact ⟨C, hc, h 5 5 (3125/2) _ (by norm_num) exampleBand⟩

#print axioms long_instance
end ShellAnalysis.Tests

namespace ShellAnalysis.Tests
open Filter ShellAnalysis.V08

-- Both boundaries of (R,P] matter for real cutoffs.
example : 3 ∉ primesBetween 3 5 := by
  intro h
  have hl := (Finset.mem_filter.mp h).2.2
  norm_num at hl

example : 5 ∈ primesBetween 3 5 := by
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_Icc.mpr ⟨by decide, Nat.le_floor (by norm_num)⟩, by decide, ?_⟩
  norm_num

-- At the critical upper endpoint the old choice ρ = θ left no spare
-- power. The corrected choice ρ = 2θ does.
example (θ : ℝ) (h : 0 < θ) :
    ((3/5)*θ-θ)/2 = -θ/5 ∧ ((3/5)*θ-2*θ)/2 < -2*θ/5 := by
  constructor <;> linarith

-- Preserve the precise user-facing conclusion and the three hypotheses.
example (rh : RiemannHypothesis) (hz : ZetaMajorant) (hm : Theorem2) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
      |mertens x| ≤ √x * exp (C * (√(log x) / (log (log x))^(3/2:ℝ))) :=
  V08.mertens_order rh hz hm

-- Both expressions are evaluated by analytic inequalities in Lean.
example : cStar < √(8 * 3395584 * 107 / (10793861 * 66) * exp (5/4)) := by
  linarith only [cStar_bounds.2, slope_constant_bounds.1]

end ShellAnalysis.Tests

namespace ShellAnalysis.Tests
open ShellAnalysis.V08 ShellAnalysis.V07 Finset Filter

-- The products are 4, 6, 9. Only 6 has two orderings. A gap of 2
-- counts (4,6) and (6,4) with weights 1/4 and 2/6.
example : nearbyWeight {2,3} 2 2 = 7/12 := by
  have hs : bandProducts {2,3} 2 = {4,6,9} := by decide
  have h₄ : bandOrders {2,3} 2 4 = 1 := by decide
  have h₆ : bandOrders {2,3} 2 6 = 2 := by decide
  have h₉ : bandOrders {2,3} 2 9 = 1 := by decide
  rw [nearbyWeight,hs]
  simp only [reciprocal_coefficient, sum_insert (by decide : 4 ∉ ({6,9} : Finset ℕ)),
    sum_insert (by decide : 6 ∉ ({9} : Finset ℕ)),sum_singleton,h₄,h₆,h₉]
  norm_num [neighbours, filter_insert, filter_singleton]

-- Independently spell out the smaller range using k*H/J. No estimate
-- of a character sum or of the number of close products is assumed.
example :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop,
      let H := log T
      let J := log H
      ∀ P R E : ℝ, ∀ b : ℕ → ℂ,
        let k := J / log P
        let r := ⌊(H+E)/log P⌋₊
        1 < P → 1/J ≤ k → k ≤ 3/5 → P^(1-4/J) ≤ R → R < P →
        0 ≤ E → E ≤ k*H/J → (∀ p, ‖b p‖ ≤ 1) →
        (∫ t in Set.Icc T (2*T), ‖primeSum R P b t‖^(2*r)) / T ≤
          (r.factorial:ℝ) * (C / J)^r := by
  obtain ⟨C,hC,h⟩ := theorem2_small_excess
  refine ⟨C,hC,?_⟩
  filter_upwards [h, (tendsto_log_atTop.comp tendsto_log_atTop).eventually_gt_atTop 0]
    with T hT hj
  intro H J P R E b k r hp hk hk' hl hu he he' hb
  have hj' : 0 < J := hj
  have ha := log_pos hp
  have heq : k*H/J = H/log P := by unfold k; field_simp
  exact hT P R E b hp hk hk' hl hu he (he'.trans_eq heq) hb

-- The transfer to the full integral and Mertens order retains the
-- full-range counting estimate, RH and the zeta majorant as inputs.
example (rh : RiemannHypothesis) (hz : ZetaMajorant) (h : NearbyBound) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
      |mertens x| ≤ √x * exp (C * (√(log x) / (log (log x))^(3/2:ℝ))) :=
  V08.mertens_order rh hz (theorem2_of_nearby h)

end ShellAnalysis.Tests

namespace ShellAnalysis.Tests
open ShellAnalysis.V08 ShellAnalysis.V07 Finset Filter

-- Cancelling the common 2 in (4,6) leaves (2,3). The two orientations
-- give shifts -1 and +1. Equal products contribute nothing here.
example : coprimeWeight {2,3} 1 1 = 5/6 := by
  have hs : bandProducts {2,3} 1 = {2,3} := by decide
  have h₂ : bandOrders {2,3} 1 2 = 1 := by decide
  have h₃ : bandOrders {2,3} 1 3 = 1 := by decide
  rw [coprimeWeight,hs]
  simp only [reciprocal_coefficient, sum_insert (by decide : 2 ∉ ({3} : Finset ℕ)),
    sum_singleton,h₂,h₃,coprimeNeighbours,neighbours,hs]
  norm_num [filter_insert,filter_singleton,show Nat.Coprime 2 3 by decide,
    show Nat.Coprime 3 2 by decide]
  rw [ite_eq_left (show Odd (3:ℕ) from ⟨1,rfl⟩)]
  norm_num

-- With two copies of 2 there are only three orderings of 12, even
-- though splitting off one copy of 2 permits 3 * 2 choices.
example : bandOrders {2,3} 3 12 = 3 ∧
    Nat.choose 3 1 * (bandOrders {2,3} 1 2 * bandOrders {2,3} 2 6) = 6 := by decide

-- Check the full allowance on the closed critical interval. Keep δ and
-- the constant outside the height, cutoff and coefficient quantifiers.
example (hB : Paper2.Bourgain) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ᶠ T : ℝ in atTop,
      let H := log T
      let J := log H
      ∀ P R E : ℝ, ∀ b : ℕ → ℂ,
        let k := J / log P
        let r := ⌊(H+E)/log P⌋₊
        1 < P → |k - 1/2| ≤ 1/10 → P^(1-4/J) ≤ R → R < P →
        0 ≤ E → E ≤ δ*k*H → (∀ p, ‖b p‖ ≤ 1) →
        (∫ t in Set.Icc T (2*T), ‖primeSum R P b t‖^(2*r)) / T ≤
          (r.factorial:ℝ) * (C/J)^r := by
  obtain ⟨δ,C,hd,hc,h⟩ := theorem2_critical hB
  refine ⟨δ,C,hd,hc,?_⟩
  filter_upwards [h] with T hT
  intro H J P R E b k r hp hk
  have hl : 2/5 ≤ k := by linarith only [(abs_le.mp hk).1]
  have hu : k ≤ 3/5 := by linarith only [(abs_le.mp hk).2]
  exact hT P R E b hp hl hu

-- Check the intermediate reduction independently of the lower-range proof.
example (hB : Paper2.Bourgain) (hl : LowerNearby) : Theorem2 :=
  theorem2_of_lower hB hl

example (rh : RiemannHypothesis) (hz : ZetaMajorant)
    (hB : Paper2.Bourgain) (hl : LowerNearby) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
      |mertens x| ≤ √x * exp (C * (√(log x) / (log (log x))^(3/2:ℝ))) :=
  V08.mertens_order rh hz (theorem2_of_lower hB hl)

-- Two distinct moduli with a repeated prime, both divisible by 6.
-- The complementary products have no ordering multiplicity.
example : ((bandProducts {2,3} 3).filter fun d => 6 ∣ d) = {12,18} := by decide
example : (((bandProducts {2,3} 3).filter fun d => 6 ∣ d).image (fun d => d/6)) =
    {2,3} := by decide

-- The large sieve suffices for the lower range by itself.
example (hs : MultiplicativeLargeSieve) : LowerNearby := lower_nearby hs

-- Restate the full integral with |b_p| ≤ 1 required only at primes
-- in the band. Extend the coefficients by zero outside that band.
example (hB : Paper2.Bourgain) (hs : MultiplicativeLargeSieve) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ᶠ T : ℝ in atTop,
      let H := log T
      let J := log H
      ∀ P R E : ℝ, ∀ b : ℕ → ℂ,
        let k := J / log P
        let r := ⌊(H+E)/log P⌋₊
        1 < P → 1/J ≤ k → k ≤ 3/5 → P^(1-4/J) ≤ R → R < P →
        0 ≤ E → E ≤ δ*k*H →
        (∀ p : ℕ, Nat.Prime p → R < (p:ℝ) → (p:ℝ) ≤ P → ‖b p‖ ≤ 1) →
        (∫ t in Set.Icc T (2*T), ‖primeSum R P b t‖^(2*r)) / T ≤
          (r.factorial:ℝ) * (C/J)^r := by
  obtain ⟨δ,C,hd,hc,h⟩ := V08.theorem2 hB hs
  refine ⟨δ,C,hd,hc,?_⟩
  filter_upwards [h] with T hT
  intro H J P R E b k r hp hk hk' hR hRP he he' hb
  let b' : ℕ → ℂ := fun p => if p ∈ primesBetween R P then b p else 0
  have hb' (p : ℕ) : ‖b' p‖ ≤ 1 := by
    by_cases hm : p ∈ primesBetween R P
    · obtain ⟨hpr,hl,hu⟩ := actual_primes hp p hm
      simpa only [b',ite_eq_left hm] using hb p hpr hl hu
    · simp [b',hm]
  have heq : primeSum R P b = primeSum R P b' := by
    funext t
    unfold primeSum
    exact Finset.sum_congr rfl fun p hm => by simp only [b',ite_eq_left hm]
  rw [heq]
  exact hT P R E b' hp hk hk' hR hRP he he' hb'

-- Neither application needs a paper-specific moment or counting input.
example (rh : RiemannHypothesis) (hz : ZetaMajorant)
    (hB : Paper2.Bourgain) (hs : MultiplicativeLargeSieve) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
      |mertens x| ≤ √x * exp (C * (√(log x) / (log (log x))^(3/2:ℝ))) :=
  mertens_of_external rh hz hB hs

example (rh : RiemannHypothesis) (hz : ZetaMajorant)
    (hB : Paper2.Bourgain) (hs : MultiplicativeLargeSieve) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      V07.shellDyadic N ≤ exp (C * (√(log N) / (log (log N))^(3/2:ℝ))) :=
  dyadic_of_external rh hz hB hs

-- Appendix A.1 at the spectral edge and at an interior frequency
-- in the large-shift regime. The real kernel includes z = 0.
example : majorantKernel 1 2 2 = 0 :=
  (majorantKernel_shape zero_lt_one le_rfl (by norm_num : (0:ℝ) < 2)).2.2

example : majorantKernel 1 2 1 = kernelSeries 1 2 1 - kernelSeries 2 2 1 :=
  majorantKernel_series (by norm_num) (by norm_num) (by norm_num) zero_lt_one le_rfl

example : log 4 ≤ 2 * ∫ w in (0:ℝ)..2, majorantKernel 1 2 w := by
  have h := majorantReal_ge zero_lt_one le_rfl (by norm_num : (0:ℝ) < 2) 0
  rw [← majorant_inverse zero_lt_one le_rfl (by norm_num : (0:ℝ) < 2),evenInverse] at h
  simpa using h

-- Uniformity in all three parameters and the exact sign of the
-- prime-power sum are checked independently of the Lemma21 wrapper.
example (rh : RiemannHypothesis) (hc : CompletedComparison) (hw : WeilEstimate) :
    ∃ C t₀ : ℝ, ∀ t α a : ℝ, t₀ ≤ t → 0 < α → α ≤ 1 →
      2*π ≤ a → a ≤ (log t)^(2/3 : ℝ) → log (1/α) ≤ 10*a →
      -log ‖riemannZeta (vertical (1/2+α) t)‖ ≤
        (primePoly a (explicitPrime α a) t + powerTail α a t).re +
        log (t/(2*π)) / a * log (1/(1-exp (-(α*a)))) + C :=
  majorant_of_zero_formulas rh hc hw

example (rh : RiemannHypothesis) (hc : CompletedComparison) (hw : WeilEstimate)
    (hB : Paper2.Bourgain) (hs : MultiplicativeLargeSieve) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
      |mertens x| ≤ √x * exp (C * (√(log x) / (log (log x))^(3/2:ℝ))) :=
  mertens_of_zero_formulas rh hc hw hB hs

-- §8.1(ii) with the stated profile constants, all b > 0 and the
-- strict upper endpoint for η. Test the actual uniform block estimate.
example (rh : RiemannHypothesis) (hz : ZetaMajorant)
    (hm : ∀ b η : ℝ, 0 < b → 0 < η → η < 66/107 →
      ∀ δ : ℝ, 0 < δ → ∀ᶠ x : ℝ in atTop,
        let L := log x
        let Z := log L
        let Y := b * √L * Z^(3/2:ℝ)
        ∀ T : ℝ, 0 < T → L^(1/3:ℝ) ≤ log T → log T ≤ 2*L + 1 →
          log ((∫ t in Set.Icc T (2*T), exp (zetaLog (1/2+1/Y) t)) / T) ≤
            (2*(407/2916)*exp (261/128)/η + δ) * (Y/Z^3)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop,
      |mertens x| ≤ √x * exp ((cStar+ε) * (√(log x) / (log (log x))^(3/2:ℝ))) := by
  apply sharp_mertens_of_moment rh hz.lemma21
  intro b η hb _ hη hη'
  rw [gamma_variance,gamma_cost,show (389/128:ℝ)-1 = 261/128 by norm_num]
  intro δ hd
  filter_upwards [hm b η hb hη hη' δ hd] with x hx
  simpa only [mul_assoc b] using hx

-- The rounded *upper* endpoint is attainable eventually. No height
-- threshold or estimate at η = 66/107 is supplied by this check.
example (rh : RiemannHypothesis) (h21 : Lemma21) (hm : SharpFirstMoment) :
    ∀ᶠ x : ℝ in atTop,
      |mertens x| ≤ √x * exp (3.72945315 * (√(log x) / (log (log x))^(3/2:ℝ))) := by
  have h := sharp_mertens_of_moment rh h21 hm _ (sub_pos.mpr cStar_bounds.2)
  rwa [show cStar + (3.72945315-cStar) = 3.72945315 by ring] at h

example (rh : RiemannHypothesis) (h21 : Lemma21) (hm : SharpFirstMoment) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      V07.shellDyadic N ≤ exp ((2*cStar+ε) * (√(log N) / (log (log N))^(3/2:ℝ))) :=
  sharp_dyadic_of_moment rh h21 hm

-- §8.1(i) at arbitrary fixed b, with a single constant for the full height range.
example (rh : RiemannHypothesis) (h21 : Lemma21)
    (hB : Paper2.Bourgain) (hs : MultiplicativeLargeSieve) {b : ℝ} (hb : 0 < b) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
      let L := log x
      let Z := log L
      let Y := b * (√L * Z^(3/2:ℝ))
      ∀ T : ℝ, 0 < T → L^(1/3:ℝ) ≤ log T → log T ≤ 2*L+1 →
        log ((∫ t in Set.Icc T (2*T), exp (zetaLog (1/2+1/Y) t)) / T) ≤ C * (Y/Z^3) := by
  obtain ⟨ω,hw,h⟩ := first_moment_order rh h21 (V08.theorem2 hB hs).longMoments hb
  exact ⟨ω+1,by positivity,h 1 zero_lt_one⟩

-- Check the numerical parameters against the actual tail and the normalized
-- integral. No first-moment or contour hypothesis is supplied here.
example (rh : RiemannHypothesis) (h21 : Lemma21) (hB : Paper2.Bourgain)
    (hs : MultiplicativeLargeSieve)
    (hp : ∀ b η : ℝ, 0 < b → b ≤ 1 → 0 < η → η < 66/107 →
      ∀ l u ε : ℝ, 0 < l → l ≤ u → 0 < ε → ∀ᶠ x : ℝ in atTop,
        let L := log x
        let Y := b * (√L * (log L)^(3/2:ℝ))
        ∀ T : ℝ, 0 < T → L^(1/3:ℝ) ≤ log T → log T ≤ 2*L+1 →
          let H := log T
          let J := log H
          ∀ m : ℕ, ⌈H^(1/3:ℝ)⌉₊ ≤ m → m < ⌊2*H/J⌋₊ →
            (m:ℝ)*J^2/H ∈ Set.Icc l u → Y/(H*J) ∈ Set.Icc l u →
            (volume.restrict (Set.Icc T (2*T))).real
              {t | (m:ℝ)*(log m + log (Y/H) + 2 + 389/128) < zetaLog (1/2+1/Y) t} ≤
                T * exp (-(m:ℝ)*(log m + log J + 1 + log (4/(407/2916)) +
                  η*((m:ℝ)*J^2/H) - ε))) :
    ∀ᶠ x : ℝ in atTop,
      |mertens x| ≤ √x * exp (3.72945315 * (√(log x) / (log (log x))^(3/2:ℝ))) := by
  have hprof : ProfileTail := by
    intro b η hb hb' hη hη'
    rw [gamma_cost,gamma_variance]
    intro l u ε hl hu he
    filter_upwards [hp b η hb hb' hη hη' l u ε hl hu he] with x hx
    simp only [sharpHeight,height,edgeRate,show (3/2:ℝ) = 1+1/2 by norm_num,neg_mul] at hx ⊢
    exact hx
  have h := sharp_mertens_of_profile rh h21 hB hs hprof _ (sub_pos.mpr cStar_bounds.2)
  rwa [show cStar + (3.72945315-cStar) = 3.72945315 by ring] at h

example (rh : RiemannHypothesis) (h21 : Lemma21)
    (hB : Paper2.Bourgain) (hs : MultiplicativeLargeSieve) (hp : ProfileTail) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      V07.shellDyadic N ≤ exp ((2*cStar+ε) * (√(log N) / (log (log N))^(3/2:ℝ))) :=
  sharp_dyadic_of_profile rh h21 hB hs hp

-- At H=m=4, a band starting at w=0 costs one unit of length per order.
-- The fifth unit needs the excess allowance. With the same order window
-- twelve units exceed the length limit. This tests the finite predicates.
example : AdmissibleOrders 4 4 (1/2) 10 (fun _ : Fin 1 => 0) (fun _ => 5) ∧
    ¬ AdmissibleOrders 4 4 (1/2) 10 (fun _ : Fin 1 => 0) (fun _ => 12) := by
  have hj : 0 < log 4 := log_pos (by norm_num)
  have hu := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)
  have hl := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (4:ℝ)⁻¹)
  rw [log_inv] at hl
  have he : 4 + (1:ℝ)/2*(4*(log 4)^2/4)*4/log 4 = 4+2*log 4 := by field_simp; ring
  simp only [AdmissibleOrders, Fin.sum_univ_one, zero_div, sub_zero, he]
  constructor
  · constructor
    · rw [le_div_iff₀ hj]
      norm_num
      linarith
    · norm_num
      linarith
  · intro h
    have hh := h.2
    norm_num at hh
    linarith

-- Expose the integral, the factorial weights and the order restrictions
-- without using the JointMoment abbreviation in the hypothesis.
example (hm : ∀ (n : ℕ) (G : EdgeGrid n) (D : Fin n → ℝ), (∀ i, 0 < D i) →
      ∀ B l u η C ρ : ℝ, 0 < B → 0 < l → l ≤ u → 0 < η → η < 66/107 →
      0 < C → 0 < ρ → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ H : ℝ in atTop,
        ∀ T : ℝ, 0 < T → log T = H →
        ∀ m : ℕ, ⌈H^(1/3:ℝ)⌉₊ ≤ m → m < ⌊2*H/log H⌋₊ →
          (m:ℝ)*(log H)^2/H ∈ Set.Icc l u →
          ∀ β : ℕ → ℂ, BandFit G D B δ H m β →
          ∀ r : Fin n → ℕ, |(∑ i, (r i:ℝ)) - m| ≤ C*m/log H →
            (∑ i, (r i:ℝ)*(H/m)*(1-G.left i/log m)) ≤
              H + η*((m:ℝ)*(log H)^2/H)*H/log H →
            (∫ t in Set.Icc T (2*T), ∏ i, ‖edgePoly G H m β i t‖^(2*r i))/T ≤
              exp (ρ*m) * ∏ i, ((r i).factorial:ℝ)*(D i/log m)^(r i))
    (hbands : BandConstruction) : ProfileTail := by
  apply profile_tail_of_bands _ hbands
  intro n G D hd B l u η C ρ hb hl hu he he' hc hp
  obtain ⟨δ,hδ,h⟩ := hm n G D hd B l u η C ρ hb hl hu he he' hc hp
  refine ⟨δ,hδ,?_⟩
  filter_upwards [h] with H hH
  intro T ht heq m hlo hhi hξ β hf r hr
  rw [heq] at hr
  exact hH T ht heq m hlo hhi hξ β hf r hr.1 hr.2

-- No probability estimate or first-moment estimate is a hypothesis here.
example (rh : RiemannHypothesis) (h21 : Lemma21) (hB : Paper2.Bourgain)
    (hs : MultiplicativeLargeSieve) (hj : MixedMoments) (hd : BandConstruction) :
    ∀ᶠ x : ℝ in atTop,
      |mertens x| ≤ √x * exp (3.72945315 * (√(log x) / (log (log x))^(3/2:ℝ))) := by
  have h := sharp_mertens_of_bands rh h21 hB hs hj hd _ (sub_pos.mpr cStar_bounds.2)
  rwa [show cStar + (3.72945315-cStar) = 3.72945315 by ring] at h

example (rh : RiemannHypothesis) (h21 : Lemma21) (hB : Paper2.Bourgain)
    (hs : MultiplicativeLargeSieve) (hj : MixedMoments) (hd : BandConstruction) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      V07.shellDyadic N ≤ exp ((2*cStar+ε) * (√(log N) / (log (log N))^(3/2:ℝ))) :=
  sharp_dyadic_of_bands rh h21 hB hs hj hd

-- Two disjoint bands with two factors each cost 2!·2!, even for repeated primes.
example (ps : Fin 2 → Finset ℕ) (hp : ∀ i, ∀ p ∈ ps i, Nat.Prime p)
    (hd : Pairwise (fun i j => Disjoint (ps i) (ps j))) (N : ℕ) :
    ((jointTuples ps (fun _ => 2)).filter (fun p => jointProd p = N)).card ≤ 4 := by
  simpa [Fin.prod_univ_two, Nat.factorial] using joint_count (fun _ => 2) hp hd N

-- The modulus window (5/3,5] contains a divisor of 2·3.
example : ∃ d ∈ jointDivisors {2,3} 3 5, d ∣ 6 := by
  have hy : 6 ∈ bandProducts {2,3} 2 := by
    refine Finset.mem_image.mpr ⟨![2,3], Fintype.mem_piFinset.mpr ?_, ?_⟩
    · intro i
      fin_cases i <;> simp
    · norm_num [Fin.prod_univ_two]
  refine joint_divisor (by norm_num) (by norm_num) ?_ hy (by norm_num)
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl|rfl <;> exact ⟨by decide, by norm_num⟩

example (hr : ResidueEstimate) : MixedMoments := mixed_moments_of_residue hr

-- The same sharp conclusions, with no mixed-moment hypothesis.
example (rh : RiemannHypothesis) (h21 : Lemma21) (hB : Paper2.Bourgain)
    (hs : MultiplicativeLargeSieve) (hj : ResidueEstimate) (hd : BandConstruction) :
    ∀ᶠ x : ℝ in atTop,
      |mertens x| ≤ √x * exp (3.72945315 * (√(log x) / (log (log x))^(3/2:ℝ))) := by
  have h := sharp_mertens_of_residue rh h21 hB hs hj hd _ (sub_pos.mpr cStar_bounds.2)
  rwa [show cStar + (3.72945315-cStar) = 3.72945315 by ring] at h

example (rh : RiemannHypothesis) (h21 : Lemma21) (hB : Paper2.Bourgain)
    (hs : MultiplicativeLargeSieve) (hj : ResidueEstimate) (hd : BandConstruction) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      V07.shellDyadic N ≤ exp ((2*cStar+ε) * (√(log N) / (log (log N))^(3/2:ℝ))) :=
  sharp_dyadic_of_residue rh h21 hB hs hj hd

-- A nonunit shift gives zero discrepancy, including at a composite modulus.
example (L : ℝ) (n : ℕ) : shiftKernel 6 L 2 n = 0 := by
  apply shiftKernel_nonunit
  intro h
  exact (show ¬Nat.Coprime 2 6 by decide)
    ((ZMod.isUnit_iff_coprime 2 6).mp (by simpa using h))

-- The last permissible primitive block can be arbitrarily close to 1/2.
-- This example uses every integer shift and no discrepancy estimate.
example (hs : MultiplicativeLargeSieve) :
    ∀ᶠ H : ℝ in atTop, ∀ m : ℝ, H^(1/3:ℝ) ≤ m → m*(log H)^2/H ∈ Set.Icc (1:ℝ) 2 →
      ∀ k : ℕ, |(k:ℝ)-m| ≤ 3*m/log H → ∀ t : ℤ,
        jointResidue (edgePool 4 H m)
          (jointDivisors (edgePool 4 H m) (exp (H/m)) (exp (499/1000*H))) k t ≤
          (1/log H)^k * exp (-(49/100*m*log H)) :=
  shift_below_half hs (by norm_num) (by norm_num) (by norm_num) (by norm_num)

example (hs : MultiplicativeLargeSieve) (hd : ShiftDiscrepancy) : ResidueEstimate :=
  residue_of_discrepancy hs hd

-- No separate residue or mixed-moment estimate is assumed here.
example (rh : RiemannHypothesis) (h21 : Lemma21) (hB : Paper2.Bourgain)
    (hs : MultiplicativeLargeSieve) (hj : ShiftDiscrepancy) (hd : BandConstruction) :
    ∀ᶠ x : ℝ in atTop,
      |mertens x| ≤ √x * exp (3.72945315 * (√(log x) / (log (log x))^(3/2:ℝ))) := by
  have h := sharp_mertens_of_discrepancy rh h21 hB hs hj hd _ (sub_pos.mpr cStar_bounds.2)
  rwa [show cStar + (3.72945315-cStar) = 3.72945315 by ring] at h

example (rh : RiemannHypothesis) (h21 : Lemma21) (hB : Paper2.Bourgain)
    (hs : MultiplicativeLargeSieve) (hj : ShiftDiscrepancy) (hd : BandConstruction) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      V07.shellDyadic N ≤ exp ((2*cStar+ε) * (√(log N) / (log (log N))^(3/2:ℝ))) :=
  sharp_dyadic_of_discrepancy rh h21 hB hs hj hd

-- Pascadi uses (M,2M]. A power of two is in the bin ending at it.
example : pasIndex 8 = 2 ∧ pasIndex 9 = 3 ∧ pasIndex 16 = 3 := by decide

example (ps D : Finset ℕ) (L : ℝ) (t : ℤ) :
    shiftError ps D 6 L t =
      pasSum (bandProducts ps 1) (bandProducts ps 2) (bandProducts ps 3) D
        (pasBand ps 1) (pasBand ps 2) (pasBand ps 3) L t :=
  pas_split ps D 1 2 3 L t

example (hp : Pascadi) : ShiftDiscrepancy := discrepancy_of_pascadi hp

example (hs : MultiplicativeLargeSieve) (hp : Pascadi) : MixedMoments :=
  mixed_moments_of_pascadi hs hp

-- The application of Pascadi to the discrepancy is proved inside Lean.
example (rh : RiemannHypothesis) (h21 : Lemma21) (hB : Paper2.Bourgain)
    (hs : MultiplicativeLargeSieve) (hj : Pascadi) (hd : BandConstruction) :
    ∀ᶠ x : ℝ in atTop,
      |mertens x| ≤ √x * exp (3.72945315 * (√(log x) / (log (log x))^(3/2:ℝ))) := by
  have h := sharp_mertens_of_pascadi rh h21 hB hs hj hd _ (sub_pos.mpr cStar_bounds.2)
  rwa [show cStar + (3.72945315-cStar) = 3.72945315 by ring] at h

example (rh : RiemannHypothesis) (h21 : Lemma21) (hB : Paper2.Bourgain)
    (hs : MultiplicativeLargeSieve) (hj : Pascadi) (hd : BandConstruction) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      V07.shellDyadic N ≤ exp ((2*cStar+ε) * (√(log N) / (log (log N))^(3/2:ℝ))) :=
  sharp_dyadic_of_pascadi rh h21 hB hs hj hd

-- The gamma taper and the exact strip endpoint.
example : taperLambda 1 1 = 0 := by norm_num [taperLambda]

example : IsTaper (gammaTaper 10) := gamma_taper le_rfl

example {n : ℕ} (G : EdgeGrid n) {H m : ℝ} (hh : 0 < H) (hm : 1 ≤ m)
    {p : ℕ} (hp : p ∈ primeCutoff (H/m))
    (he : log m * (1-log p/(H/m)) = G.K) :
    p ∉ Finset.univ.biUnion (edgePrimes G H m) :=
  (edge_outside_iff G hh hm hp).mpr he.ge

example (rh : RiemannHypothesis) (hc : CompletedComparison) (hw : WeilEstimate) :
    TaperMajorant := taper_majorant rh hc hw

-- No separate hypothesis on the zeta level or on the grid construction.
example (rh : RiemannHypothesis) (hc : CompletedComparison) (hw : WeilEstimate) (hB : Paper2.Bourgain)
    (hs : MultiplicativeLargeSieve) (hj : Pascadi)
    (hv : GammaPrimeVariance) (ha : GammaShortBudget) :
    ∀ᶠ x : ℝ in atTop,
      |mertens x| ≤ √x * exp (3.72945315 * (√(log x) / (log (log x))^(3/2:ℝ))) := by
  have h := sharp_mertens_of_gamma rh hc hw hB hs hj hv ha _ (sub_pos.mpr cStar_bounds.2)
  rwa [show cStar + (3.72945315-cStar) = 3.72945315 by ring] at h

example (rh : RiemannHypothesis) (hc : CompletedComparison) (hw : WeilEstimate) (hB : Paper2.Bourgain)
    (hs : MultiplicativeLargeSieve) (hj : Pascadi)
    (hv : GammaPrimeVariance) (ha : GammaShortBudget) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      V07.shellDyadic N ≤ exp ((2*cStar+ε) * (√(log N) / (log (log N))^(3/2:ℝ))) :=
  sharp_dyadic_of_gamma rh hc hw hB hs hj hv ha

-- The variance is a conclusion, including the band starting at w = 0.
example : GammaPrimeVariance := gamma_prime_variance

example {l u δ : ℝ} (hl : 0 < l) (hlu : l ≤ u) (hd : 0 < δ) :
    ∀ᶠ H : ℝ in atTop, ∀ m Y : ℝ, H^(1/3:ℝ) ≤ m →
      m*(log H)^2/H ∈ Set.Icc l u → Y/(H*log H) ∈ Set.Icc l u →
      |gammaPrimeMass 0 1 H m Y - gammaBand 0 1| ≤ δ :=
  gamma_prime_variance l u 0 1 δ hl hlu le_rfl zero_lt_one hd

example (h : TaperMajorant) (ha : GammaShortBudget) : BandConstruction :=
  band_construction_of_short h ha

-- No prime variance assumption in either sharp result.
example (rh : RiemannHypothesis) (hc : CompletedComparison) (hw : WeilEstimate) (hB : Paper2.Bourgain)
    (hs : MultiplicativeLargeSieve) (hj : Pascadi)
    (ha : GammaShortBudget) :
    ∀ᶠ x : ℝ in atTop,
      |mertens x| ≤ √x * exp (3.72945315 * (√(log x) / (log (log x))^(3/2:ℝ))) := by
  have h := sharp_mertens_of_short rh hc hw hB hs hj ha _ (sub_pos.mpr cStar_bounds.2)
  rwa [show cStar + (3.72945315-cStar) = 3.72945315 by ring] at h

example (rh : RiemannHypothesis) (hc : CompletedComparison) (hw : WeilEstimate) (hB : Paper2.Bourgain)
    (hs : MultiplicativeLargeSieve) (hj : Pascadi)
    (ha : GammaShortBudget) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      V07.shellDyadic N ≤ exp ((2*cStar+ε) * (√(log N) / (log (log N))^(3/2:ℝ))) :=
  sharp_dyadic_of_short rh hc hw hB hs hj ha

-- The last strip is included even when U/2-K is an integer.
example {l u K : ℝ} {i : PrimeWindow l u} (h : i.ShortScale K) :
    i.boundary K ⌊i.U/2-K⌋₊ = i.cutoff (K+⌊i.U/2-K⌋₊) ∧
      i.boundary K (⌊i.U/2-K⌋₊+1) = 0 ∧ i.U ≤ 4*(K+⌊i.U/2-K⌋₊) := by
  have hk : ⌊i.U/2-K⌋₊ < i.steps K := Nat.lt_succ_self _
  refine ⟨ite_eq_left hk,PrimeWindow.ShortScale.last i K,?_⟩
  have hfloor := Nat.lt_floor_add_one (i.U/2-K)
  linarith only [hfloor,h.ten]

example : GammaShortBudget := gamma_short_budget

example (rh : RiemannHypothesis) (hc : CompletedComparison) (hw : WeilEstimate) :
    BandConstruction := band_construction_of_zeros rh hc hw

-- The six inputs are visible in all three results. No separate input from either paper.
example (rh : RiemannHypothesis) (hc : CompletedComparison) (hw : WeilEstimate)
    (hB : Paper2.Bourgain) (hs : MultiplicativeLargeSieve) (hp : Pascadi) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop,
      |mertens x| ≤ √x * exp ((cStar+ε) * (√(log x) / (log (log x))^(3/2:ℝ))) :=
  sharp_mertens_of_external rh hc hw hB hs hp

example (rh : RiemannHypothesis) (hc : CompletedComparison) (hw : WeilEstimate)
    (hB : Paper2.Bourgain) (hs : MultiplicativeLargeSieve) (hp : Pascadi) :
    ∀ᶠ x : ℝ in atTop,
      |mertens x| ≤ √x * exp (3.72945315 * (√(log x) / (log (log x))^(3/2:ℝ))) :=
  sharp_mertens_decimal rh hc hw hB hs hp

example (rh : RiemannHypothesis) (hc : CompletedComparison) (hw : WeilEstimate)
    (hB : Paper2.Bourgain) (hs : MultiplicativeLargeSieve) (hp : Pascadi) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      V07.shellDyadic N ≤ exp ((2*cStar+ε) * (√(log N) / (log (log N))^(3/2:ℝ))) :=
  sharp_dyadic_of_external rh hc hw hB hs hp

end ShellAnalysis.Tests
