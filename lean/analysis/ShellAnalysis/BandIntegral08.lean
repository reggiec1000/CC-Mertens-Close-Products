import ShellAnalysis.Nearby08
import ShellAnalysis.BandRange08
import ShellAnalysis.PaperV08
import ShellAnalysis.Result

/-! # Paper 1, §4.1. The real band and a first range beyond T

The reduction holds with no upper bound on E. Counting all neighbouring
integers suffices for the smaller range E ≤ H/log P. To reach the full
Theorem 2 one needs a bound for nearbyWeight on a larger range.
-/
noncomputable section
namespace ShellAnalysis.V08
open Real Filter MeasureTheory

theorem actual_primes {P R : ℝ} (hP : 1 < P) (p : ℕ) (hp : p ∈ primesBetween R P) :
    Nat.Prime p ∧ R < (p:ℝ) ∧ (p:ℝ) ≤ P := by
  obtain ⟨hm,hpr,hr⟩ := Finset.mem_filter.mp hp
  exact ⟨hpr,hr,(Nat.le_floor_iff (zero_le_one.trans hP.le)).mp (Finset.mem_Icc.mp hm).2⟩

theorem product_ceiling {T P E : ℝ} (ht : 1 ≤ T) (hp : 1 < P) (he : 0 ≤ E) :
    P^⌊(log T+E)/log P⌋₊ ≤ T * exp E := by
  have hp₀ : 0 < P := zero_lt_one.trans hp
  have ht₀ : 0 < T := zero_lt_one.trans_le ht
  have hl := log_pos hp
  have hx : 0 ≤ (log T + E) / log P := div_nonneg (add_nonneg (log_nonneg ht) he) hl.le
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_pow, log_mul ht₀.ne' (exp_pos E).ne', log_exp]
  exact (le_div_iff₀ hl).mp (Nat.floor_le hx)

/-- Uniform in T, P, R, E and the coefficients. The sole remaining
off-diagonal expression is the reciprocal-weight count of §4.1. -/
theorem real_band_reduction :
    ∃ A : ℝ, 0 < A ∧ ∀ T P R E : ℝ, ∀ b : ℕ → ℂ,
      let r := ⌊(log T+E)/log P⌋₊
      let ps := primesBetween R P
      1 ≤ T → 1 < P → 0 ≤ E → (∀ p, ‖b p‖ ≤ 1) →
      (∫ t in Set.Icc T (2*T), ‖primeSum R P b t‖^(2*r)) / T ≤
        A * ((r.factorial:ℝ) * ((∑ p ∈ ps, 1 / (p:ℝ))^r + nearbyWeight ps r (exp E))) := by
  obtain ⟨A,ha,h⟩ := exists_majorant
  refine ⟨A,ha,?_⟩
  intro T P R E b r ps ht hp he hb
  have ht₀ := zero_lt_one.trans_le ht
  obtain ⟨μ,hm,hμ⟩ := h T ht₀
  exact nearby_moment (ps := ps) b ha ht₀ hμ (exp_pos E).le (product_ceiling ht hp he)
    (fun p h => ⟨(actual_primes hp p h).1,(actual_primes hp p h).2.2⟩)
    (fun p _ => hb p)

theorem actual_mass {P R J : ℝ} (hp : 1 < P) (hj : 20 ≤ J) (hja : J ≤ log P)
    (hR : P^(1-4/J) ≤ R) :
    ∑ p ∈ primesBetween R P, 1 / (p:ℝ) ≤ 100/J := by
  let ps := primesBetween R P
  have hp₀ : 0 < P := zero_lt_one.trans hp
  have hmem (p : ℕ) (hpm : p ∈ ps) :
      Nat.Prime p ∧ exp (log P*(1-4/J)) ≤ (p:ℝ) ∧ (p:ℝ) ≤ exp (log P) := by
    obtain ⟨hpr,hl,hu⟩ := actual_primes hp p hpm
    rw [← rpow_def_of_pos hp₀,exp_log hp₀]
    exact ⟨hpr,hR.trans hl.le,hu⟩
  exact critical_mass hj hja hmem

/-- Theorem 2 on the smaller excess range E ≤ H/log P, with all
cutoffs, coefficients, floors and the full k interval of the paper. -/
theorem theorem2_small_excess :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop,
      let H := log T
      let J := log H
      ∀ P R E : ℝ, ∀ b : ℕ → ℂ,
        let k := J / log P
        let r := ⌊(H+E)/log P⌋₊
        1 < P → 1/J ≤ k → k ≤ 3/5 → P^(1-4/J) ≤ R → R < P →
        0 ≤ E → E ≤ H/log P → (∀ p, ‖b p‖ ≤ 1) →
        (∫ t in Set.Icc T (2*T), ‖primeSum R P b t‖^(2*r)) / T ≤
          (r.factorial:ℝ) * (C / J)^r := by
  obtain ⟨A,ha,h⟩ := real_band_reduction
  refine ⟨max A 1 * 3 * exp 2 * 100, by positivity, ?_⟩
  filter_upwards [range_order, eventually_ge_atTop (1:ℝ)] with T horder ht
  intro H J P R E b k r hp hk hk' hR _ he he' hb
  obtain ⟨hj,hja,hr,hcost⟩ := horder (log P) E (log_pos hp) hk hk' he he'
  have hj₀ : 0 < J := by linarith only [show 20 ≤ J from hj]
  let ps := primesBetween R P
  have hw : 0 ≤ ∑ p ∈ ps, 1/(p:ℝ) := Finset.sum_nonneg fun _ _ => by positivity
  refine (h T P R E b ht hp he hb).trans ?_
  refine le_trans ?_ (absorb_neighbours ha hj₀ hr hw (actual_mass hp hj hja hR) hcost)
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (nearbyWeight_trivial ps r (exp_pos E).le)) (Nat.cast_nonneg _)) ha.le

/-- The remaining unequal-product estimate at the full length.
This statement concerns only finite sets of natural numbers. -/
def NearbyBound : Prop :=
  ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ᶠ T : ℝ in atTop,
    let H := log T
    let J := log H
    ∀ P R E : ℝ,
      let k := J / log P
      let r := ⌊(H+E)/log P⌋₊
      1 < P → 1/J ≤ k → k ≤ 3/5 → P^(1-4/J) ≤ R → R < P →
      0 ≤ E → E ≤ δ*k*H →
      nearbyWeight (primesBetween R P) r (exp E) ≤ (C / J)^r

/-- Discharge all the analytic steps of the moment estimate given
the full-range count. The bound on unequal products remains an input. -/
theorem theorem2_of_nearby (hnear : NearbyBound) : Theorem2 := by
  obtain ⟨δ,C,hd,hc,hN⟩ := hnear
  obtain ⟨A,ha,h⟩ := real_band_reduction
  refine ⟨δ,max (2*A) 1 * (100+C),hd,by positivity,?_⟩
  filter_upwards [range_order, hN, eventually_ge_atTop (1:ℝ)] with T horder hnearT ht
  intro H J P R E b k r hp hk hk' hR hRP he he' hb
  obtain ⟨hj,hja,hr₀,_⟩ := horder (log P) 0 (log_pos hp) hk hk' le_rfl
    (div_nonneg (log_nonneg ht) (log_pos hp).le)
  have hj₀ : 0 < J := by linarith only [show 20 ≤ J from hj]
  have hr : 1 ≤ r := hr₀.trans (Nat.floor_mono (div_le_div_of_nonneg_right
    (add_le_add le_rfl he) (log_pos hp).le))
  let ps := primesBetween R P
  let w := ∑ p ∈ ps, 1/(p:ℝ)
  let U := (100+C)/J
  have hw : 0 ≤ w := Finset.sum_nonneg fun _ _ => by positivity
  have hw' : w ≤ U := (actual_mass hp hj hja hR).trans
    (div_le_div_of_nonneg_right (le_add_of_nonneg_right hc.le) hj₀.le)
  have hn : nearbyWeight ps r (exp E) ≤ U^r :=
    (hnearT P R E hp hk hk' hR hRP he he').trans
      (pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_right (le_add_of_nonneg_left (by norm_num)) hj₀.le) _)
  have hA : 2*A ≤ (max (2*A) 1)^r :=
    (le_max_left _ _).trans (le_self_pow₀ (le_max_right _ _) (Nat.ne_of_gt hr))
  refine (h T P R E b ht hp he hb).trans ?_
  calc
    _ ≤ A * ((r.factorial:ℝ) * (U^r + U^r)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (add_le_add (pow_le_pow_left₀ hw hw' _) hn) (Nat.cast_nonneg _)) ha.le
    _ = (r.factorial:ℝ) * ((2*A) * U^r) := by ring
    _ ≤ (r.factorial:ℝ) * ((max (2*A) 1)^r * U^r) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hA
        (pow_nonneg (hw.trans hw') _)) (Nat.cast_nonneg _)
    _ = _ := by unfold U; rw [← mul_pow, mul_div_assoc]

end ShellAnalysis.V08
