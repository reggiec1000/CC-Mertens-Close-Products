import ShellAnalysis.NearbyCharacters08
import ShellAnalysis.BandIntegral08
import ShellAnalysis.Paper2

/-! # Paper 1, §4.2. The integral throughout the critical range

Use the same θ from the product-set theorem for every band and order.
The growth allowance is a fixed positive multiple of kH.
-/
noncomputable section
namespace ShellAnalysis.V08
open Real Filter MeasureTheory ShellAnalysis.Paper2

/-- Uniform control of the off-diagonal from the published Bourgain
input. Keep the prime mass and the order bound for the diagonal too. -/
theorem critical_nearby (hB : Bourgain) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ T : ℝ in atTop,
      let H := log T
      let J := log H
      ∀ P R E : ℝ,
        let k := J / log P
        let r := ⌊(H+E)/log P⌋₊
        let ps := primesBetween R P
        1 < P → 2/5 ≤ k → k ≤ 3/5 → P^(1-4/J) ≤ R →
        0 ≤ E → E ≤ δ*k*H →
        0 < J ∧ 1 ≤ r ∧ (∑ p ∈ ps, 1/(p:ℝ)) ≤ 100/J ∧
          nearbyWeight ps r (exp E) ≤ 2 * (101/J)^r := by
  obtain ⟨θ,ht,_,hall⟩ := paper1_critical_of_bourgain hB
  refine ⟨criticalLambda θ,criticalLambda_pos ht,?_⟩
  filter_upwards [tendsto_log_atTop.eventually hall,
    tendsto_log_atTop.eventually (eventual_critical (show (0:ℝ) < 1 by norm_num) 0)]
    with T hcrit hg
  intro H J P R E k r ps hp hk hk' hR he he'
  let a := log P
  have ha : 0 < a := log_pos hp
  have hk₀ : |J/a - 1/2| ≤ 1/10 := by
    change |k - 1/2| ≤ 1/10
    rw [abs_le]
    constructor <;> linarith only [hk,hk']
  obtain ⟨hj,hh,_⟩ := hg a ha hk₀
  have hj₀ : 0 < J := by linarith only [show 20 ≤ J from hj]
  have hh₀ : 0 < H := by linarith only [ha, show 20*a ≤ H from hh]
  have hja : J ≤ log P := by
    linarith only [ha,(div_le_iff₀ ha).mp hk']
  have hmem (p : ℕ) (h : p ∈ ps) :
      Nat.Prime p ∧ exp (a*(1-4/J)) ≤ (p:ℝ) ∧ (p:ℝ) ≤ exp a := by
    obtain ⟨hpr,hl,hu⟩ := actual_primes hp p h
    unfold a
    rw [← rpow_def_of_pos (zero_lt_one.trans hp),exp_log (zero_lt_one.trans hp)]
    exact ⟨hpr,hR.trans hl.le,hu⟩
  have hr : 1 ≤ r := by
    apply Nat.le_floor
    rw [Nat.cast_one]
    exact (one_le_div ha).mpr (by linarith only [ha,show 20*a ≤ H from hh,he])
  have hw := actual_mass hp hj hja hR
  refine ⟨hj₀,hr,hw,?_⟩
  have hsum := (hcrit a ha hk₀ ps hmem E he he').2
  refine (critical_pair_bound ps ha hj hh ht hk₀ he he' hmem hsum).trans ?_
  let w := ∑ p ∈ ps, 1/(p:ℝ)
  have hw₀ : 0 ≤ w := Finset.sum_nonneg fun _ _ => by positivity
  have hw' : w + 1/J ≤ 101/J := by
    refine (add_le_add hw (le_refl (1/J))).trans_eq ?_
    ring
  have hexp : exp (-(θ/5)*H/8) ≤ 1 := by
    apply exp_le_one_iff.mpr
    have h : 0 ≤ θ/5 * H / 8 := by positivity
    linarith only [h]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_of_le_one_right (pow_nonneg (add_nonneg hw₀ (by positivity)) _) hexp).trans
      (pow_le_pow_left₀ (add_nonneg hw₀ (by positivity)) hw' _)) (by norm_num)

/-- The original integral with the full excess allowance of Theorem 2
on 2/5 ≤ k ≤ 3/5. The only external hypothesis is Bourgain. -/
theorem theorem2_critical (hB : Bourgain) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ᶠ T : ℝ in atTop,
      let H := log T
      let J := log H
      ∀ P R E : ℝ, ∀ b : ℕ → ℂ,
        let k := J / log P
        let r := ⌊(H+E)/log P⌋₊
        1 < P → 2/5 ≤ k → k ≤ 3/5 → P^(1-4/J) ≤ R → R < P →
        0 ≤ E → E ≤ δ*k*H → (∀ p, ‖b p‖ ≤ 1) →
        (∫ t in Set.Icc T (2*T), ‖primeSum R P b t‖^(2*r)) / T ≤
          (r.factorial:ℝ) * (C/J)^r := by
  obtain ⟨δ,hd,hpair⟩ := critical_nearby hB
  obtain ⟨A,ha,hint⟩ := real_band_reduction
  refine ⟨δ,max (3*A) 1 * 101,hd,by positivity,?_⟩
  filter_upwards [hpair, eventually_ge_atTop (1:ℝ)] with T hpairs ht
  intro H J P R E b k r hp hk hk' hR _ he he' hb
  obtain ⟨hj,hr,hw,hn⟩ := hpairs P R E hp hk hk' hR he he'
  let w := ∑ p ∈ primesBetween R P, 1/(p:ℝ)
  have hw₀ : 0 ≤ w := Finset.sum_nonneg fun _ _ => by positivity
  have hw' : w ≤ 101/J := hw.trans (div_le_div_of_nonneg_right (by norm_num) hj.le)
  have hA : 3*A ≤ (max (3*A) 1)^r :=
    (le_max_left _ _).trans (le_self_pow₀ (le_max_right _ _) (Nat.ne_of_gt hr))
  refine (hint T P R E b ht hp he hb).trans ?_
  calc
    _ ≤ A * ((r.factorial:ℝ) * ((101/J)^r + 2*(101/J)^r)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (add_le_add (pow_le_pow_left₀ hw₀ hw' _) hn) (Nat.cast_nonneg _)) ha.le
    _ = (r.factorial:ℝ) * ((3*A) * (101/J)^r) := by ring
    _ ≤ (r.factorial:ℝ) * ((max (3*A) 1)^r * (101/J)^r) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hA
        (pow_nonneg (hw₀.trans hw') _)) (Nat.cast_nonneg _)
    _ = _ := by rw [← mul_pow, mul_div_assoc]

/-- The unequal-product estimate still needed in §4.3. The upper
endpoint is strict because the critical theorem includes k = 2/5. -/
def LowerNearby : Prop :=
  ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ᶠ T : ℝ in atTop,
    let H := log T
    let J := log H
    ∀ P R E : ℝ,
      let k := J / log P
      let r := ⌊(H+E)/log P⌋₊
      1 < P → 1/J ≤ k → k < 2/5 → P^(1-4/J) ≤ R → R < P →
      0 ≤ E → E ≤ δ*k*H →
      nearbyWeight (primesBetween R P) r (exp E) ≤ (C/J)^r

/-- A common length allowance and constant across both ranges. -/
theorem nearby_of_lower (hB : Bourgain) (hlower : LowerNearby) : NearbyBound := by
  obtain ⟨δ,hd,hcrit⟩ := critical_nearby hB
  obtain ⟨δ₁,C,hl,hc,hsmall⟩ := hlower
  refine ⟨min δ δ₁,202+C,lt_min hd hl,by positivity,?_⟩
  filter_upwards [hcrit,hsmall,tendsto_log_atTop.eventually_gt_atTop 1]
    with T hu hlo hH
  intro H J P R E k r hp hk hk' hR hRP he he'
  have hj : 0 < J := log_pos hH
  have hh : 0 < H := zero_lt_one.trans hH
  have hk₀ : 0 ≤ k := (by positivity : 0 ≤ 1/J).trans hk
  rcases lt_or_ge k (2/5) with hx|hx
  · have hel := he'.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (min_le_right δ δ₁) hk₀) hh.le)
    exact (hlo P R E hp hk hx hR hRP he hel).trans
      (pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_right (le_add_of_nonneg_left (by norm_num)) hj.le) _)
  · have heu := he'.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (min_le_left δ δ₁) hk₀) hh.le)
    obtain ⟨_,hr,_,hw⟩ := hu P R E hp hx hk' hR he heu
    refine hw.trans ?_
    calc
      _ ≤ (2:ℝ)^r * (101/J)^r := mul_le_mul_of_nonneg_right
        (le_self_pow₀ (by norm_num) (Nat.ne_of_gt hr)) (by positivity)
      _ = (202/J)^r := by rw [← mul_pow, ← mul_div_assoc]; norm_num
      _ ≤ _ := pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_right (le_add_of_nonneg_right hc.le) hj.le) _

theorem theorem2_of_lower (hB : Bourgain) (hlower : LowerNearby) : Theorem2 :=
  theorem2_of_nearby (nearby_of_lower hB hlower)

end ShellAnalysis.V08
