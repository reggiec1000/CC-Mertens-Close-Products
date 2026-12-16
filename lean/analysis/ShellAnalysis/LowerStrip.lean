import ShellAnalysis.ShortStrip
import ShellAnalysis.OrdinaryBudget

/-!
# Lower part of the prime sum (§4)

Below the top strip the entire polynomial admits a short moment of order
⌊m(1+100V/J)⌋. This order pays for a bound of size J³ on the coefficient
square sum, uniformly in the whole range of levels.
-/

noncomputable section
open Real Filter
namespace ShellAnalysis
namespace LowerStrip

variable {H J V m a A B K C : ℝ} {r : ℕ} (q : Ordinary.Params H m J V a)
include q

private theorem square_sum (hJ : log H = J) (hk : 0 < K) (hB : 0 < B)
    (harmonic : ∀ x ≥ (1:ℝ), (∑ p ∈ primeCutoff x, 1/(p:ℝ)) ≤ B * (1+log x))
    (β : ℕ → ℂ) (hb : PrimeCoeffBound K (log m) a β) (c : ℝ) :
    (∑ p ∈ (primeCutoff a).filter (fun p : ℕ => 0 < log (p:ℝ) ∧ log (p:ℝ) ≤ c),
      ‖scaled β p‖^2) ≤ (8*K^2*B) * J^3 := by
  have hj := q.posJ
  have h1 : 1 ≤ m := by linarith only [q.hJ, q.hm]
  have ha : 1 ≤ a := by linarith only [q.hJ, q.width]
  have hla : log a ≤ J := by
    rw [← hJ]
    apply Real.log_le_log q.posa
    exact (le_mul_of_one_le_right q.posa.le h1).trans_eq q.length
  have coeff (p : ℕ) (hp : p ∈ primeCutoff a) : ‖β p‖ ≤ 2*K*J := by
    let y := log p / a
    have hy : y*(1-y) ≤ 1 := by nlinarith only [sq_nonneg (y - 1/2)]
    apply (hb p hp).trans
    calc
      _ ≤ K * (2*J) := by
        apply mul_le_mul_of_nonneg_left _ hk.le
        change 1 + log m * y * (1-y) ≤ 2*J
        linarith only [mul_le_mul_of_nonneg_left hy (log_nonneg h1), q.hi, q.hJ]
      _ = _ := by ring
  calc
    _ ≤ ∑ p ∈ primeCutoff a, ‖scaled β p‖^2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _)
    _ ≤ ∑ p ∈ primeCutoff a, (2*K*J)^2 * (1/(p:ℝ)) := by
      apply Finset.sum_le_sum
      intro p hp
      rw [scaled_square, ← mul_div_assoc, mul_one]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (coeff p hp) 2)
        (Nat.cast_nonneg p)
    _ ≤ (2*K*J)^2 * (B * (2*J)) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left ((harmonic a ha).trans
        (mul_le_mul_of_nonneg_left (by linarith only [hla, q.hJ]) hB.le)) (sq_nonneg _)
    _ = _ := by ring

private theorem lengths (hr : r = ⌊m*(1+100*V/J)⌋₊) :
    (r:ℝ) * (a*(1-100*V/J)) ≤ H ∧ (r:ℝ) ≤ 2*m := by
  have hj := q.posJ
  have hm := q.posm
  have hv := q.posV
  have h : 100*V/J ≤ 1 := (div_le_iff₀ hj).mpr (by linarith only [q.thin, hv])
  have hu : (r:ℝ) ≤ m*(1+100*V/J) := by rw [hr]; exact Nat.floor_le (by positivity)
  constructor
  · have he := mul_nonneg q.posa.le (sub_nonneg.mpr h)
    apply (mul_le_mul_of_nonneg_right hu he).trans
    rw [← q.length]
    linarith only [mul_nonneg (mul_pos q.posa hm).le (sq_nonneg (100*V/J))]
  · linarith only [hu, mul_le_mul_of_nonneg_left h hm.le]

private theorem rate (hr : r = ⌊m*(1+100*V/J)⌋₊)
    (hA : log A ≤ V) (hC : log (8*C) ≤ V) :
    log A + (r:ℝ) * (log (8*C) + 3*V - log m) ≤ -m*(log m + 3*V) := by
  have hj := q.posJ
  have hm := q.posm
  have hv := q.posV
  have h1 : 1 ≤ m := by linarith only [q.hJ, q.hm]
  have hlow : m * (1+100*V/J) ≤ (r:ℝ) + 1 := by rw [hr]; exact (Nat.lt_floor_add_one _).le
  have hgain := mul_le_mul_of_nonneg_left q.lo (show 0 ≤ m * (100*V/J) by positivity)
  rw [show m * (100*V/J) * (J/3) = 100*m*V/3 by field_simp] at hgain
  linarith only [hgain, mul_le_mul_of_nonneg_right hlow (log_nonneg h1), q.hi, q.hm,
    hA, mul_le_mul_of_nonneg_left hC (Nat.cast_nonneg (α := ℝ) r),
    mul_le_mul_of_nonneg_right (lengths q hr).2 hv.le, le_mul_of_one_le_left hv.le h1,
    le_mul_of_one_le_right hm.le q.hV, mul_pos hm hv]

private theorem markov (hr : r = ⌊m*(1+100*V/J)⌋₊)
    (ha : 0 < A) (hc : 0 < C) (hA : log A ≤ V) (hC : log (8*C) ≤ V)
    {X : ℝ} (hx : 0 ≤ X) (hx' : X ≤ C*J^3) :
    A * (r.factorial:ℝ) * X^r / (m/2)^(2*r) ≤ exp (-m*(log m+3*V)) := by
  have hm := q.posm
  have hj := q.posJ
  have hf : (r.factorial:ℝ) ≤ (r:ℝ)^r := by exact_mod_cast Nat.factorial_le_pow r
  have hbase : (r:ℝ) * (C*J^3) / (m/2)^2 ≤ exp (log (8*C) + 3*V - log m) := by
    calc
      _ ≤ (2*m)*(C*J^3)/(m/2)^2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (lengths q hr).2
          (by positivity)) (sq_nonneg _)
      _ = _ := by
        rw [exp_sub, exp_add, exp_log (by positivity : 0 < 8*C), exp_log hm, ← q.logJ,
          show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, exp_natCast_mul, exp_log hj]
        field_simp; ring
  calc
    _ ≤ A * (r:ℝ)^r * (C*J^3)^r / (m/2)^(2*r) :=
      div_le_div_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_left hf ha.le) (pow_le_pow_left₀ hx hx' r)
          (pow_nonneg hx _) (by positivity)) (by positivity)
    _ = A * ((r:ℝ) * (C*J^3) / (m/2)^2)^r := by
      rw [pow_mul, mul_assoc A, ← mul_pow, mul_div_assoc, ← div_pow]
    _ ≤ A * exp (log (8*C) + 3*V - log m)^r :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase r) ha.le
    _ = exp (log A + r * (log (8*C)+3*V-log m)) := by
      rw [exp_add, exp_log ha, exp_natCast_mul]
    _ ≤ _ := exp_le_exp.mpr (rate q hr hA hC)

end LowerStrip

/-- The extra V leaves room for a gain capped at 2V above the base U+V. -/
theorem lower_strip_three (A K : ℝ) (ha : 0 < A) (hk : 0 < K) :
    ∀ᶠ H : ℝ in atTop, ∀ m : ℝ,
      let J := log H
      let V := log J
      let a := H/m
      H^(1/3:ℝ) ≤ m → m ≤ 2*H/J → ∀ β : ℕ → ℂ, PrimeCoeffBound K (log m) a β →
      Hit A (exp H) (exp (-m*(log m+3*V)))
        (fun t => m/2 < ‖strip a 0 (a*(1-100*V/J)) β t‖) := by
  obtain ⟨B, hb, hB⟩ := prime_harmonic
  let C := 8*K^2*B
  have hc : 0 < C := by unfold C; positivity
  have ht : Tendsto (fun H : ℝ => log (log H)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_log_atTop
  filter_upwards [Ordinary.eventual_params, ht.eventually_ge_atTop (log A),
    ht.eventually_ge_atTop (log (8*C))] with H hg hA hC
  intro m J V a hlo hhi β hβ
  have q : Ordinary.Params H m J V a := hg m hlo hhi
  have hx := LowerStrip.square_sum q rfl hk hb hB β hβ (a*(1-100*V/J))
  have hp := short_strip (A := A) (a := a) (b := 0) β (LowerStrip.lengths q rfl).1
  exact Hit.single hp (half_pos q.posm) (fun _ h => h)
    (LowerStrip.markov q rfl ha hc hA hC (Finset.sum_nonneg fun _ _ => sq_nonneg _) hx)

/-- Retain the original exponent for the earlier covers. -/
theorem lower_strip (A K : ℝ) (ha : 0 < A) (hk : 0 < K) :
    ∀ᶠ H : ℝ in atTop, ∀ m : ℝ,
      let J := log H
      let V := log J
      let a := H/m
      H^(1/3:ℝ) ≤ m → m ≤ 2*H/J → ∀ β : ℕ → ℂ, PrimeCoeffBound K (log m) a β →
      Hit A (exp H) (exp (-m*(log m+2*V)))
        (fun t => m/2 < ‖strip a 0 (a*(1-100*V/J)) β t‖) := by
  filter_upwards [lower_strip_three A K ha hk, Ordinary.eventual_params] with H h hq
  intro m J V a hl hu β hβ
  have q : Ordinary.Params H m J V a := hq m hl hu
  apply (h m hl hu β hβ).weaken (fun _ he => he)
  exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left
    (by linarith only [q.hV] : log m + 2*V ≤ log m + 3*V) (neg_nonpos.mpr q.posm.le))

end ShellAnalysis
