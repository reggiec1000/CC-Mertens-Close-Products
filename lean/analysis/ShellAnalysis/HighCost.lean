import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Markov cost of one long piece in the top strip (§4.4)

With the allocated threshold and moment order, the factorial estimate
leaves a factor proportional to V⁴a/(mJ²) in the base. When J/a ≥ 0.4
we retain the extra 1/J. On the other pieces the larger order pays for
discarding it. All constants are fixed before H tends to infinity.
-/

noncomputable section
open Real Filter

namespace ShellAnalysis
namespace HighCost

variable {H J V δ m a C t q τ s : ℝ} {r : ℕ}

private theorem growth (C : ℝ) (hd : 0 < δ) :
    ∀ᶠ H : ℝ in atTop,
      0 < H ∧ 1 ≤ log H ∧ 1 ≤ log (log H) ∧
      (log H)^3 ≤ H ∧ 2 * log (log H) ≤ δ * log H ∧
      1 ≤ δ * log (log H) ∧
      log (24*C^3) + 4 * log (log (log H)) ≤ δ * log (log H) := by
  have ht : Tendsto (fun H : ℝ => log (log H)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_log_atTop
  filter_upwards [eventually_gt_atTop (0:ℝ), tendsto_log_atTop.eventually_ge_atTop 1,
    ht.eventually_ge_atTop 1, ht.eventually_ge_atTop (1/δ),
    ht.eventually_ge_atTop (2 * log (24*C^3) / δ),
    (isLittleO_pow_log_id_atTop (n := 3)).eventuallyLE,
    tendsto_log_atTop.eventually (isLittleO_log_id_atTop.bound (show 0 < δ/2 by positivity)),
    ht.eventually (isLittleO_log_id_atTop.bound (show 0 < δ/8 by positivity))]
      with H hH hJ hV hp hc h₁ h₂ h₃
  have hj := zero_lt_one.trans_le hJ
  have hv := zero_lt_one.trans_le hV
  simp only [id_eq, Real.norm_of_nonneg hH.le, Real.norm_of_nonneg hj.le,
    Real.norm_of_nonneg hv.le, Real.norm_of_nonneg (log_nonneg hV),
    Real.norm_of_nonneg (pow_nonneg hj.le 3)] at h₁ h₂ h₃
  exact ⟨hH, hJ, hV, h₁, by linarith only [h₂], by linarith only [(div_le_iff₀ hd).mp hp],
    by linarith only [h₃, (div_le_iff₀ hd).mp hc]⟩

private theorem order (hh : 0 < H) (hj : 0 < J) (hv : 0 < V)
    (hm : J ≤ m) (ha : H/m/4 ≤ a) (ha' : a ≤ H/m)
    (ht : 0 < t) (ht' : t ≤ 2) (hthin : 2*V ≤ J) (hpad : 1 ≤ δ*V)
    (hr : r = ⌊(1+t*V/J)*H/a⌋₊) :
    (t-δ)*V*m/J ≤ (r:ℝ) - m ∧ (r:ℝ) ≤ 8*m := by
  have hm' := hj.trans_le hm
  have haa : 0 < a := (show 0 < H/m/4 by positivity).trans_le ha
  have hlow : m ≤ H/a := (le_div_iff₀ haa).mpr (by
    linarith only [(le_div_iff₀ hm').mp ha'])
  have hhigh : H/a ≤ 4*m := (div_le_iff₀ haa).mpr (by
    have h : H/m ≤ 4*a := by linarith only [ha]
    linarith only [(div_le_iff₀ hm').mp h])
  have hscale : 1+t*V/J ≤ 2 := by
    have : t*V/J ≤ 1 := (div_le_iff₀ hj).mpr (by
      linarith only [hthin, mul_le_mul_of_nonneg_right ht' hv.le])
    linarith only [this]
  have hround : 1 ≤ δ*V*m/J := by
    rw [le_div_iff₀ hj]
    linarith only [hm, mul_le_mul_of_nonneg_right hpad hm'.le]
  subst r
  constructor
  · have hb := Nat.lt_floor_add_one ((1+t*V/J)*H/a)
    have hl : (1+t*V/J)*m ≤ (1+t*V/J)*H/a := by
      rw [mul_div_assoc _ H a]
      exact mul_le_mul_of_nonneg_left hlow (by positivity)
    linarith only [hb, hl, hround,
      show (1+t*V/J)*m - δ*V*m/J = m + (t-δ)*V*m/J by ring]
  · apply (Nat.floor_le (by positivity)).trans
    rw [mul_div_assoc _ H a]
    exact (mul_le_mul hscale hhigh (by positivity) (by norm_num)).trans_eq (by ring)

private theorem exponent (hj : 0 < J) (hv : 0 < V) (hm : 0 < m)
    (hd : 0 < δ) (hd' : δ ≤ 1/10) (ht : δ ≤ t) (ht' : t ≤ 2) (hq : 0 ≤ q)
    (hmargin : 1+2*τ+11*δ ≤ t+q) (hlog : (1-δ)*J ≤ log m)
    (hlo : (t-δ)*V*m/J ≤ (r:ℝ)-m) (hhi : (r:ℝ) ≤ 8*m) :
    m * (log m + (1+2*τ)*V) ≤ (r:ℝ) * (log m + q*V - δ*V) := by
  have htδ := sub_nonneg.mpr ht
  have hrest : (t-δ)*(1-δ)*m*V ≤ ((r:ℝ)-m)*log m := by
    have hl : 0 ≤ (t-δ)*V*m/J := by positivity
    calc
      _ = ((t-δ)*V*m/J)*((1-δ)*J) := by field_simp
      _ ≤ _ := mul_le_mul hlo hlog (mul_nonneg (by linarith only [hd']) hj.le) (hl.trans hlo)
  have hmin : m ≤ (r:ℝ) := sub_nonneg.mp (le_trans (by positivity) hlo)
  have hb : 1+2*τ ≤ (t-δ)*(1-δ) + q - 8*δ := by
    linarith only [hmargin, mul_le_mul_of_nonneg_right ht' hd.le, sq_nonneg δ]
  linarith only [hrest, mul_le_mul_of_nonneg_right hmin (mul_nonneg hq hv.le),
    mul_le_mul_of_nonneg_right hhi (mul_nonneg hd.le hv.le),
    mul_le_mul_of_nonneg_right hb (mul_pos hm hv).le]

private theorem markov (hj : 0 < J) (hv : 0 < V) (hm : 0 < m)
    (ha : 0 < a) (hc : 0 < C) (hhi : (r:ℝ) ≤ 8*m)
    (hz : a * exp (q*V) ≤ 3*J^2)
    (hc' : log (24*C^3) + 4 * log V ≤ δ * V) :
    ((r.factorial:ℝ) * (C/a)^r) / (m / (C*V^2*(a/J)))^(2*r) ≤
      exp (-(r:ℝ) * (log m + q*V - δ*V)) := by
  have hf : (r.factorial : ℝ) ≤ (r:ℝ)^r := by exact_mod_cast Nat.factorial_le_pow r
  have he : 24*C^3*V^4 ≤ exp (δ*V) := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity),
      log_mul (by positivity) (by positivity), log_pow, log_exp]
    norm_num
    exact hc'
  have hb : (r:ℝ) * (C/a) / (m/(C*V^2*(a/J)))^2 ≤
      exp (-(log m + q*V - δ*V)) := by
    rw [neg_sub, exp_sub, exp_add, exp_log hm]
    calc
      _ = (r:ℝ) * (a * exp (q*V)) * (C^3 * V^4) / (m^2 * J^2 * exp (q*V)) := by
        field_simp
      _ ≤ (8*m) * (3*J^2) * (C^3 * V^4) / (m^2 * J^2 * exp (q*V)) := by
        gcongr
      _ = (24*C^3*V^4)/(m*exp (q*V)) := by field_simp; norm_num
      _ ≤ _ := div_le_div_of_nonneg_right he (by positivity)
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hf
    (show 0 ≤ (C/a)^r by positivity))
    (show 0 ≤ (m / (C*V^2*(a/J)))^(2*r) by positivity)).trans
  rw [← mul_pow, pow_mul, ← div_pow, neg_mul, ← mul_neg, exp_natCast_mul]
  exact pow_le_pow_left₀ (by positivity) hb _

end HighCost

/-- Markov's inequality on one long piece reaches the required rate
uniformly in the upper range of levels. -/
theorem eventual_high_cost (τ s C : ℝ) (ht : 0 < τ) (hs : 2*τ < s)
    (hs' : s < 1/2) (hc : 0 < C) :
    ∀ᶠ H : ℝ in atTop, ∀ m a : ℝ,
      let J := log H
      let V := log J
      let t := if J/a < 0.4 then (2:ℝ) else s
      let r := ⌊(1+t*V/J)*H/a⌋₊
      H / J^(3/2:ℝ) ≤ m → m ≤ 2*H/J → (H/m)/4 ≤ a → a ≤ H/m →
      ((r.factorial:ℝ) * (C/a)^r) / (m / (C*V^2*(a/J)))^(2*r) ≤
        exp (-m * (log m + (1+2*τ)*V)) := by
  let δ := (s - 2*τ)/16
  have hd : 0 < δ := by unfold δ; linarith
  have hd' : δ ≤ 1/10 := by unfold δ; linarith
  have hds : δ ≤ s := by unfold δ; linarith
  have hgap : 2*τ+11*δ ≤ s := by unfold δ; linarith
  filter_upwards [HighCost.growth C hd] with H hg
  intro m a J V t r hml _ hla hua
  obtain ⟨hh, hJ, hV, hcube, hthin, hpad, hconst⟩ := hg
  have hj : 0 < J := zero_lt_one.trans_le hJ
  have hv : 0 < V := zero_lt_one.trans_le hV
  have hm2 : H/J^2 ≤ m := by
    have hp : J^(3/2:ℝ) ≤ J^2 := by
      simpa using Real.rpow_le_rpow_of_exponent_le hJ (show (3/2:ℝ) ≤ 2 by norm_num)
    exact (div_le_div_of_nonneg_left hh.le (by positivity) hp).trans hml
  have hmJ : J ≤ m := by
    apply le_trans _ hm2
    rw [le_div_iff₀ (by positivity), ← pow_succ']
    exact hcube
  have hm := hj.trans_le hmJ
  have ha := (show 0 < H/m/4 by positivity).trans_le hla
  have hlog : (1-δ)*J ≤ log m := by
    have hx := Real.log_le_log (by positivity) hm2
    rw [log_div hh.ne' (by positivity), log_pow] at hx
    norm_num at hx
    change 2*V ≤ δ*J at hthin
    change J ≤ log m + 2*V at hx
    linarith only [hx, hthin]
  let q := if J/a < 0.4 then (0:ℝ) else 1
  have hcases : δ ≤ t ∧ t ≤ 2 ∧ 0 ≤ q ∧ 1+2*τ+11*δ ≤ t+q ∧
      a * exp (q*V) ≤ 3*J^2 := by
    unfold t q
    split
    · have haa : a ≤ J^2 := by
        apply hua.trans
        rw [div_le_iff₀ hm, mul_comm]
        exact (div_le_iff₀ (by positivity)).mp hm2
      simp only [zero_mul, exp_zero, mul_one]
      exact ⟨by linarith, le_rfl, le_rfl, by linarith, by linarith [sq_nonneg J]⟩
    · rename_i h
      have haa : a ≤ 3*J := by
        linarith only [(le_div_iff₀ ha).mp (not_lt.mp h), hj]
      rw [one_mul, show exp V = J from exp_log hj]
      exact ⟨hds, by linarith, zero_le_one, by linarith,
        by linarith only [mul_le_mul_of_nonneg_right haa hj.le]⟩
  obtain ⟨ht₀, ht₁, hq, hmargin, hz⟩ := hcases
  have hl : 2*V ≤ J := hthin.trans (mul_le_of_le_one_left hj.le (by linarith only [hd']))
  obtain ⟨hlo, hhi⟩ := HighCost.order hh hj hv hmJ hla hua (hd.trans_le ht₀) ht₁ hl
    hpad (show r = ⌊(1+t*V/J)*H/a⌋₊ from rfl)
  apply (HighCost.markov hj hv hm ha hc hhi hz hconst).trans
  rw [exp_le_exp, neg_mul, neg_mul, neg_le_neg_iff]
  exact HighCost.exponent hj hv hm hd hd' ht₀ ht₁ hq hmargin hlog hlo hhi

end ShellAnalysis
