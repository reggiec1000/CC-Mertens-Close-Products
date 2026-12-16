import ShellAnalysis.ShiftScale08

/-! # Paper 1, §6.1. The signed shifts and the final power saving

A bound on ξ controls the shifts uniformly. Four dyadic counts, the
factorial and the logarithmic losses use at most half the saving. -/
namespace ShellAnalysis.V08
open Real Finset

theorem pas_shift {H J m u δ η : ℝ} {t : ℤ} (hh : 0 < H) (hj : 0 < J)
    (hm : 0 < m) (hξ : m*J^2/H ≤ u) (he : η ≤ 1) (hd : 2*u ≤ δ*J)
    (ht : t ∈ signedOffsets (exp (η*m*J))) :
    t ≠ 0 ∧ |(t:ℝ)| ≤ exp (δ/2*H) := by
  obtain ⟨ht₀,ht'⟩ := mem_erase.mp ht
  have hcast : |(t:ℝ)| ≤ (⌊exp (η*m*J)⌋₊:ℝ) := by
    have hi : |t| ≤ (⌊exp (η*m*J)⌋₊:ℤ) := abs_le.mpr (mem_Icc.mp ht')
    exact_mod_cast hi
  refine ⟨ht₀,hcast.trans ((Nat.floor_le (exp_pos _).le).trans (exp_le_exp.mpr ?_))⟩
  have hbudget : m*J ≤ δ/2*H := by
    apply le_of_mul_le_mul_right _ hj
    linarith only [(div_le_iff₀ hh).mp hξ,mul_le_mul_of_nonneg_right hd hh.le]
  linarith only [hbudget,mul_le_mul_of_nonneg_right he (mul_nonneg hm.le hj.le)]

theorem pas_cost {H J a m W g u : ℝ} {k : ℕ}
    (s : ShiftScale H J a m) (hw : 0 < W) (hw' : W ≤ J)
    (hk : (k:ℝ) ≤ 2*m) (hξ : m*J^2/H ≤ u) (hg : 60*u ≤ g*J) :
    (10*H)*(10*H)*(10*H)*(10*H) * ((k.factorial:ℝ)*(W*(2*H)^4 / exp (g*H))) ≤
      exp (-(g/2*H)) := by
  have hh := (exp_pos J).trans_eq s.height
  have hj : 0 < J := by linarith only [s.large]
  have hm : 1 ≤ m := by linarith only [s.large,s.room,s.lower,s.upper]
  have hka : (k:ℝ) ≤ H := by
    have ha : 2 ≤ a := by linarith only [s.room,s.large]
    linarith only [hk,s.length,mul_le_mul_of_nonneg_left ha (zero_le_one.trans hm)]
  have hfact : 0 < (k.factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hfac : log (k.factorial:ℝ) ≤ (k:ℝ)*J := by
    have hf : (k.factorial:ℝ) ≤ (k:ℝ)^k := by exact_mod_cast Nat.factorial_le_pow k
    have hb := log_le_log hfact (hf.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hka k))
    rwa [log_pow, ← s.height,log_exp] at hb
  have hlogH : log H = J := by rw [← s.height,log_exp]
  have h10 : log (10*H) ≤ 2*J := by
    rw [log_mul (by norm_num) hh.ne',hlogH]
    linarith only [s.large,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10)]
  have h2 := (log_le_log (by positivity : 0 < 2*H)
    (show 2*H ≤ 10*H by linarith only [hh])).trans h10
  have hW : log W ≤ J := by linarith only [log_le_sub_one_of_pos hw,hw']
  have hbudget : 30*m*J ≤ g/2*H := by
    apply le_of_mul_le_mul_right _ hj
    linarith only [(div_le_iff₀ hh).mp hξ,mul_le_mul_of_nonneg_right hg hh.le]
  rw [show (10*H)*(10*H)*(10*H)*(10*H) = (10*H)^4 by ring,
    ← log_le_iff_le_exp (by positivity),log_mul (by positivity) (by positivity),log_pow,
    log_mul hfact.ne' (by positivity),log_div (by positivity) (exp_pos _).ne',
    log_mul hw.ne' (by positivity),log_pow,log_exp,Nat.cast_ofNat]
  linarith only [h10,h2,hW,hfac,hbudget,hj,
    mul_le_mul_of_nonneg_right hk hj.le,le_mul_of_one_le_left hj.le hm]

end ShellAnalysis.V08
