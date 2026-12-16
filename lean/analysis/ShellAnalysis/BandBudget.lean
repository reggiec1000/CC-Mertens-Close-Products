import ShellAnalysis.BandSizes
import ShellAnalysis.PrimeData
import ShellAnalysis.PrimeMoment

/-!
# Combining the uniform estimates in §3.4

Write X = C P / log P and q = P/H. The Rankin cutoff is q^ℓ.
The principal term uses D ≤ H^ℓ. In the other term, the short power
cancels q^v. The loss q^(ℓ−v) is at most exp(10r), and D is paid for
by the remaining nonprincipal powers. The final constant is independent
of H, P, r and the number of cancelled factors.
-/

noncomputable section
namespace ShellAnalysis
open Real Shell.Examples Shell.CloseMoment ShellAnalysis.CloseProducts
namespace BandSizes

variable {P r ℓ v D : ℕ} {H C k : ℝ}

theorem cutoff_eq (s : BandSizes H P r ℓ v D) (hk : (P:ℝ)^k = H) :
    cutoff P ℓ (1-k) = ((P:ℝ)/H)^ℓ := by
  have hp := zero_lt_one.trans (Nat.one_lt_cast.mpr s.hp : (1:ℝ) < P)
  rw [cutoff, mul_comm (ℓ:ℝ), rpow_mul_natCast hp.le, ← hk, rpow_sub hp, rpow_one]

private theorem factorial_le (n : ℕ) : (Shell.Multiplicity.factorial n : ℝ) ≤ (n:ℝ)^n := by
  induction n with
  | zero => simp [Shell.Multiplicity.factorial]
  | succ n ih =>
    rw [Shell.Multiplicity.factorial, Nat.cast_mul, pow_succ']
    exact mul_le_mul_of_nonneg_left (ih.trans
      (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (Nat.le_succ n)) n)) (by positivity)

theorem residue_loss (s : BandSizes H P r ℓ v D) (hPH : H ≤ (P:ℝ)) :
    ((P:ℝ)/H)^ℓ * (H/P)^v ≤ exp (10*(r:ℝ)) := by
  have hp := zero_lt_one.trans (Nat.one_lt_cast.mpr s.hp : (1:ℝ) < P)
  have hh := zero_lt_one.trans_le s.hH
  have hlog := log_nonneg s.hH
  have hdiff := sub_nonneg.mpr (log_le_log hh hPH)
  rw [← log_le_iff_le_exp (by positivity), log_mul (by positivity) (by positivity),
    log_pow, log_pow, log_div hp.ne' hh.ne', log_div hh.ne' hp.ne']
  rw [show (ℓ:ℝ) * (log P - log H) + v * (log H - log P) =
      ((ℓ:ℝ)-v)*(log P - log H) by ring]
  rcases le_total (0:ℝ) ((ℓ:ℝ)-v) with h|h
  · exact (mul_le_mul_of_nonneg_left (sub_le_self _ hlog) h).trans s.slack
  · exact (mul_nonpos_of_nonpos_of_nonneg h hdiff).trans (by positivity)

theorem diagonal (s : BandSizes H P r ℓ v D) (hc : 1 ≤ C)
    (hk : (P:ℝ)^k = H) (hPH : H ≤ (P:ℝ)) :
    let X := C * P / log P
    cutoff P ℓ (1-k) * ((Shell.Multiplicity.factorial v : ℝ) * X ^ v) ≤
      exp (10*(r:ℝ)) * X^(2*v) := by
  intro X
  have hp := zero_lt_one.trans (Nat.one_lt_cast.mpr s.hp : (1:ℝ) < P)
  have hh := zero_lt_one.trans_le s.hH
  have ha := log_pos (Nat.one_lt_cast.mpr s.hp : (1:ℝ) < P)
  have hc' := zero_lt_one.trans_le hc
  have hx : 0 ≤ X := by unfold X; positivity
  have hv : (v:ℝ) ≤ H / P * X := by
    refine s.short_order.trans ?_
    calc
      _ ≤ C * (H / log P) := le_mul_of_one_le_left (by positivity) hc
      _ = H / P * X := by unfold X; field_simp
  have hf := (factorial_le v).trans (pow_le_pow_left₀ (Nat.cast_nonneg v) hv v)
  rw [s.cutoff_eq hk]
  calc
    _ ≤ ((P:ℝ)/H)^ℓ * ((H / P * X)^v * X^v) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hf (by positivity)) (by positivity)
    _ = ((P:ℝ)/H)^ℓ * (H/P)^v * X^(2*v) := by
      rw [mul_pow, two_mul v, pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (s.residue_loss hPH) (by positivity)

theorem principal_cost (s : BandSizes H P r ℓ v D) (hk : (P:ℝ)^k = H) :
    (D:ℝ) * cutoff P ℓ (1-k) * (4 / (P:ℝ))^ℓ ≤ exp (10*(r:ℝ)) := by
  have hp := zero_lt_one.trans (Nat.one_lt_cast.mpr s.hp : (1:ℝ) < P)
  have hh := zero_lt_one.trans_le s.hH
  have hd : (0:ℝ) < D := Nat.cast_pos.mpr s.hD
  have hdh : (D:ℝ) ≤ H^ℓ := by
    rw [← log_le_log_iff hd (by positivity), log_pow]
    exact s.principal
  rw [s.cutoff_eq hk]
  calc
    _ ≤ H^ℓ * ((P:ℝ)/H)^ℓ * (4 / (P:ℝ))^ℓ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdh (by positivity)) (by positivity)
    _ = (4:ℝ)^ℓ := by
      rw [← mul_pow, ← mul_pow]
      congr 1
      field_simp
    _ ≤ _ := by
      rw [← log_le_iff_le_exp (by positivity), log_pow]
      have h := log_le_sub_one_of_pos (show (0:ℝ) < 4 by norm_num)
      have he : (ℓ:ℝ) ≤ r := Nat.cast_le.mpr s.ell_le
      nlinarith [Nat.cast_nonneg (α := ℝ) ℓ]

theorem nonprincipal_cost (s : BandSizes H P r ℓ v D)
    {j u : ℕ} (hju : j+u = r) (hj : P^j ≤ 2^j * D) :
    (D:ℝ) * ((((ℓ:ℝ)+1)*log P)/√(P:ℝ))^(u-2*v) ≤ 1 := by
  have hp := zero_lt_one.trans (Nat.one_lt_cast.mpr s.hp : (1:ℝ) < P)
  have ha := log_pos (Nat.one_lt_cast.mpr s.hp : (1:ℝ) < P)
  have hd : (0:ℝ) < D := Nat.cast_pos.mpr s.hD
  rw [← log_le_log_iff (by positivity) zero_lt_one, log_one, log_mul hd.ne'
    (by positivity), log_pow, log_div (by positivity) (by positivity), log_sqrt hp.le]
  linarith [s.decay j u hju hj]

/-- The two terms of the envelope share X^u after charging the diagonal.
This lets one bound work for every mask and both kinds of character. -/
private theorem combine {j u r v : ℕ} {X q K L δ U ρ N : ℝ}
    (hr : 1 ≤ r) (hju : j+u = r) (hu : 2*v ≤ u)
    (hn : 0 ≤ N) (hnx : N ≤ X) (hk : 0 ≤ K) (hl : 0 ≤ L)
    (hp : δ*U*ρ ≤ L) (hχ : δ*q^(u-2*v) ≤ 1) :
    N^j * (δ * envelope X (X*q) ρ U (L * X^(2*v)) K u v) ≤
      (2:ℝ)^r * K * L * X^r := by
  have hx := hn.trans hnx
  have hχ' : L * (δ * q^(u-2*v)) ≤ L := by
    simpa using mul_le_mul_of_nonneg_left hχ hl
  have ha : δ*U*ρ + L * (δ*q^(u-2*v)) ≤ 2*L := by linarith
  have he : δ * envelope X (X*q) ρ U (L * X^(2*v)) K u v =
      K * (δ*U*ρ + L*(δ*q^(u-2*v))) * X^u := by
    have hpow : X^(2*v) * X^(u-2*v) = X^u := by rw [← pow_add, Nat.add_sub_of_le hu]
    rw [envelope, mul_pow, mul_add δ, mul_add K, add_mul]
    congr 1
    · ring
    · calc
        _ = K * (L * (δ * q^(u-2*v))) * (X^(2*v) * X^(u-2*v)) := by ring
        _ = _ := by rw [hpow]
  have htwo : (2:ℝ) ≤ 2^r := by
    simpa using pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) hr
  rw [he]
  calc
    _ ≤ N^j * (K * (2^r*L) * X^u) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (ha.trans (mul_le_mul_of_nonneg_right htwo hl)) hk) (by positivity)) (by positivity)
    _ ≤ X^j * (K * (2^r*L) * X^u) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hn hnx j) (by positivity)
    _ = _ := by rw [← hju, pow_add X]; ring

/-- This explicit witness for R depends only on the constant from the prime estimates. -/
def uniformR (C : ℝ) := 2 * exp (2*C) * exp 10 * C

theorem uniformR_ge {C : ℝ} (hc : 1 ≤ C) : C ≤ uniformR C := by
  have hc' := zero_lt_one.trans_le hc
  apply le_mul_of_one_le_left hc'.le
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_exp_iff.mpr (by positivity)))
    (one_le_exp_iff.mpr (by norm_num))

/-- Construct the full finite Band record without assuming the envelope,
the moment estimate, or any distribution statement for prime products. -/
def toBand (s : BandSizes H P r ℓ v D) (hc : 1 ≤ C)
    (hlt : k < 1) (hk : (P:ℝ)^k = H) (p : PrimeEstimates P ℓ k H C) :
    Band P r (exp H) (uniformR C) := by
  have hp : (1:ℝ) < P := Nat.one_lt_cast.mpr s.hp
  have hp0 := zero_lt_one.trans hp
  have ha := log_pos hp
  have hh := zero_lt_one.trans_le s.hH
  have hc0 := zero_lt_one.trans_le hc
  have hPH : H ≤ (P:ℝ) := by
    rw [← hk]
    simpa using rpow_le_rpow_of_exponent_le hp.le hlt.le
  let X := C * P / log P
  let q := (((ℓ:ℝ)+1)*log P)/√(P:ℝ)
  let K := exp (2*C) ^ r
  let L := exp (10 * (r:ℝ))
  have hk0 : 0 ≤ K := by unfold K; positivity
  have hl0 : 0 ≤ L := (exp_pos _).le
  have hR := uniformR_ge hc
  refine {
    L := 2*P, ℓ := ℓ, v := v, D := D, S := p.S, β := 1-k,
    X := X, M := X*q, ρ := (4/(P:ℝ))^ℓ, C := X, E := L*X^(2*v), K := K,
    hp := s.hp, hr := s.hr, hR := hc0.le.trans hR, len := s.len, sizes := s.sizes,
    hβ := sub_pos.mpr hlt, euler := ?_, major := p.major, squares := p.squares,
    save := s.diagonal hc hk hPH, mass := p.mass, nonprincipal := p.nonprincipal,
    hX := by unfold X; positivity
    hM := by unfold X q; positivity
    hρ := by positivity
    hK := hk0
    prime_count := p.prime_count.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hR hp0.le) ha.le)
    scalar := ?_
  }
  · apply p.euler.trans
    unfold K
    rw [← exp_natCast_mul, exp_le_exp, mul_div_assoc]
    linarith [mul_le_mul_of_nonneg_left s.order hc0.le]
  · intro j u hju hj
    apply (combine s.hr hju (s.sizes.survive s.hp hju hj).2 (Nat.cast_nonneg _)
      p.prime_count hk0 hl0 (s.principal_cost hk) (s.nonprincipal_cost hju hj)).trans_eq
    have ht : uniformR C * (P:ℝ) / log P = 2 * exp (2*C) * exp 10 * X := by
      unfold uniformR X
      ring
    rw [ht, mul_pow, mul_pow, mul_pow, ← exp_natCast_mul r 10, mul_comm (r:ℝ) 10]

end BandSizes
end ShellAnalysis
