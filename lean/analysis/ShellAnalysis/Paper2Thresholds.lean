import ShellAnalysis.Paper2Modular

/-!
# Paper 2, §3.3. Size and projection thresholds for expansion

The error e in the bounds from §3.2 propagates to the target size of
the expanded set. For z strictly larger than q^ε the projection bound
is strict even when e equals εl/2.
-/
noncomputable section
namespace ShellAnalysis.Paper2
open Real Finset

theorem quotient_threshold {N Q σ K e δ : ℝ} (hn : 1 < N) (hs : 0 < σ)
    (hk : 1+σ < K) (he : 0 < e) (hes : e ≤ σ) (hed : e ≤ δ)
    (hq : N^(1+σ-e) ≤ Q) :
    N ≤ Q ∧ N^(1+3*σ/4-δ) ≤ Q^(1-σ/(4*K)) := by
  have hn0 := zero_lt_one.trans hn
  have hk0 : 0 < K := by linarith only [hs,hk]
  have hp : 0 ≤ 1-σ/(4*K) := by
    apply sub_nonneg.mpr
    rw [div_le_iff₀ (by positivity : 0 < 4*K)]
    linarith only [hs,hk]
  have hcost : (1+σ-e) * (σ/(4*K)) ≤ σ/4 := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < 4*K)]
    have h := mul_le_mul_of_nonneg_right (by linarith only [hk,he] : 1+σ-e ≤ K) hs.le
    linarith only [h]
  constructor
  · refine le_trans ?_ hq
    exact (rpow_one N).symm.trans_le
      (rpow_le_rpow_of_exponent_le hn.le (by linarith only [hes]))
  · refine le_trans ?_ (rpow_le_rpow (by positivity) hq hp)
    rw [← rpow_mul hn0.le, mul_sub, mul_one]
    exact rpow_le_rpow_of_exponent_le hn.le (by linarith only [hed,hcost])

theorem strict_projections {q : ℕ} (D : Finset (ZMod q)) {N l e ε : ℝ}
    (hn : 1 < N) (hq : N ≤ (q:ℝ)) (hl : 0 < l) (hε : 0 < ε)
    (he : e ≤ ε*(l/2))
    (hp : ∀ z : ℕ, z ∣ q → (z:ℝ)^l ≤ N^e * (projection z D).card) :
    ∀ z : ℕ, z ∣ q → (q:ℝ)^ε < z → (z:ℝ)^(l/2) < (projection z D).card := by
  intro z hz hlarge
  have hn0 := zero_lt_one.trans hn
  have hsmall : N^e < (z:ℝ)^(l/2) := by
    calc
      N^e ≤ N^(ε*(l/2)) := rpow_le_rpow_of_exponent_le hn.le he
      _ = (N^ε)^(l/2) := rpow_mul hn0.le _ _
      _ < (z:ℝ)^(l/2) := rpow_lt_rpow (by positivity)
        ((rpow_le_rpow hn0.le hq hε.le).trans_lt hlarge) (half_pos hl)
  have hz0 := (rpow_pos_of_pos hn0 e).trans hsmall
  apply (mul_lt_mul_iff_right₀ (rpow_pos_of_pos hn0 e)).mp
  calc
    _ < (z:ℝ)^(l/2) * (z:ℝ)^(l/2) := mul_lt_mul_of_pos_right hsmall hz0
    _ = (z:ℝ)^l := by
      rw [← rpow_add ((rpow_pos_of_pos (hn0.trans_le hq) ε).trans hlarge), add_halves]
    _ ≤ _ := hp z hz

end ShellAnalysis.Paper2
