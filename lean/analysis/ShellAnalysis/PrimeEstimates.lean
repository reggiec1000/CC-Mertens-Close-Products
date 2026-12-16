import ShellAnalysis.PrimeBounds
import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
# Prime-side inputs for the fixed-modulus bound

The analytic input is the smoothed sum estimate of Lemma 2.4 for one
weight. For positive integral cutoffs the sum can be restricted to the
primes between P/4 and 2P. The remaining prime estimates follow from
Chebyshev's bound, the Rankin product and supermultiplicativity of φ.
-/

noncomputable section
namespace ShellAnalysis
open Real Shell Shell.Examples Shell.FixedModulus ShellAnalysis.PrimeBounds
open scoped ContDiff

/-- The smoothed prime character estimate of §2.4 at integer cutoffs.
Both the weight and its bound are chosen before P and the modulus d. -/
def SmoothedCharacterEstimate : Prop :=
  ∃ (w : ℝ → ℝ) (D : ℝ), ContDiff ℝ ∞ w ∧ 1 ≤ D ∧
    (∀ x, 0 ≤ w x ∧ w x ≤ D) ∧
    (∀ x, x ∉ Set.Icc (1/4 : ℝ) 2 → w x = 0) ∧
    (∀ x ∈ Set.Icc (1/2 : ℝ) 1, 1 ≤ w x) ∧
    ∀ P : ℕ, 8 ≤ P → ∀ d : ℕ, 0 < d → ∀ χ : DirichletCharacter ℂ d, χ ≠ 1 →
      ‖∑ p ∈ smoothPrimes P, (w (p / (P : ℝ)) : ℂ) * χ (p : ZMod d)‖ ≤
        D * √P * log (2 * d) / log P

namespace PrimeBounds

variable {P ℓ : ℕ} {C D : ℝ}

private def smooth (P : ℕ) (hP : 0 < P) (w : ℝ → ℝ)
    (hw : ∀ x, 0 ≤ w x ∧ w x ≤ D)
    (hband : ∀ x ∈ Set.Icc (1/2 : ℝ) 1, 1 ≤ w x) :
    Smooth ℝ P (2*P) where
  ps := (smoothPrimes P).toList
  w p := w (p / (P : ℝ))
  nodup := Finset.nodup_toList _
  prime _ hp := natPrime_iff.mp
    (Nat.prime_of_mem_primesLE (Finset.mem_filter.mp (Finset.mem_toList.mp hp)).1)
  support _ hp := by
    obtain ⟨hu, hpr⟩ := Nat.mem_primesLE.mp (Finset.mem_filter.mp (Finset.mem_toList.mp hp)).1
    exact ⟨hpr.pos, hu⟩
  cover := fun _ hp => Finset.mem_toList.mpr (in_smoothPrimes hp)
  pos _ _ := (hw _).1
  onBand p hp := by
    obtain ⟨_, hlow, hhi⟩ := mem_primes.mp hp
    have hP' : (0 : ℝ) < P := Nat.cast_pos.mpr hP
    apply hband
    constructor
    · rw [div_le_div_iff₀ zero_lt_two hP', one_mul, mul_comm (p : ℝ)]
      exact_mod_cast hlow.le
    · exact (div_le_one hP').mpr (Nat.cast_le.mpr hhi)

private theorem sum_le (hP : 16 ≤ P) (f : ℕ → ℝ) (hf : ∀ n, f n ≤ D ^ 2)
    (hC : 12 * D ^ 2 ≤ C) :
    Shell.Finite.total (smoothPrimes P).toList f ≤ C * P / log P := by
  have hp1 : 1 < (P : ℝ) := Nat.one_lt_cast.mpr (by omega)
  calc
    _ ≤ Shell.Finite.total (smoothPrimes P).toList (fun _ => D ^ 2) :=
      Shell.Finite.mono _ (fun n _ => hf n)
    _ = ((smoothPrimes P).card : ℝ) * D ^ 2 := by
      rw [Shell.Coefficients.total_const, Finset.length_toList]
    _ ≤ (12 * P / log P) * D ^ 2 :=
      mul_le_mul_of_nonneg_right (smooth_count hP) (sq_nonneg _)
    _ = (12 * D ^ 2) * P / log P := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg _))
      (log_pos hp1).le

private theorem char_le (hP : 16 ≤ P) (hD : 1 ≤ D) (hC : D ≤ C)
    {d : ℕ} (hd : d ∈ products P ℓ) :
    D * √P * log (2 * d) / log P ≤ (C * P / log P) * ((((ℓ : ℝ) + 1) * log P) / √P) := by
  have hp : (2 : ℝ) ≤ P := by exact_mod_cast (show 2 ≤ P by omega)
  have hp0 : (0 : ℝ) < P := zero_lt_two.trans_le hp
  have hl := log_pos (one_lt_two.trans_le hp)
  obtain ⟨hd0, hdl⟩ := CloseProducts.modulus_bounds hd
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd0
  have h2d : 1 ≤ 2 * (d : ℝ) := by linarith
  have hsize : 2 * (d : ℝ) ≤ (P : ℝ)^(ℓ+1) := by
    rw [pow_succ', ← Nat.cast_pow P ℓ]
    exact mul_le_mul hp (Nat.cast_le.mpr hdl) (Nat.cast_nonneg _) hp0.le
  have hlog := log_le_log (zero_lt_one.trans_le h2d) hsize
  rw [log_pow, Nat.cast_add, Nat.cast_one] at hlog
  have hC0 : 0 ≤ C := zero_le_one.trans (hD.trans hC)
  have hr : 0 < √P := Real.sqrt_pos.mpr hp0
  calc
    _ ≤ C * √P * (((ℓ : ℝ) + 1) * log P) / log P :=
      div_le_div_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right hC hr.le)
        hlog (log_nonneg h2d) (mul_nonneg hC0 hr.le)) hl.le
    _ = _ := by
      rw [div_mul_div_comm, div_eq_div_iff hl.ne' (mul_pos hl hr).ne']
      linear_combination C * (((ℓ : ℝ) + 1) * log P) * log P * Real.sq_sqrt hp0.le

end PrimeBounds

/-- Uniform prime-side data. No counting, totient or Rankin hypotheses remain. -/
theorem prime_estimates (h : SmoothedCharacterEstimate) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (P ℓ : ℕ) (k H : ℝ), 16 ≤ P → 0 ≤ k → k ≤ 0.51 →
      (P : ℝ)^k = H → Nonempty (PrimeEstimates P ℓ k H C) := by
  obtain ⟨w, D, _, hD, hw, _, hband, hchar⟩ := h
  let C := 48 * D ^ 2
  have hD2 : D ≤ D ^ 2 := by nlinarith
  have hC48 : 48 ≤ C := by unfold C; nlinarith
  have hCD : D ≤ C := by unfold C; nlinarith
  have hC12 : 12 * D ^ 2 ≤ C := by unfold C; nlinarith
  refine ⟨C, by linarith, ?_⟩
  intro P ℓ k H hP hk hk' he
  have hP0 : 0 < P := by omega
  have hp1 : 1 < (P : ℝ) := Nat.one_lt_cast.mpr (by omega)
  have hl := log_pos hp1
  have hH : 0 ≤ H := he ▸ Real.rpow_nonneg (Nat.cast_nonneg P) k
  let S := PrimeBounds.smooth P hP0 w hw hband
  refine ⟨⟨S, ?_, ?_, ?_, ?_, ?_, fun _ hd => PrimeBounds.mass hP0 hd⟩⟩
  · exact (band_count hP).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith : 12 ≤ C) (Nat.cast_nonneg _)) hl.le)
  · exact PrimeBounds.sum_le hP S.w (fun _ => (hw _).2.trans hD2) hC12
  · exact PrimeBounds.sum_le hP (fun p => S.w p ^ 2)
      (fun _ => pow_le_pow_left₀ (hw _).1 (hw _).2 2) hC12
  · intro d hd χ hχ
    have hb := hchar P (by omega) d (CloseProducts.modulus_bounds hd).1 χ hχ
    apply le_trans _ (PrimeBounds.char_le hP hD hCD hd)
    simpa only [Characters.charSum, S, PrimeBounds.smooth, Finset.toList_toFinset] using hb
  · exact (PrimeBounds.euler hP hk hk' he).trans (Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC48 hH) hl.le))

end ShellAnalysis
