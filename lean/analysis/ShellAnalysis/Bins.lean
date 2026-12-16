import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# From upper tails to the inverse first moment (§5)

Integrals are Bochner integrals over a finite measure. The strict tail
above b j pays for the half-open bin (b j, b (j+1)]. Top coverage gives
integrability as well as the integral estimate. The specialization to
zeta takes the tail inequalities as inputs.
-/

noncomputable section

open MeasureTheory Set

namespace ShellAnalysis

section FiniteMeasure

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

private def below (y : X → ℝ) (a : ℝ) : X → ℝ :=
  {x | y x ≤ a}.indicator y

omit [MeasurableSpace X] in
private theorem below_step (y : X → ℝ) {a c : ℝ} (ha : 0 ≤ a) (hac : a ≤ c) (x : X) :
    below y c x ≤ below y a x + {t | a < y t}.indicator (fun _ => c) x := by
  unfold below
  by_cases hx : y x ≤ a
  · rw [indicator_of_mem (show x ∈ {t | y t ≤ c} from hx.trans hac),
      indicator_of_mem (show x ∈ {t | y t ≤ a} from hx),
      indicator_of_notMem (show x ∉ {t | a < y t} from not_lt.mpr hx), add_zero]
  · rw [indicator_of_notMem (show x ∉ {t | y t ≤ a} from hx),
      indicator_of_mem (show x ∈ {t | a < y t} from lt_of_not_ge hx), zero_add]
    by_cases hc : y x ≤ c
    · rw [indicator_of_mem (show x ∈ {t | y t ≤ c} from hc)]
      exact hc
    · rw [indicator_of_notMem (show x ∉ {t | y t ≤ c} from hc)]
      exact ha.trans hac

private theorem below_integral_le {y : X → ℝ} (hy : Measurable y) (hi : Integrable y μ)
    (b : ℕ → ℝ) (n : ℕ) (cost : ℝ) (hbase : 0 ≤ b 0)
    (hmono : ∀ j < n, b j ≤ b (j+1))
    (htail : ∀ j < n, b (j+1) * μ.real {x | b j < y x} ≤ cost) :
    0 ≤ b n ∧ (∫ x, below y (b n) x ∂μ) ≤ b 0 * μ.real univ + n * cost := by
  have hib (a : ℝ) : Integrable (below y a) μ :=
    hi.indicator (measurableSet_le hy measurable_const)
  induction n with
  | zero =>
    refine ⟨hbase, ?_⟩
    rw [Nat.cast_zero, zero_mul, add_zero, mul_comm, ← smul_eq_mul, ← integral_const]
    apply integral_mono (hib _) (integrable_const _)
    intro x
    unfold below
    by_cases h : x ∈ {t | y t ≤ b 0}
    · rw [indicator_of_mem h]
      exact h
    · rw [indicator_of_notMem h]
      exact hbase
  | succ n ih =>
    obtain ⟨hn, hint⟩ := ih (fun j hj => hmono j (by omega)) (fun j hj => htail j (by omega))
    have hstep := hmono n (Nat.lt_succ_self n)
    have hs : MeasurableSet {x | b n < y x} := measurableSet_lt measurable_const hy
    have hind := (integrable_const (μ := μ) (b (n+1))).indicator hs
    refine ⟨hn.trans hstep, ?_⟩
    calc
      _ ≤ ∫ x, below y (b n) x +
          {t | b n < y t}.indicator (fun _ => b (n+1)) x ∂μ :=
        integral_mono (hib _) ((hib _).add hind) (below_step y hn hstep)
      _ = (∫ x, below y (b n) x ∂μ) + b (n+1) * μ.real {x | b n < y x} := by
        rw [integral_add (hib _) hind, integral_indicator_const _ hs, smul_eq_mul, mul_comm]
      _ ≤ (b 0 * μ.real univ + n * cost) + cost :=
        add_le_add hint (htail n (Nat.lt_succ_self n))
      _ = _ := by rw [Nat.cast_succ, add_mul, one_mul, add_assoc]

/-- Finite-measure first-moment bound. Only b 0 through b n occur.
The statement allows atoms at every cutoff and n = 0. -/
theorem moment_le (μ : Measure X) [IsFiniteMeasure μ] (y : X → ℝ)
    (hy : Measurable y) (hy0 : ∀ᵐ x ∂μ, 0 ≤ y x)
    (b : ℕ → ℝ) (n : ℕ) (cost : ℝ) (hbase : 0 ≤ b 0)
    (hmono : ∀ j < n, b j ≤ b (j+1)) (htop : ∀ᵐ x ∂μ, y x ≤ b n)
    (htail : ∀ j < n, b (j+1) * μ.real {x | b j < y x} ≤ cost) :
    Integrable y μ ∧ (∫ x, y x ∂μ) ≤ b 0 * μ.real univ + n * cost := by
  have hi := (integrable_const (μ := μ) (b n)).mono_nonneg hy.aestronglyMeasurable hy0 htop
  have heq : y =ᵐ[μ] below y (b n) := by
    filter_upwards [htop] with x hx
    exact (indicator_of_mem (show x ∈ {t | y t ≤ b n} from hx) y).symm
  refine ⟨hi, ?_⟩
  rw [integral_congr_ae heq]
  exact (below_integral_le hy hi b n cost hbase hmono htail).2

/-- The raw exponential probability bound for level j has rate rate j.
The log cost of each bin is at most A, so combining n+1 bins costs
exactly log (n+1) in the exponent of this upper bound. -/
theorem exp_moment_le (μ : Measure X) [IsFiniteMeasure μ] (W : X → ℝ)
    (hW : Measurable W) (B rate : ℕ → ℝ) (n : ℕ) (A : ℝ)
    (hmono : ∀ j < n, B j ≤ B (j+1)) (htop : ∀ᵐ x ∂μ, W x ≤ B n)
    (htail : ∀ j < n, μ.real {x | B j < W x} ≤ μ.real univ * Real.exp (-rate j))
    (hbase : B 0 ≤ A) (hstep : ∀ j < n, B (j+1) - rate j ≤ A) :
    Integrable (fun x => Real.exp (W x)) μ ∧
    (∫ x, Real.exp (W x) ∂μ) ≤ μ.real univ * Real.exp (A + Real.log ((n : ℝ)+1)) := by
  have hcost (j : ℕ) (hj : j < n) :
      Real.exp (B (j+1)) * μ.real {x | Real.exp (B j) < Real.exp (W x)} ≤
      μ.real univ * Real.exp A := by
    simp only [Real.exp_lt_exp]
    calc
      _ ≤ Real.exp (B (j+1)) * (μ.real univ * Real.exp (-rate j)) :=
        mul_le_mul_of_nonneg_left (htail j hj) (Real.exp_pos _).le
      _ = μ.real univ * Real.exp (B (j+1) - rate j) := by
        rw [sub_eq_add_neg, Real.exp_add, mul_left_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hstep j hj)) measureReal_nonneg
  obtain ⟨hi, hbound⟩ := moment_le μ (fun x => Real.exp (W x))
    (Real.continuous_exp.measurable.comp hW) (ae_of_all _ fun _ => (Real.exp_pos _).le)
    (fun j => Real.exp (B j)) n (μ.real univ * Real.exp A) (Real.exp_pos _).le
    (fun j hj => Real.exp_le_exp.mpr (hmono j hj))
    (htop.mono fun _ hx => Real.exp_le_exp.mpr hx) hcost
  refine ⟨hi, hbound.trans ?_⟩
  calc
    _ ≤ Real.exp A * μ.real univ + n * (μ.real univ * Real.exp A) :=
      add_le_add (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hbase) measureReal_nonneg) le_rfl
    _ = _ := by
      rw [Real.exp_add, Real.exp_log (show 0 < (n : ℝ)+1 by positivity)]
      ring

end FiniteMeasure

/-- The vertical point σ + i t used by the inverse moment and Perron integral. -/
def vertical (σ t : ℝ) : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I

@[simp] theorem vertical_re (σ t : ℝ) : (vertical σ t).re = σ := by simp [vertical]
@[simp] theorem vertical_im (σ t : ℝ) : (vertical σ t).im = t := by simp [vertical]

theorem continuous_vertical (σ : ℝ) : Continuous (vertical σ) := by
  unfold vertical
  fun_prop

theorem vertical_ne_one {σ : ℝ} (hσ : σ ≠ 1) (t : ℝ) : vertical σ t ≠ 1 := by
  intro h
  exact hσ (by simpa using congrArg Complex.re h)

theorem continuous_zeta_vertical {σ : ℝ} (hσ : σ ≠ 1) :
    Continuous (fun t => riemannZeta (vertical σ t)) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  exact (differentiableAt_riemannZeta (vertical_ne_one hσ t)).continuousAt.comp
    (continuous_vertical σ).continuousAt

/-- Under RH there is no zero on the displaced vertical line. -/
theorem zeta_vertical_ne_zero (rh : RiemannHypothesis) {σ : ℝ}
    (hσ : 1/2 < σ) (hσ' : σ ≠ 1) (t : ℝ) : riemannZeta (vertical σ t) ≠ 0 := by
  intro h
  have htriv : ¬∃ n : ℕ, vertical σ t = -2 * (n + 1) := by
    rintro ⟨n, hn⟩
    have he : σ = -2 * ((n : ℝ) + 1) := by simpa using congrArg Complex.re hn
    have : 0 ≤ (n : ℝ) := by positivity
    linarith
  have he := rh _ h htriv (vertical_ne_one hσ' t)
  rw [vertical_re] at he
  exact (ne_of_gt hσ) he

def zetaLog (σ t : ℝ) : ℝ := -Real.log ‖riemannZeta (vertical σ t)‖

def invZeta (σ t : ℝ) : ℝ := ‖riemannZeta (vertical σ t)‖⁻¹

/-- The raw tails on a dyadic block are stated for Lebesgue mass, so
the probability upper bound has been multiplied by T. -/
theorem zeta_moment_le (rh : RiemannHypothesis) {σ T : ℝ}
    (hσ : 1/2 < σ) (hσ' : σ ≠ 1) (hT : 0 < T)
    (B rate : ℕ → ℝ) (n : ℕ) (A : ℝ)
    (hmono : ∀ j < n, B j ≤ B (j+1))
    (htop : ∀ t ∈ Icc T (2*T), zetaLog σ t ≤ B n)
    (htail : ∀ j < n, (volume.restrict (Icc T (2*T))).real {t | B j < zetaLog σ t} ≤
      T * Real.exp (-rate j))
    (hbase : B 0 ≤ A) (hstep : ∀ j < n, B (j+1) - rate j ≤ A) :
    IntegrableOn (invZeta σ) (Icc T (2*T)) ∧
    (∫ t in Icc T (2*T), invZeta σ t) / T ≤ Real.exp (A + Real.log ((n : ℝ)+1)) := by
  have hne := zeta_vertical_ne_zero rh hσ hσ'
  have hW : Continuous (zetaLog σ) :=
    ((continuous_zeta_vertical hσ').norm.log (fun t => norm_ne_zero_iff.mpr (hne t))).neg
  have heq : (fun t => Real.exp (zetaLog σ t)) = invZeta σ := by
    funext t
    rw [zetaLog, Real.exp_neg, Real.exp_log (norm_pos_iff.mpr (hne t)), invZeta]
  have hmass : (volume.restrict (Icc T (2*T))).real univ = T := by
    rw [measureReal_restrict_apply_univ, Real.volume_real_Icc_of_le (by linarith)]
    ring
  have h := exp_moment_le (volume.restrict (Icc T (2*T))) (zetaLog σ) hW.measurable
    B rate n A hmono (ae_restrict_of_forall_mem measurableSet_Icc htop)
    (by rw [hmass]; exact htail) hbase hstep
  rw [heq, hmass] at h
  refine ⟨h.1, (div_le_iff₀ hT).mpr ?_⟩
  rw [mul_comm (Real.exp _) T]
  exact h.2

/-- The complex integrand of the Perron integral on the vertical line. -/
def perron (x σ t : ℝ) : ℂ :=
  (x : ℂ) ^ (vertical σ t) / (vertical σ t * riemannZeta (vertical σ t))

theorem continuous_perron (rh : RiemannHypothesis) {x σ : ℝ}
    (hx : 0 < x) (hσ : 1/2 < σ) (hσ' : σ ≠ 1) : Continuous (perron x σ) := by
  have hv := continuous_vertical σ
  have hz : ∀ t, vertical σ t ≠ 0 := by
    intro t h
    have he : σ = 0 := by simpa using congrArg Complex.re h
    linarith
  exact (hv.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne'))).div
    (hv.mul (continuous_zeta_vertical hσ'))
    (fun t => mul_ne_zero (hz t) (zeta_vertical_ne_zero rh hσ hσ' t))

/-- The factor 1/|σ+it| costs at most 1/T on this block. -/
theorem perron_pointwise {x T t : ℝ} (σ : ℝ) (hx : 0 < x) (hT : 0 < T) (ht : T ≤ t) :
    ‖perron x σ t‖ ≤ x^σ * (invZeta σ t / T) := by
  have hnorm : T ≤ ‖vertical σ t‖ := by
    have h := Complex.abs_im_le_norm (vertical σ t)
    rw [vertical_im] at h
    exact ht.trans ((le_abs_self _).trans h)
  rw [perron, norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx,
    vertical_re, div_eq_mul_inv, mul_inv_rev, invZeta, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (inv_anti₀ hT hnorm) (inv_nonneg.mpr (norm_nonneg _)))
    (Real.rpow_pos_of_pos hx σ).le

/-- Direct passage from the logarithmic upper tails to an ordinary
Lebesgue integral of the norm of the complex Perron integrand. -/
theorem perron_block_le (rh : RiemannHypothesis) {x σ T : ℝ}
    (hx : 0 < x) (hσ : 1/2 < σ) (hσ' : σ ≠ 1) (hT : 0 < T)
    (B rate : ℕ → ℝ) (n : ℕ) (A : ℝ)
    (hmono : ∀ j < n, B j ≤ B (j+1))
    (htop : ∀ t ∈ Icc T (2*T), zetaLog σ t ≤ B n)
    (htail : ∀ j < n, (volume.restrict (Icc T (2*T))).real {t | B j < zetaLog σ t} ≤
      T * Real.exp (-rate j))
    (hbase : B 0 ≤ A) (hstep : ∀ j < n, B (j+1) - rate j ≤ A) :
    IntegrableOn (perron x σ) (Icc T (2*T)) ∧
    (∫ t in Icc T (2*T), ‖perron x σ t‖) ≤ x^σ * Real.exp (A + Real.log ((n : ℝ)+1)) := by
  obtain ⟨hi, hm⟩ := zeta_moment_le rh hσ hσ' hT B rate n A hmono htop htail hbase hstep
  have hp : IntegrableOn (perron x σ) (Icc T (2*T)) :=
    (continuous_perron rh hx hσ hσ').integrableOn_Icc
  refine ⟨hp, ?_⟩
  calc
    _ ≤ ∫ t in Icc T (2*T), x^σ * (invZeta σ t / T) :=
      integral_mono_ae hp.norm ((hi.div_const T).const_mul (x^σ))
        (ae_restrict_of_forall_mem measurableSet_Icc fun _ ht => perron_pointwise σ hx hT ht.1)
    _ = x^σ * ((∫ t in Icc T (2*T), invZeta σ t) / T) := by
      rw [integral_const_mul, integral_div]
    _ ≤ _ := mul_le_mul_of_nonneg_left hm (Real.rpow_pos_of_pos hx σ).le

end ShellAnalysis
