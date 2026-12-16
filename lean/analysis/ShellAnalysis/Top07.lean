import ShellAnalysis.Budget07
import ShellAnalysis.OrdinaryTop
import ShellAnalysis.LevelBudget

/-! Theorem 2 → the top strips in §5, with a fixed subdivision so that
every nonempty piece fits the width 4/J in Theorem 2. All cutoffs are logs. -/
noncomputable section
namespace ShellAnalysis.V07
open Real Filter MeasureTheory Set Ordinary

/-- The quantitative input from Theorem 2. Write P=exp z, R=exp b and
T=exp H. The ambient prime cutoff a ≥ z is redundant in the filtered sum.
The coefficient normalization is homogeneous in B. -/
def AtHeight (δ C H : ℝ) : Prop :=
    ∀ a b z E B : ℝ, ∀ β : ℕ → ℂ,
      0 < z → z ≤ a → 1/log H ≤ log H/z → log H/z ≤ 3/5 →
      z*(1-4/log H) ≤ b → b < z → 0 ≤ E → E ≤ δ*(log H/z)*H →
      0 < B → (∀ p ∈ primeCutoff a, b < log p → log p ≤ z → ‖β p‖ ≤ B) →
      let r := order H E z
      (∫ t in Icc (exp H) (2*exp H), ‖strip a b z β t‖^(2*r)) / exp H ≤
        (r.factorial:ℝ) * (C * B^2 / log H)^r

def LongMoments : Prop :=
  ∃ δ C : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧ 0 < C ∧ ∀ᶠ H : ℝ in atTop, AtHeight δ C H

def massConst := 204 * (2 * exp 1 * log 4)

theorem mass_pos : 0 < massConst := by
  have := log_pos (show (1:ℝ) < 4 by norm_num)
  unfold massConst
  positivity

variable {H m J V a A K δ C b z : ℝ} {β : ℕ → ℂ} {i : ℕ}

theorem strip_le (q : Params H m J V a) (hk : 0 < K) (hb : PrimeCoeffBound K (log m) a β)
    (hi : i < ⌈V⌉₊) (hlo : edge a J V (i+1) ≤ b) (hhi : z ≤ edge a J V i) (t : ℝ) :
    ‖strip a b z β t‖ ≤ 101*K*exp i * (exp (z/2) * (massConst/J)) := by
  let s := (primeCutoff a).filter (fun p : ℕ => b < log (p:ℝ) ∧ log (p:ℝ) ≤ z)
  have hsum : (∑ p ∈ s, 1/(p:ℝ)) ≤ massConst/J := by
    apply q.mass hi
    intro p hp
    obtain ⟨hp', hl, hu⟩ := Finset.mem_filter.mp hp
    exact ⟨(mem_primeCutoff.mp hp').1, hlo.trans hl.le, hu.trans hhi⟩
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hsum (exp_pos _).le) (by positivity)))
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  obtain ⟨hp', hl, hu⟩ := Finset.mem_filter.mp hp
  have hp₀ : 0 < (p:ℝ) := Nat.cast_pos.mpr (mem_primeCutoff.mp hp').1.pos
  rw [norm_mul, norm_wave, mul_one, scaled, norm_div, Complex.norm_real,
    Real.norm_of_nonneg (sqrt_nonneg _), div_eq_mul_inv]
  refine mul_le_mul (q.coeff hk hb hp' (hlo.trans_lt hl)) ?_ (by positivity) (by positivity)
  have hroot : √(p:ℝ) ≤ exp (z/2) := by
    rw [← log_le_iff_le_exp (by positivity), log_sqrt hp₀.le]
    linarith
  calc
    _ = √(p:ℝ) * (1/(p:ℝ)) := by
      have hpos := sqrt_pos.mpr hp₀
      field_simp
      exact (sq_sqrt hp₀.le).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hroot (by positivity)

/-- A strip capable of reaching its threshold has k ≤ 3/5. -/
theorem reachable (q : Params H m J V a) (hk : 0 < K) (hb : PrimeCoeffBound K (log m) a β)
    (hi : i < ⌈V⌉₊) (hlo : edge a J V (i+1) ≤ b) (hhi : z ≤ edge a J V i)
    (hj : log H = J) (ha : a ≤ J^2) (hc : log (200*(101*K)*massConst) ≤ V)
    (hz : 0 < z) (t : ℝ) (ht : threshold m i/50 < ‖strip a b z β t‖) : J/z ≤ 3/5 := by
  have hp := mass_pos
  have hj' := q.posJ
  have hm := q.posm
  have hx := ht.trans_le (strip_le q hk hb hi hlo hhi t)
  have hlow : J - 2*V ≤ log m := by
    rw [← hj, ← q.length, log_mul q.posa.ne' hm.ne']
    have h := log_le_log q.posa ha
    rw [log_pow, Nat.cast_ofNat, q.logJ] at h
    linarith
  have h : m * J < (200*(101*K)*massConst) * exp ((i:ℝ)+i+z/2) := by
    rw [exp_add, exp_add]
    rw [threshold, exp_neg] at hx
    field_simp at hx
    linarith only [hx]
  have hl := log_lt_log (by positivity) h
  rw [log_mul hm.ne' hj'.ne', log_mul (by positivity) (by positivity), log_exp] at hl
  rw [div_le_iff₀ hz]
  linarith [Nat.lt_ceil.mp hi, q.thin, q.logJ]

theorem cut_props (q : Params H m J V a) (hi : i < ⌈V⌉₊) {j : ℕ} (hj : j < 50) :
    let b₀ := edge a J V (i+1)
    let z₀ := edge a J V i
    let b := cut b₀ z₀ (j+1)
    let z := cut b₀ z₀ j
    b₀ ≤ b ∧ z ≤ z₀ ∧ a/2 ≤ z ∧ z*(1-4/J) ≤ b := by
  intro b₀ z₀ b z
  have h : b₀ ≤ z₀ := q.anti (Nat.le_succ i)
  have hl : b₀ ≤ b := (cut_end b₀ z₀).symm.le.trans (cut_anti h hj)
  have hu : z ≤ z₀ := (cut_anti h (Nat.zero_le j)).trans_eq (cut_start b₀ z₀)
  have hz : a/2 ≤ z := (q.edge_lower (i+1)).trans
    (hl.trans (cut_anti h (Nat.le_succ j)))
  refine ⟨hl, hu, hz, ?_⟩
  have hw : z-b = (z₀-b₀)/50 := cut_width hj
  have hw' : z₀-b₀ ≤ 100*a/J := q.edge_width hi
  have hJ := q.posJ
  field_simp at hw' ⊢
  nlinarith only [hw', hz, congrArg (fun x : ℝ => x * J) hw]

end ShellAnalysis.V07
