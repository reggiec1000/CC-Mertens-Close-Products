import ShellAnalysis.Expansion
import ShellAnalysis.Tail
import ShellAnalysis.PrimeMass

/-!
# Prime powers in the explicit-formula majorant (§§2, 4.1)

The coefficients include the attenuation n^(-α). The named input Lemma21
has two parts, the explicit-formula inequality and the coefficient bound
(2.1). The reduction below only uses these statements at the indicated
cutoffs. A single coefficient sequence is used throughout a dyadic block.
-/

noncomputable section
namespace ShellAnalysis
open Real Filter Set

def primePoly (a : ℝ) (β : ℕ → ℂ) (t : ℝ) : ℂ :=
  ∑ p ∈ primeCutoff a, scaled β p * wave p t

def higherPowers (a : ℝ) (p : ℕ) : Finset ℕ :=
  (Finset.Ico 2 (⌊a / log 2⌋₊ + 1)).filter (fun b => (b : ℝ)*log p ≤ a)

/-- At n = p^b the variable z is log n, a is log X. -/
def explicitCoeff (α a : ℝ) (p b : ℕ) : ℂ :=
  let z := (b : ℝ)*log p
  let coeff := ∑' j : ℕ, ((j:ℝ)+1) *
    (exp (-(j:ℝ)*α*a) / (z+j*a) -
      exp (2*α*z-((j:ℝ)+2)*α*a) / (((j:ℝ)+2)*a-z))
  ((-log p * exp (-α*z) * coeff : ℝ) : ℂ)

def powerTail (α a t : ℝ) : ℂ :=
  ∑ p ∈ primeCutoff a, ∑ b ∈ higherPowers a p,
    explicitCoeff α a p b / ((√(p : ℝ) : ℂ)^b) * wave (p^b) t

def explicitPrime (α a : ℝ) (p : ℕ) : ℂ := explicitCoeff α a p 1

/-- The coefficient estimate (2.1) with y = log(p^b)/log X. -/
def CoeffBound (C α a : ℝ) : Prop :=
  ∀ p ∈ primeCutoff a, ∀ b : ℕ, 1 ≤ b → (b:ℝ) * log p ≤ a →
    let y := (b:ℝ) * log p / a
    ‖explicitCoeff α a p b‖ ≤ C / b * (1 + y*(1-y)*max (log (1/(α*a))) 0)

/-- The prime-power majorant at fixed constants C and t₀. -/
def FormulaBound (C t₀ : ℝ) : Prop :=
  ∀ t α a : ℝ, t₀ ≤ t → 0 < α → α ≤ 1 →
    2*π ≤ a → a ≤ (log t)^(2/3 : ℝ) → log (1/α) ≤ 10*a →
    CoeffBound C α a ∧
    zetaLog (1/2+α) t ≤
      (primePoly a (explicitPrime α a) t + powerTail α a t).re +
      log (t/(2*π)) / a * log (1/(1-exp (-(α*a)))) + C

/-- The analytic input of Lemma 2.1, specialized to its stated domain.
Both constants are uniform in the shift, cutoff, and height. -/
def Lemma21 : Prop :=
  ∃ C t₀ : ℝ, 0 < C ∧ FormulaBound C t₀

def PrimeCoeffBound (K U a : ℝ) (β : ℕ → ℂ) : Prop :=
  ∀ p ∈ primeCutoff a,
    let y := log p / a
    ‖β p‖ ≤ K * (1 + U*y*(1-y))

/-- The terminal coverage and the one-polynomial reduction for every
nonterminal level. No tail-probability hypothesis occurs here. -/
def PrimeReduction (K τ x T : ℝ) : Prop :=
  let L := log x
  let Z := log L
  let H := log T
  let J := log H
  let m₀ := ⌈H^(1/3 : ℝ)⌉₊
  let n := ⌊2*H/J⌋₊ - m₀
  let B := levels L Z H m₀ τ
  let W := zetaLog (shift τ x)
  (∀ t ∈ Icc T (2*T), W t ≤ B n) ∧
  ∀ j < n,
    let m := (m₀ : ℝ)+j
    let a := H/m
    ∃ β : ℕ → ℂ, PrimeCoeffBound K (log m) a β ∧
      ∀ t ∈ Icc T (2*T), B j < W t → m < ‖primePoly a β t‖

private theorem prime_log_bounds {a : ℝ} {p : ℕ} (hp : p ∈ primeCutoff a) :
    0 ≤ log p ∧ log p ≤ a := by
  obtain ⟨h₁,h₂⟩ := mem_primeCutoff.mp hp
  exact ⟨Real.log_natCast_nonneg p, (Real.log_le_log (Nat.cast_pos.mpr h₁.pos) h₂).trans_eq
    (Real.log_exp a)⟩

theorem CoeffBound.prime {C α a U : ℝ} (h : CoeffBound C α a)
    (hc : 0 < C) (ha : 0 < a) (hu : max (log (1/(α*a))) 0 ≤ 6*U) :
    PrimeCoeffBound (6*C) U a (explicitPrime α a) := by
  intro p hp
  obtain ⟨h₁, h₂⟩ := prime_log_bounds hp
  have hb := h p hp 1 le_rfl (by simpa only [Nat.cast_one, one_mul] using h₂)
  simp only [Nat.cast_one, one_mul, div_one] at hb
  apply hb.trans
  have hy := div_nonneg h₁ ha.le
  have hy' := sub_nonneg.mpr ((div_le_one ha).mpr h₂)
  have := mul_le_mul_of_nonneg_left hu (mul_nonneg hc.le (mul_nonneg hy hy'))
  linarith

theorem CoeffBound.uniform {C α a J : ℝ} (h : CoeffBound C α a)
    (hc : 0 < C) (ha : 0 < a) (hj : 1 ≤ J)
    (hd : max (log (1/(α*a))) 0 ≤ 2*J)
    (p : ℕ) (hp : p ∈ primeCutoff a) (b : ℕ) (hb : 1 ≤ b)
    (hb' : (b:ℝ)*log p ≤ a) :
    ‖explicitCoeff α a p b‖ ≤ 3*C*J := by
  let y := (b:ℝ)*log p/a
  have hy : 0 ≤ y := div_nonneg
    (mul_nonneg (Nat.cast_nonneg b) (prime_log_bounds hp).1) ha.le
  have hy' : y ≤ 1 := (div_le_one ha).mpr hb'
  have hy₂ : y*(1-y) ≤ 1 := by nlinarith
  have h0 : 0 ≤ max (log (1/(α*a))) 0 := le_max_right _ _
  have h₁ := mul_le_of_le_one_left h0 hy₂
  have h₂ : C/(b:ℝ) ≤ C := div_le_self hc.le (by exact_mod_cast hb)
  calc
    _ ≤ C/(b:ℝ) * (1 + y*(1-y)*max (log (1/(α*a))) 0) := h p hp b hb hb'
    _ ≤ C*(3*J) := mul_le_mul h₂ (by linarith)
      (add_nonneg zero_le_one (mul_nonneg (mul_nonneg hy (sub_nonneg.mpr hy')) h0)) hc.le
    _ = _ := by ring

private theorem power_weight_le {p : ℕ} (hp : p.Prime) (a : ℝ) :
    (∑ b ∈ higherPowers a p, (√(p:ℝ))⁻¹ ^ b) ≤ 4 * (1/(p:ℝ)) := by
  have hp₂ : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp' : 0 < (p : ℝ) := by linarith
  have hroot : (4:ℝ)/3 ≤ √(p:ℝ) := by
    rw [Real.le_sqrt (by norm_num) hp'.le]
    linarith
  let q := (√(p:ℝ))⁻¹
  have hq : 0 ≤ q := by unfold q; positivity
  have hq' : q ≤ 3/4 := (inv_le_iff_one_le_mul₀ (Real.sqrt_pos.mpr hp')).mpr (by linarith)
  have hsq : q^2 = 1/(p:ℝ) := by unfold q; rw [inv_pow, Real.sq_sqrt hp'.le, one_div]
  let N := ⌊a / log 2⌋₊ + 2
  have hsub : higherPowers a p ⊆ Finset.Ico 2 N := by
    intro b hb
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp hb).1
    exact Finset.mem_Ico.mpr ⟨hlo, Nat.lt_succ_of_lt hhi⟩
  have hsum := geom_sum_Ico_mul_neg q (show 2 ≤ N by unfold N; omega)
  have hn : 0 ≤ ∑ b ∈ Finset.Ico 2 N, q^b := Finset.sum_nonneg fun _ _ => pow_nonneg hq _
  apply (Finset.sum_le_sum_of_subset_of_nonneg (f := fun b => q^b) hsub
    (fun _ _ _ => pow_nonneg hq _)).trans
  linarith [pow_nonneg hq N, mul_le_mul_of_nonneg_left hq' hn]

/-- Summing squares and every higher power together loses at most four
times the prime harmonic mass. -/
theorem CoeffBound.powerTail_le {C α a J : ℝ} (h : CoeffBound C α a)
    (hc : 0 < C) (ha : 0 < a) (hj : 1 ≤ J)
    (hd : max (log (1/(α*a))) 0 ≤ 2*J) (t : ℝ) :
    ‖powerTail α a t‖ ≤ 3*C*J * (4 * ∑ p ∈ primeCutoff a, 1/(p:ℝ)) := by
  unfold powerTail
  apply (norm_sum_le _ _).trans
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  apply (norm_sum_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (power_weight_le (mem_primeCutoff.mp hp).1 a)
    (by have hj₀ : 0 < J := by linarith
        positivity))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro b hb
  obtain ⟨hb₁,hb₂⟩ := Finset.mem_filter.mp hb
  have hb' := (Finset.mem_Ico.mp hb₁).1
  have hu := h.uniform hc ha hj hd p hp b (by omega) hb₂
  rw [norm_mul, norm_wave, mul_one, norm_div, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), div_eq_mul_inv, inv_pow]
  exact mul_le_mul_of_nonneg_right hu (by positivity)

/-- At the top cutoff the extra square-root factor is only H^(3/4). -/
theorem CoeffBound.primePoly_le {C α a J : ℝ} (h : CoeffBound C α a)
    (hc : 0 < C) (ha : 0 < a) (hj : 1 ≤ J)
    (hd : max (log (1/(α*a))) 0 ≤ 2*J) (t : ℝ) :
    ‖primePoly a (explicitPrime α a) t‖ ≤
      3*C*J * (√(exp a) * ∑ p ∈ primeCutoff a, 1/(p:ℝ)) := by
  have hj₀ : 0 < J := by linarith
  unfold primePoly
  apply (norm_sum_le _ _).trans
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  have hp' := (mem_primeCutoff.mp hp).1.pos
  have hp₀ : 0 < (p:ℝ) := Nat.cast_pos.mpr hp'
  have hu := h.uniform hc ha hj hd p hp 1 le_rfl
    (by simpa only [Nat.cast_one, one_mul] using (prime_log_bounds hp).2)
  rw [norm_mul, norm_wave, mul_one, scaled, norm_div, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), explicitPrime, div_eq_mul_inv]
  refine mul_le_mul hu ?_ (by positivity) (by positivity)
  have hroot := Real.sqrt_le_sqrt (mem_primeCutoff.mp hp).2
  calc
    _ = √(p:ℝ) * (1/(p:ℝ)) := by
      have hpos := Real.sqrt_pos.mpr hp₀
      field_simp
      exact (Real.sq_sqrt hp₀.le).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hroot (by positivity)

end ShellAnalysis
