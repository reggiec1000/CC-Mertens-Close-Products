import ShellAnalysis.PaperV07

/-!
# v0.8, Remark 1(a) and Appendix B

Use the unit-coefficient formulation of Theorem 2 on the actual primes
in (R,P]. The normalization and all changes of variable below are proved.
The power 3/2 does not require the sharp coefficient of Theorem 1.
-/
noncomputable section
namespace ShellAnalysis.V08
open Real Filter MeasureTheory Set

def primesBetween (R P : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊P⌋₊).filter (fun p => p.Prime ∧ R < (p:ℝ))

def primeSum (R P : ℝ) (b : ℕ → ℂ) (t : ℝ) : ℂ :=
  ∑ p ∈ primesBetween R P, b p / (p:ℂ)^((1:ℂ)/2 + (t:ℂ)*Complex.I)

/-- The input Theorem 2, taking κ₀ = 1/10 as in §4. -/
def Theorem2 : Prop :=
  ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ᶠ T : ℝ in atTop,
    let H := log T
    let J := log H
    ∀ P R E : ℝ, ∀ b : ℕ → ℂ,
      let k := J / log P
      let r := ⌊(H+E)/log P⌋₊
      1 < P → 1/J ≤ k → k ≤ 3/5 → P^(1-4/J) ≤ R → R < P →
      0 ≤ E → E ≤ δ*k*H → (∀ p, ‖b p‖ ≤ 1) →
      (∫ t in Icc T (2*T), ‖primeSum R P b t‖^(2*r)) / T ≤
        (r.factorial:ℝ) * (C / J)^r

theorem exact_cutoff {a b z : ℝ} (ha : z ≤ a) :
    (primeCutoff a).filter (fun p : ℕ => b < log p ∧ log p ≤ z) =
      primesBetween (exp b) (exp z) := by
  ext p
  simp only [primesBetween, Finset.mem_filter, mem_primeCutoff, Finset.mem_Icc,
    Nat.le_floor_iff (exp_pos z).le]
  constructor
  · rintro ⟨⟨hp,_⟩,hl,hu⟩
    have hpos : 0 < (p:ℝ) := Nat.cast_pos.mpr hp.pos
    exact ⟨⟨hp.pos,(log_le_iff_le_exp hpos).mp hu⟩,hp,(lt_log_iff_exp_lt hpos).mp hl⟩
  · rintro ⟨⟨_,hu⟩,hp,hl⟩
    have hpos : 0 < (p:ℝ) := Nat.cast_pos.mpr hp.pos
    exact ⟨⟨hp,hu.trans (exp_le_exp.mpr ha)⟩,(lt_log_iff_exp_lt hpos).mpr hl,
      (log_le_iff_le_exp hpos).mpr hu⟩

theorem normalize {a b z B : ℝ} {β : ℕ → ℂ} (ha : z ≤ a) (hB : 0 < B)
    (hb : ∀ p ∈ primeCutoff a, b < log p → log p ≤ z → ‖β p‖ ≤ B) :
    ∃ u : ℕ → ℂ, (∀ p, ‖u p‖ ≤ 1) ∧
      ∀ t, ‖strip a b z β t‖ = B * ‖primeSum (exp b) (exp z) u t‖ := by
  let s := (primeCutoff a).filter (fun p : ℕ => b < log p ∧ log p ≤ z)
  let u : ℕ → ℂ := fun p => if p ∈ s then β p / (B:ℂ) else 0
  refine ⟨u, ?_, ?_⟩
  · intro p
    by_cases h : p ∈ s
    · obtain ⟨hp,hl,hu⟩ := Finset.mem_filter.mp h
      simp only [u, ite_eq_left h, norm_div, Complex.norm_real, Real.norm_of_nonneg hB.le]
      exact (div_le_one hB).mpr (hb p hp hl hu)
    · simp [u,h]
  · intro t
    have he : strip a b z β t = (B:ℂ) * primeSum (exp b) (exp z) u t := by
      rw [strip, primeSum, ← exact_cutoff ha, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p hp
      have hp0 := (mem_primeCutoff.mp (Finset.mem_filter.mp hp).1).1.pos
      have hn : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp0.ne'
      have hhalf : (Real.sqrt (p : ℝ) : ℂ) = (p : ℂ) ^ ((1 : ℂ)/2) := by
        rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (Nat.cast_nonneg p),
          Complex.ofReal_natCast, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
      have hM : (B:ℂ) ≠ 0 := by exact_mod_cast hB.ne'
      simp only [u, ite_eq_left (show p ∈ s from hp), ← mul_div_assoc, mul_div_cancel₀ _ hM]
      rw [scaled, hhalf, Complex.cpow_add _ _ hn, Complex.cpow_def_of_ne_zero hn (t * Complex.I),
        wave, Complex.natCast_log, neg_mul, neg_mul, mul_assoc, Complex.exp_neg,
        div_mul_eq_div_div, div_eq_mul_inv _ (Complex.exp _)]
    rw [he, norm_mul, Complex.norm_real, Real.norm_of_nonneg hB.le]

theorem Theorem2.longMoments (h : Theorem2) : V07.LongMoments := by
  obtain ⟨δ,C,hd,hC,hT⟩ := h
  refine ⟨min δ (1/2),C,by positivity,min_le_right _ _,hC,?_⟩
  filter_upwards [tendsto_exp_atTop.eventually hT, tendsto_log_atTop.eventually_gt_atTop 0,
    eventually_gt_atTop (0:ℝ)]
    with H ht hh hH
  intro a b z E B β hz ha hk hk' hw hl hE he hB hb
  obtain ⟨u,hu,heq⟩ := normalize ha hB hb
  have hu' := ht (exp z) (exp b) E u
  simp only [log_exp, one_lt_exp_iff, exp_lt_exp, ← exp_mul, exp_le_exp] at hu'
  have he' : E ≤ δ * (log H/z) * H :=
    he.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (min_le_left _ _) (by positivity)) hH.le)
  have hm := hu' hz hk hk' hw hl hE he' hu
  intro r
  simp_rw [heq, mul_pow]
  rw [integral_const_mul, mul_div_assoc]
  refine (mul_le_mul_of_nonneg_left hm (show 0 ≤ B^(2*r) by positivity)).trans_eq ?_
  change B^(2*r) * ((r.factorial:ℝ) * (C / log H)^r) = _
  rw [pow_mul, mul_left_comm, ← mul_pow]
  congr 2
  ring

/-- v0.8 Remark 1(a), with the prefactor absorbed into the exponent.
Theorem 2 and the zeta inequality are propositions, not axioms. -/
theorem mertens_order (rh : RiemannHypothesis) (h21 : ZetaMajorant) (h2 : Theorem2) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
      |mertens x| ≤ √x * exp (C * (√(log x) / (log (log x))^(3/2:ℝ))) := by
  obtain ⟨B,K,hB,hK,hm⟩ := V07.mertens_order rh h21 h2.longMoments
  refine ⟨B+1,by positivity,?_⟩
  rw [show (3/2:ℝ) = 1+1/2 by norm_num] at hm ⊢
  filter_upwards [hm, (tendsto_scale_atTop (1/2)).eventually_ge_atTop (log K)] with x hx hs
  refine hx.trans ?_
  change K * √x * exp (B * scale (1/2) x) ≤ √x * exp ((B+1)*scale (1/2) x)
  rw [mul_comm K, mul_assoc, add_mul, one_mul, exp_add, mul_comm K]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    ((Real.log_le_iff_le_exp hK).mp hs) (exp_pos _).le) (sqrt_nonneg _)

/-- The order-only consequence for the exact dyadic form in Appendix B. -/
theorem dyadic_order (rh : RiemannHypothesis) (h21 : ZetaMajorant) (h2 : Theorem2) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      V07.shellDyadic N ≤ exp (C * (√(log N) / (log (log N))^(3/2:ℝ))) := by
  rw [show (3/2:ℝ) = 1+1/2 by norm_num]
  exact V07.dyadic_order rh h21 h2.longMoments

end ShellAnalysis.V08
