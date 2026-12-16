import ShellAnalysis.Paper2LocalData
import ShellAnalysis.Paper2DivisorLimit

/-! # Paper 2, Theorem 4. Uniform losses for the local estimate

The single parameter E bounds the stopping loss, the divisor counts,
the smooth counts including cutoffs below one, and the weighted sum.
The same E works for every modulus and every required real cutoff. -/
namespace ShellAnalysis.Paper2
open Real Filter Topology V08

def LocalInputs (X P α E : ℝ) : Prop :=
  64 ≤ X ∧ 1 ≤ P ∧ 0 < α ∧ α ≤ 1 ∧ 1 ≤ E ∧ P+64 ≤ E ∧ E ≤ X ∧
  (∀ q : ℕ, 0 < q → (q:ℝ) ≤ X → (q.divisors.card:ℝ) ≤ E) ∧
  (∀ U : ℝ, 0 < U → U ≤ X^2 → (psi U P:ℝ) ≤ U^α*E) ∧
  (∑ n ∈ smoothNumbers (X^2) P, (n:ℝ)^(-α)) ≤ E

private theorem local_zero_count {U : ℝ} (hu : U < 1) (P : ℝ) : psi U P = 0 := by
  apply Finset.card_eq_zero.mpr
  refine Finset.eq_empty_iff_forall_notMem.mpr ?_
  intro n hn
  have h := mem_smoothNumbers.mp hn
  exact hu.not_ge ((Nat.one_le_cast.mpr h.1).trans h.2.1)

private theorem local_power_loss {X P δ : ℝ} (hx : 0 < X)
    (hp : P ≤ X^(δ/2)) (ht : 64 ≤ X^(δ/2)) : P+64 ≤ X^δ := by
  calc
    _ ≤ X^(δ/2)+X^(δ/2) := add_le_add hp ht
    _ ≤ X^(δ/2)*X^(δ/2) := by
      have h : 2 ≤ X^(δ/2) := by linarith only [ht]
      linarith only [mul_le_mul_of_nonneg_right h (rpow_pos_of_pos hx (δ/2)).le]
    _ = _ := by rw [← rpow_add hx,add_halves]

theorem local_inputs_limit {ι : Type} {L : Filter ι} {X P : ι → ℝ} {k : ℝ}
    (hk : 1 < k) (hx : Tendsto X L atTop) (hp : ∀ᶠ i in L, 0 < P i)
    (h : Tendsto (fun i => log (P i)/log (log (X i))) L (𝓝 k)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in L, ∃ E : ℝ, LocalInputs (X i) (P i) (1-1/k) E ∧ 1000*E^10 ≤ (X i)^ε := by
  let δ := min (ε/12) 1
  have hd : 0 < δ := by unfold δ; positivity
  have hd₁ : δ ≤ 1 := min_le_right _ _
  have hde : δ ≤ ε/12 := min_le_left _ _
  obtain ⟨l,u,hl,hlu,hR⟩ := smooth_limit_range hk hx hp h
  obtain ⟨_,_,_,hw⟩ := smooth_range_wide hl hlu
  filter_upwards [smooth_count_full hk (by norm_num : (1:ℝ) ≤ 2) hx hp h δ hd,
    hx.eventually (divisor_limit zero_lt_one hd),hR 1 zero_lt_one,
    hx.eventually (hw _ (half_pos hd)),hx.eventually_ge_atTop 64,
    ((tendsto_rpow_atTop (half_pos hd)).comp hx).eventually_ge_atTop 64,
    ((tendsto_rpow_atTop hd).comp hx).eventually_ge_atTop 1000] with i hcount hdiv hr hw' hX ht hE
  simp only [rpow_two] at hcount
  simp only [rpow_one] at hdiv
  have hX₁ : 1 ≤ X i := by linarith only [hX]
  have hX₀ := zero_lt_one.trans_le hX₁
  have hk₀ := zero_lt_one.trans hk
  have hP := (hw' (P i) (zero_lt_one.trans hr.1) hr.2.1 hr.2.2.1).2.1
  refine ⟨(X i)^δ,⟨hX,hr.1.le,sub_pos.mpr ((div_lt_one hk₀).mpr hk),
    sub_le_self _ (by positivity),one_le_rpow hX₁ hd.le,
    local_power_loss hX₀ hP ht,(rpow_le_rpow_of_exponent_le hX₁ hd₁).trans_eq (rpow_one _),
    hdiv,?_,hcount.2.2.2⟩,?_⟩
  · intro U hu hu'
    rcases lt_or_ge U 1 with hr'|hr'
    · rw [local_zero_count hr',Nat.cast_zero]
      positivity
    · exact hcount.2.2.1 U hr' hu'
  · refine (mul_le_mul_of_nonneg_right hE (by positivity : 0 ≤ ((X i)^δ)^10)).trans ?_
    change (X i)^δ*((X i)^δ)^10 ≤ _
    rw [← rpow_mul_natCast hX₀.le,← rpow_add hX₀]
    apply rpow_le_rpow_of_exponent_le hX₁
    push_cast
    linarith only [hde,hd]

end ShellAnalysis.Paper2
