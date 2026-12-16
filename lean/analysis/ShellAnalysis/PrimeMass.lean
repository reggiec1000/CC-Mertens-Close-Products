import Mathlib.NumberTheory.EulerProduct.DirichletLSeries

/-!
# An elementary-size bound on the reciprocal-prime mass

At s = 1 + 1/a, each prime up to exp a contributes at least 1/(e p)
to log ζ(s). Positivity allows all the remaining terms to be discarded.
The simple pole gives the needed estimate as a tends to infinity.
-/

noncomputable section
namespace ShellAnalysis
open Real Filter Topology
open ArithmeticFunction hiding log

def primeCutoff (a : ℝ) : Finset ℕ := (Finset.Icc 1 ⌊exp a⌋₊).filter Nat.Prime

theorem mem_primeCutoff {a : ℝ} {p : ℕ} :
    p ∈ primeCutoff a ↔ p.Prime ∧ (p : ℝ) ≤ exp a := by
  simp only [primeCutoff, Finset.mem_filter, Finset.mem_Icc,
    Nat.le_floor_iff (exp_pos a).le]
  exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.pos, h.2⟩, h.1⟩⟩

private theorem logZeta_summable {s : ℝ} (hs : 1 < s) :
    Summable (fun n : ℕ => Λ n / ((n : ℝ)^s * log n)) := by
  refine (Real.summable_nat_rpow_inv.mpr hs).of_nonneg_of_le ?_ ?_
  · intro n
    exact div_nonneg vonMangoldt_nonneg
      (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _) (Real.log_natCast_nonneg n))
  intro n
  calc
    _ ≤ log n / ((n : ℝ)^s * log n) :=
      div_le_div_of_nonneg_right vonMangoldt_le_log
        (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _) (Real.log_natCast_nonneg n))
    _ ≤ _ := by
      by_cases h : log n = 0
      · rw [h, zero_div]
        positivity
      rw [div_mul_eq_div_div_swap, div_self h, one_div]

private theorem prime_term_le {a : ℝ} (ha : 0 < a) {p : ℕ} (hp : p ∈ primeCutoff a) :
    1 / (p : ℝ) ≤ exp 1 * (Λ p / ((p : ℝ)^(1+1/a) * log p)) := by
  obtain ⟨hprime, hsize⟩ := mem_primeCutoff.mp hp
  have hp' : 1 < (p : ℝ) := Nat.one_lt_cast.mpr hprime.one_lt
  have hpos := zero_lt_one.trans hp'
  have hlog := Real.log_pos hp'
  have hpow : (p : ℝ)^(1/a) ≤ exp 1 := by
    rw [Real.rpow_def_of_pos hpos, mul_one_div, Real.exp_le_exp, div_le_iff₀ ha, one_mul]
    exact (Real.log_le_log hpos hsize).trans_eq (Real.log_exp a)
  rw [vonMangoldt_apply_prime hprime, Real.rpow_add hpos, Real.rpow_one]
  have hp₀ := Real.rpow_pos_of_pos hpos (1/a)
  field_simp
  exact hpow

private theorem prime_mass_log {a : ℝ} (ha : 0 < a) :
    (∑ p ∈ primeCutoff a, 1/(p : ℝ)) ≤ exp 1 * log (riemannZeta ((1+1/a : ℝ) : ℂ)).re := by
  have hs : 1 < 1+1/a := lt_add_of_pos_right _ (by positivity)
  rw [log_riemannZeta_eq hs]
  apply (Finset.sum_le_sum (s := primeCutoff a) (fun p h => prime_term_le ha h)).trans
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ((logZeta_summable hs).sum_le_tsum _ ?_) (exp_pos _).le
  intro n _
  exact div_nonneg vonMangoldt_nonneg
    (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _) (Real.log_natCast_nonneg n))

private theorem zeta_upper :
    ∀ᶠ a : ℝ in atTop, 0 < (riemannZeta ((1+1/a : ℝ) : ℂ)).re ∧
      (riemannZeta ((1+1/a : ℝ) : ℂ)).re ≤ 2*a := by
  have hs : Tendsto (fun a : ℝ => 1+1/a) atTop (𝓝[>] (1 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · simpa only [one_div, add_zero] using
        (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_inv_atTop_zero
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
    exact show (1:ℝ) < 1+1/a from lt_add_of_pos_right _ (by positivity)
  have hr := tendsto_sub_mul_tsum_nat_rpow.comp hs
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    hr.eventually (gt_mem_nhds (show (1 : ℝ) < 2 by norm_num)),
    hr.eventually (lt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with a ha hx hy
  let s := 1 + 1/a
  have he : riemannZeta (s : ℂ) = ((∑' n : ℕ, 1 / (n : ℝ)^s : ℝ) : ℂ) := by
    rw [zeta_eq_tsum_one_div_nat_cpow (by simp [s, ha])]
    simp only [one_div, Complex.ofReal_tsum, Complex.ofReal_inv,
      Complex.ofReal_cpow (Nat.cast_nonneg _), Complex.ofReal_natCast]
  change 0 < (riemannZeta (s : ℂ)).re ∧ (riemannZeta (s : ℂ)).re ≤ 2*a
  rw [he, Complex.ofReal_re]
  change (s - 1) * (∑' n : ℕ, 1 / (n : ℝ)^s) < 2 at hx
  change 0 < (s - 1) * (∑' n : ℕ, 1 / (n : ℝ)^s) at hy
  rw [show s-1 = 1/a by unfold s; ring, div_mul_eq_mul_div, one_mul] at hx hy
  exact ⟨by simpa using (lt_div_iff₀ ha).mp hy, ((div_lt_iff₀ ha).mp hx).le⟩

/-- Uniform over all real a ≥ 1, including the finitely bounded range. -/
theorem prime_harmonic :
    ∃ K : ℝ, 0 < K ∧ ∀ a ≥ (1 : ℝ), (∑ p ∈ primeCutoff a, 1/(p : ℝ)) ≤ K * (1+log a) := by
  obtain ⟨a₀, h⟩ := eventually_atTop.mp zeta_upper
  let K := max (exp 1) (∑ p ∈ primeCutoff a₀, 1/(p : ℝ))
  have hp : 0 < K := (exp_pos 1).trans_le (le_max_left _ _)
  refine ⟨K, hp, ?_⟩
  intro a ha
  have ha' := zero_lt_one.trans_le ha
  by_cases hlarge : a₀ ≤ a
  · have hz := h a hlarge
    refine (prime_mass_log ha').trans ?_
    have hl := Real.log_le_log hz.1 hz.2
    rw [Real.log_mul (by norm_num) ha'.ne'] at hl
    have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    exact (mul_le_mul_of_nonneg_left (show log (riemannZeta ((1+1/a : ℝ) : ℂ)).re ≤ 1+log a
      by linarith) (exp_pos _).le).trans (mul_le_mul_of_nonneg_right
        (le_max_left _ _) (by linarith [Real.log_nonneg ha]))
  have hsub : primeCutoff a ⊆ primeCutoff a₀ := by
    intro p hp'
    exact mem_primeCutoff.mpr ⟨(mem_primeCutoff.mp hp').1, (mem_primeCutoff.mp hp').2.trans
      (Real.exp_le_exp.mpr (le_of_not_ge hlarge))⟩
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
    ((le_max_right _ _).trans (le_mul_of_one_le_right hp.le (by linarith [Real.log_nonneg ha])))

end ShellAnalysis
