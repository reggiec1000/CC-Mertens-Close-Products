import ShellAnalysis.Paper2KernelGeom
import Mathlib.NumberTheory.Harmonic.Bounds

/-! # Paper 2, Theorem 5. Summing the initial geometric sums

The j-th shell in the centered coordinate lies in the union of two
closed arcs of length 1/Q. At an endpoint or at distance zero,
overlap in this cover only enlarges the upper bound. -/
noncomputable section
namespace ShellAnalysis.Paper2
open Real
open scoped Classical

private theorem point_bin_card {Q θ H : ℝ} (hQ : 1 ≤ Q) (M : Finset ℕ)
    (harc : ∀ l : ℝ, ((M.filter (fun n : ℕ => ∃ j : ℤ, θ*(n:ℝ)-(j:ℝ) ∈
      Set.Icc l (l+1/Q))).card:ℝ) ≤ H) (m j : ℕ) :
    ((M.filter (fun n => ⌊Q*|pointDiff θ m n|⌋₊ = j)).card:ℝ) ≤ 2*H := by
  let arc (l : ℝ) := M.filter (fun n : ℕ => ∃ k : ℤ, θ*(n:ℝ)-(k:ℝ) ∈ Set.Icc l (l+1/Q))
  let a := θ*m - j/Q - 1/Q
  let b := θ*m + j/Q
  have hq := zero_lt_one.trans_le hQ
  have hsub : (M.filter (fun n => ⌊Q*|pointDiff θ m n|⌋₊ = j)) ⊆ arc a ∪ arc b := by
    intro n hn
    obtain ⟨hm,hj⟩ := Finset.mem_filter.mp hn
    have hlo := Nat.floor_le (mul_nonneg hq.le (abs_nonneg (pointDiff θ m n)))
    have hhi := Nat.lt_floor_add_one (Q*|pointDiff θ m n|)
    rw [hj,mul_comm Q,← div_le_iff₀ hq] at hlo
    rw [hj,mul_comm Q,← lt_div_iff₀ hq,add_div] at hhi
    let k := ⌊θ*m - θ*n + 1/2⌋
    have heq : θ*n - ((-k:ℤ):ℝ) = θ*m - pointDiff θ m n := by
      unfold k pointDiff
      rw [Int.cast_neg]
      ring
    rw [Finset.mem_union]
    rcases le_total 0 (pointDiff θ m n) with h|h
    · rw [abs_of_nonneg h] at hlo hhi
      refine Or.inl (Finset.mem_filter.mpr ⟨hm,-k,?_⟩)
      rw [heq]
      unfold a
      constructor <;> linarith only [hlo,hhi]
    · rw [abs_of_nonpos h] at hlo hhi
      refine Or.inr (Finset.mem_filter.mpr ⟨hm,-k,?_⟩)
      rw [heq]
      unfold b
      constructor <;> linarith only [hlo,hhi]
  have hle := (Nat.cast_le (α := ℝ)).mpr
    ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _))
  rw [Nat.cast_add] at hle
  rw [two_mul]
  exact hle.trans (add_le_add (harc a) (harc b))

private theorem point_harmonic {Q : ℝ} (hQ : 1 ≤ Q) :
    (∑ j ∈ Finset.range (⌊Q⌋₊+1), ((j:ℝ)+1)⁻¹) ≤ 2*(1+log Q) := by
  have h := harmonic_le_one_add_log (⌊Q⌋₊+1)
  simp only [harmonic,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] at h
  simp only [Nat.cast_add,Nat.cast_one] at h
  have he : log ((⌊Q⌋₊:ℝ)+1) ≤ log (2*Q) := by
    exact log_le_log (by positivity) (by linarith only [Nat.floor_le (zero_le_one.trans hQ),hQ])
  rw [log_mul (by norm_num) (zero_lt_one.trans_le hQ).ne'] at he
  linarith only [h,he,log_nonneg hQ,log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]

theorem point_kernel {Q θ H : ℝ} (hQ : 1 ≤ Q) (hH : 0 ≤ H) (M : Finset ℕ)
    (harc : ∀ l : ℝ, ((M.filter (fun n : ℕ => ∃ j : ℤ, θ*(n:ℝ)-(j:ℝ) ∈
      Set.Icc l (l+1/Q))).card:ℝ) ≤ H) (m : ℕ) (N : ℕ → ℕ) (hN : ∀ n, (N n:ℝ) ≤ Q) :
    (∑ n ∈ M, ‖∑ d ∈ Finset.Icc 1 (N n), pointWave θ d m * star (pointWave θ d n)‖) ≤
      100*Q*(1+log Q)*H := by
  let g (n : ℕ) := ⌊Q*|pointDiff θ m n|⌋₊
  let F (n : ℕ) := ‖∑ d ∈ Finset.Icc 1 (N n), pointWave θ d m * star (pointWave θ d n)‖
  have hq := zero_lt_one.trans_le hQ
  have hg (n : ℕ) (_ : n ∈ M) : g n ∈ Finset.range (⌊Q⌋₊+1) := by
    refine Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono ?_))
    exact mul_le_of_le_one_right hq.le ((pointDiff_le θ m n).trans (by norm_num))
  have hrow (j : ℕ) : (∑ n ∈ M.filter (fun n => g n = j), F n) ≤
      (4*Q*H) * ((j:ℝ)+1)⁻¹ := by
    calc
      _ ≤ ∑ _n ∈ M.filter (fun n => g n = j), 2*Q/((j:ℝ)+1) := by
        refine Finset.sum_le_sum fun n hn => ?_
        have hj := (Finset.mem_filter.mp hn).2
        refine point_kernel_term (hN n) ?_
        rw [← hj]
        exact Nat.floor_le (mul_nonneg hq.le (abs_nonneg _))
      _ ≤ (2*H)*(2*Q/((j:ℝ)+1)) := by
        rw [Finset.sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (point_bin_card hQ M harc m j) (by positivity)
      _ = _ := by ring
  change (∑ n ∈ M, F n) ≤ _
  rw [← Finset.sum_fiberwise_of_maps_to hg F]
  refine (Finset.sum_le_sum (fun j _ => hrow j)).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (point_harmonic hQ) (by positivity : 0 ≤ 4*Q*H)).trans ?_
  linarith only [mul_nonneg (mul_nonneg hq.le (add_nonneg zero_le_one (log_nonneg hQ))) hH]

end ShellAnalysis.Paper2
