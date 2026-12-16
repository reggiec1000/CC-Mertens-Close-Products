import ShellAnalysis.CoverData

/-! Turning a logarithmic strip into an ordinary short polynomial moment. -/

noncomputable section
namespace ShellAnalysis
open Real

theorem scaled_square (β : ℕ → ℂ) (p : ℕ) : ‖scaled β p‖^2 = ‖β p‖^2 / (p:ℝ) := by
  rw [scaled, norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    div_pow, Real.sq_sqrt (Nat.cast_nonneg p)]

private theorem prod_exp_le (xs : List ℕ) (c : ℝ)
    (hx : ∀ p ∈ xs, (p:ℝ) ≤ exp c) :
    (xs.prod : ℝ) ≤ exp ((xs.length:ℝ) * c) := by
  induction xs with
  | nil => simp
  | cons p xs ih =>
    obtain ⟨hp, ht⟩ := List.forall_mem_cons.mp hx
    rw [List.prod_cons, Nat.cast_mul, List.length_cons, Nat.cast_succ, add_mul,
      one_mul, exp_add, mul_comm (exp _)]
    exact mul_le_mul hp (ih ht) (Nat.cast_nonneg _) (exp_pos _).le

theorem short_strip {A H a b c : ℝ} {r : ℕ} (β : ℕ → ℂ) (len : (r:ℝ) * c ≤ H) :
    Piece A (exp H) (strip a b c β) r
      (A * (r.factorial:ℝ) * (∑ p ∈ (primeCutoff a).filter
        (fun p : ℕ => b < log (p:ℝ) ∧ log (p:ℝ) ≤ c), ‖scaled β p‖^2)^r) := by
  let s := (primeCutoff a).filter (fun p : ℕ => b < log (p:ℝ) ∧ log (p:ℝ) ≤ c)
  have hps : ∀ p ∈ s.toList, p.Prime ∧ log (p:ℝ) ≤ c := by
    intro p hp
    obtain ⟨hp', _, hu⟩ := Finset.mem_filter.mp (Finset.mem_toList.mp hp)
    exact ⟨(mem_primeCutoff.mp hp').1, hu⟩
  have hlen : ∀ xs ∈ Shell.Coefficients.tuples s.toList r, (xs.prod : ℝ) ≤ exp H := by
    intro xs hx
    obtain ⟨hl, hs⟩ := Shell.Coefficients.mem_tuples.mp hx
    refine (prod_exp_le xs c ?_).trans (exp_le_exp.mpr (by rw [hl]; exact len))
    intro p hp
    obtain ⟨hp', hu⟩ := hps p (hs p hp)
    exact (log_le_iff_le_exp (Nat.cast_pos.mpr hp'.pos)).mp hu
  have h := Piece.short (A := A) s.toList r (scaled β) s.nodup_toList
    (fun p hp => PrimeBounds.natPrime_iff.mp (hps p hp).1) hlen
  have he : shortPoly s.toList (scaled β) = strip a b c β := by
    funext t
    rw [shortPoly, Finset.toList_toFinset]
    rfl
  rw [he, Finset.toList_toFinset] at h
  exact h

end ShellAnalysis
