import ShellAnalysis.Expansion
import Shell.Power

/-!
# Coefficients of a power of a short prime polynomial

Regroup ordered tuples by their product. The triangle inequality on each
fibre reduces complex weights to the real coefficient bound.
-/

noncomputable section
namespace ShellAnalysis
open Shell.Coefficients Shell.Power

def shortPoly (ps : List ℕ) (c : ℕ → ℂ) (t : ℝ) : ℂ :=
  ∑ p ∈ ps.toFinset, c p * wave p t

private theorem tuple_wave (xs : List ℕ) (c : ℕ → ℂ) (t : ℝ)
    (hp : ∀ p ∈ xs, Shell.Factors.IsPrime p) :
    0 < xs.prod ∧ tupleWeight (fun p => c p * wave p t) xs =
      tupleWeight c xs * wave xs.prod t := by
  induction xs with
  | nil => simp [tupleWeight, wave]
  | cons p xs ih =>
    obtain ⟨hp', hxs⟩ := List.forall_mem_cons.mp hp
    have hpos : 0 < p := Nat.zero_lt_one.trans hp'.1
    obtain ⟨hx, hw⟩ := ih hxs
    refine ⟨Nat.mul_pos hpos hx, ?_⟩
    unfold tupleWeight at *
    simp only [List.map_cons, List.prod_cons, hw, wave_mul hpos hx]
    exact mul_mul_mul_comm _ _ _ _

theorem short_power (ps : List ℕ) (r : ℕ) (c : ℕ → ℂ) (t : ℝ)
    (hnd : ps.Nodup) (hp : ∀ p ∈ ps, Shell.Factors.IsPrime p) :
    shortPoly ps c t ^ r = ∑ n ∈ (support ps r).toFinset, coeff ps r c n * wave n t := by
  have hn := support_nodup ps r
  rw [shortPoly, List.sum_toFinset _ hnd, List.sum_toFinset _ hn]
  change Shell.Finite.total ps (fun p => c p * wave p t) ^ r =
    Shell.Finite.total (support ps r) (fun n => coeff ps r c n * wave n t)
  rw [← total_tuples, sum_coeff ps _ _ c (fun n => wave n t) hn
    (fun xs hx => support_iff.mpr ⟨xs, hx, rfl⟩)]
  apply Shell.Finite.congr
  intro xs hx
  exact (tuple_wave xs c t (fun p h => hp p ((mem_tuples.mp hx).2 p h))).2

private theorem tuple_norm (xs : List ℕ) (c : ℕ → ℂ) :
    ‖tupleWeight c xs‖ = tupleWeight (fun p => ‖c p‖) xs := by
  unfold tupleWeight
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih]

private theorem coeff_norm (ps : List ℕ) (r : ℕ) (c : ℕ → ℂ) (n : ℕ) :
    ‖coeff ps r c n‖ ≤ coeff ps r (fun p => ‖c p‖) n := by
  unfold coeff
  induction fibre ps r n with
  | nil => simp
  | cons xs rest ih =>
    rw [Shell.Finite.total_cons, Shell.Finite.total_cons]
    exact (norm_add_le _ _).trans (add_le_add (tuple_norm xs c).le ih)

private theorem short_factorial (r : ℕ) : Shell.Multiplicity.factorial r = r.factorial := by
  induction r with
  | zero => rfl
  | succ r ih => rw [Shell.Multiplicity.factorial, ih, Nat.factorial_succ]

theorem short_squares (ps : List ℕ) (r : ℕ) (c : ℕ → ℂ)
    (hnd : ps.Nodup) (hp : ∀ p ∈ ps, Shell.Factors.IsPrime p) :
    (∑ n ∈ (support ps r).toFinset, ‖coeff ps r c n‖ ^ 2) ≤
      (r.factorial : ℝ) * (∑ p ∈ ps.toFinset, ‖c p‖ ^ 2) ^ r := by
  have hn := support_nodup ps r
  have h := Shell.Coefficients.norm_le ps _ r (fun p => ‖c p‖) hnd hp hn
  rw [short_factorial] at h
  rw [List.sum_toFinset _ hn, List.sum_toFinset _ hnd]
  change Shell.Finite.total (support ps r) (fun n => ‖coeff ps r c n‖ ^ 2) ≤
    (r.factorial : ℝ) * Shell.Finite.total ps (fun p => ‖c p‖ ^ 2) ^ r
  apply le_trans _ h
  exact Shell.Finite.mono _ (fun n _ => pow_le_pow_left₀ (norm_nonneg _) (coeff_norm ps r c n) _)

end ShellAnalysis
