import ShellAnalysis.EnergyBands07

/-!
# Paper 1, §4.1. A single reduced residue class

Apply orthogonality to the actual ordered product coefficients. Taking
real parts before the triangle inequality also handles nonunit targets,
whose contribution is zero. The target t may have either sign.
-/
noncomputable section
namespace ShellAnalysis.V08
open Finset ShellAnalysis.V07

private theorem roots (n : ℕ) [NeZero n] : HasEnoughRootsOfUnity ℂ n where
  prim := ⟨_, Complex.isPrimitiveRoot_exp n (NeZero.ne n)⟩
  cyc := rootsOfUnity.isCyclic ℂ n

private theorem residue_kernel {d : ℕ} [NeZero d] (t : ℤ) (n : ℕ) :
    (∑ χ : DirichletCharacter ℂ d, star (χ (t:ZMod d)) * χ (n:ZMod d)).re =
      if (n:ZMod d) = (t:ZMod d) ∧ Nat.Coprime n d then (d.totient:ℝ) else 0 := by
  let _ : HasEnoughRootsOfUnity ℂ (Monoid.exponent (ZMod d)ˣ) := roots _
  by_cases hu : IsUnit (t:ZMod d)
  · have he (χ : DirichletCharacter ℂ d) : star (χ (t:ZMod d)) = χ (t:ZMod d)⁻¹ := by
      apply left_inv_eq_right_inv (a := χ (t:ZMod d))
      · rw [MulChar.star_apply', ← MulChar.mul_apply, inv_mul_cancel, MulChar.one_apply hu]
      · rw [← map_mul, ZMod.mul_inv_of_unit _ hu, map_one]
    simp_rw [he]
    rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu (n:ZMod d)]
    by_cases h : (n:ZMod d) = (t:ZMod d)
    · have hc := (ZMod.isUnit_iff_coprime n d).mp (h.symm ▸ hu)
      simp [h, hc]
    · simp [h, Ne.symm h]
  · have he (χ : DirichletCharacter ℂ d) : χ (t:ZMod d) = 0 := MulChar.map_nonunit χ hu
    have h : ¬ ((n:ZMod d) = (t:ZMod d) ∧ Nat.Coprime n d) := by
      rintro ⟨hne,hc⟩
      exact hu (hne ▸ (ZMod.isUnit_iff_coprime n d).mpr hc)
    simp [he,h]

/-- Exact orthogonality with the diagonal convention for d = 1. -/
theorem residue_identity (ps : Finset ℕ) (u : ℕ) {d : ℕ} [NeZero d] (t : ℤ) :
    (∑ χ : DirichletCharacter ℂ d, (star (χ (t:ZMod d)) * (bandSum ps 1 χ)^u).re) =
      (d.totient:ℝ) * ∑ n ∈ bandProducts ps u,
        if (n:ZMod d) = (t:ZMod d) ∧ Nat.Coprime n d then bandCoefficient ps 1 u n else 0 := by
  simp_rw [bandSum_pow, mul_sum, Complex.re_sum]
  rw [sum_comm]
  refine sum_congr rfl fun n _ => ?_
  have h (χ : DirichletCharacter ℂ d) (c : ℝ) :
      (star (χ (t:ZMod d)) * ((c:ℂ) * χ (n:ZMod d))).re =
        c * (star (χ (t:ZMod d)) * χ (n:ZMod d)).re := by
    rw [mul_left_comm, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  simp_rw [h, ← mul_sum, ← Complex.re_sum, residue_kernel]
  split <;> simp [mul_comm]

private theorem scaled_sum (ps : Finset ℕ) {J : ℝ} (hj : 0 < J) {d : ℕ}
    (χ : DirichletCharacter ℂ d) :
    bandSum ps 1 χ = ((1/J:ℝ):ℂ) * bandSum ps J χ := by
  unfold bandSum
  rw [mul_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [← mul_assoc, ← mul_div_assoc, ← Complex.ofReal_mul, one_div, inv_mul_cancel₀ hj.ne']

theorem residue_moment (ps : Finset ℕ) (u : ℕ) {J : ℝ} (hj : 0 < J)
    {d : ℕ} (hd : 0 < d) (t : ℤ) :
    (∑ n ∈ bandProducts ps u, if (n : ZMod d) = (t : ZMod d) ∧ Nat.Coprime n d
      then bandCoefficient ps 1 u n else 0) ≤
      (1/J)^u * ((1 / (d.totient : ℝ)) *
        ∑ χ : DirichletCharacter ℂ d, ‖bandSum ps J χ‖ ^ u) := by
  let _ : NeZero d := ⟨hd.ne'⟩
  have ht : (0 : ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr hd
  rw [mul_left_comm, one_div (d.totient:ℝ), ← div_eq_inv_mul, le_div_iff₀ ht,
    mul_comm _ (d.totient:ℝ), ← residue_identity, mul_sum]
  refine sum_le_sum fun χ _ => (Complex.re_le_norm _).trans ?_
  rw [norm_mul, norm_star, norm_pow, scaled_sum ps hj, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity : 0 ≤ 1/J), mul_pow]
  exact mul_le_of_le_one_left (by positivity) (χ.norm_le_one _)

end ShellAnalysis.V08
