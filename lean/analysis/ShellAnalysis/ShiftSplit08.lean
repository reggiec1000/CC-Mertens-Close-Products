import ShellAnalysis.JointResidues08

/-! # Paper 1, §6.1. Splitting at the conductor cutoff

Keep the complex discrepancy inside the sum over products. Taking
absolute values only after that sum is essential for the large conductors.
The small part retains the principal character when the cutoff is at
least one. -/
noncomputable section
namespace ShellAnalysis.V08
open Finset Real V07

def smallChars (d : ℕ) (L : ℝ) : Finset (DirichletCharacter ℂ d) :=
  univ.filter fun χ => (χ.conductor:ℝ) ≤ exp L

def smallMoment (ps D : Finset ℕ) (J : ℝ) (k : ℕ) (L : ℝ) : ℝ :=
  ∑ d ∈ D, (1/(d.totient:ℝ)) * ∑ χ ∈ smallChars d L, ‖bandSum ps J χ‖ ^ k

def smallKernel (d : ℕ) (L : ℝ) (t : ℤ) (n : ℕ) : ℂ :=
  ((1/(d.totient:ℝ):ℝ):ℂ) *
    ∑ χ ∈ smallChars d L, star (χ (t:ZMod d)) * χ (n:ZMod d)

/-- The signed residue discrepancy, extended by zero on nonunit shifts. -/
def shiftKernel (d : ℕ) (L : ℝ) (t : ℤ) (n : ℕ) : ℂ :=
  (if (n:ZMod d) = (t:ZMod d) ∧ Nat.Coprime n d then 1 else 0) - smallKernel d L t n

def shiftError (ps D : Finset ℕ) (k : ℕ) (L : ℝ) (t : ℤ) : ℝ :=
  ∑ d ∈ D, ‖∑ n ∈ bandProducts ps k, (bandCoefficient ps 1 k n:ℂ) * shiftKernel d L t n‖

theorem shiftKernel_nonunit {d : ℕ} {t : ℤ} (ht : ¬ IsUnit (t:ZMod d)) (L : ℝ) (n : ℕ) :
    shiftKernel d L t n = 0 := by
  have hne : ¬ ((n:ZMod d) = (t:ZMod d) ∧ Nat.Coprime n d) := by
    rintro ⟨he,hc⟩
    exact ht (he ▸ (ZMod.isUnit_iff_coprime n d).mpr hc)
  have hz (χ : DirichletCharacter ℂ d) : χ (t:ZMod d) = 0 := MulChar.map_nonunit χ ht
  simp [shiftKernel,smallKernel,hne,hz]

/-- On unit shifts the error is evaluated at the single residue n/t. -/
theorem shiftKernel_unit {d : ℕ} {t : ℤ} (ht : IsUnit (t:ZMod d)) (L : ℝ) (n : ℕ) :
    shiftKernel d L t n =
      (if (n:ZMod d) * (t:ZMod d)⁻¹ = 1 then 1 else 0) -
      ((1/(d.totient:ℝ):ℝ):ℂ) *
        ∑ χ ∈ smallChars d L, χ ((n:ZMod d) * (t:ZMod d)⁻¹) := by
  have he : ((n:ZMod d) = (t:ZMod d) ∧ Nat.Coprime n d) ↔
      (n:ZMod d) * (t:ZMod d)⁻¹ = 1 := by
    constructor
    · exact fun h => h.1.symm ▸ ZMod.mul_inv_of_unit _ ht
    · intro h
      have hn : (n:ZMod d) = (t:ZMod d) := by
        calc
          _ = (n:ZMod d) * ((t:ZMod d)⁻¹ * (t:ZMod d)) := by
            rw [mul_comm (t:ZMod d)⁻¹, ZMod.mul_inv_of_unit _ ht, mul_one]
          _ = _ := by rw [← mul_assoc,h,one_mul]
      exact ⟨hn,(ZMod.isUnit_iff_coprime n d).mp (hn.symm ▸ ht)⟩
  unfold shiftKernel smallKernel
  rw [if_congr he rfl rfl]
  congr 2
  refine sum_congr rfl fun χ _ => ?_
  have he' : star (χ (t:ZMod d)) = χ (t:ZMod d)⁻¹ := by
    apply left_inv_eq_right_inv (a := χ (t:ZMod d))
    · rw [MulChar.star_apply', ← MulChar.mul_apply, inv_mul_cancel, MulChar.one_apply ht]
    · rw [← map_mul, ZMod.mul_inv_of_unit _ ht, map_one]
  rw [he',map_mul,mul_comm]

private theorem shift_scaled (ps : Finset ℕ) {J : ℝ} (hj : 0 < J) {d : ℕ}
    (χ : DirichletCharacter ℂ d) :
    bandSum ps 1 χ = ((1/J:ℝ):ℂ) * bandSum ps J χ := by
  unfold bandSum
  rw [mul_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [← mul_assoc, ← mul_div_assoc, ← Complex.ofReal_mul, one_div, inv_mul_cancel₀ hj.ne']

private theorem small_sum (ps : Finset ℕ) (k : ℕ) (d : ℕ) (L : ℝ) (t : ℤ) :
    (∑ n ∈ bandProducts ps k, (bandCoefficient ps 1 k n:ℂ) * smallKernel d L t n) =
      ((1/(d.totient:ℝ):ℝ):ℂ) *
        ∑ χ ∈ smallChars d L, star (χ (t:ZMod d)) * (bandSum ps 1 χ)^k := by
  simp_rw [smallKernel,bandSum_pow,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun χ _ => sum_congr rfl fun n _ => ?_
  ring

private theorem shift_row (ps : Finset ℕ) (k : ℕ) {J : ℝ} (hj : 0 < J)
    {d : ℕ} (hd : 0 < d) (L : ℝ) (t : ℤ) :
    (∑ n ∈ bandProducts ps k, if (n:ZMod d) = (t:ZMod d) ∧ Nat.Coprime n d then
      bandCoefficient ps 1 k n else 0) ≤
      (1/J)^k * ((1/(d.totient:ℝ)) * ∑ χ ∈ smallChars d L, ‖bandSum ps J χ‖ ^ k) +
      ‖∑ n ∈ bandProducts ps k, (bandCoefficient ps 1 k n:ℂ) * shiftKernel d L t n‖ := by
  let _ : NeZero d := ⟨hd.ne'⟩
  have h (n : ℕ) :
      (if (n:ZMod d) = (t:ZMod d) ∧ Nat.Coprime n d then bandCoefficient ps 1 k n else 0) =
        ((bandCoefficient ps 1 k n:ℂ) * smallKernel d L t n).re +
        ((bandCoefficient ps 1 k n:ℂ) * shiftKernel d L t n).re := by
    rw [← Complex.add_re, ← mul_add, shiftKernel, add_sub_cancel]
    split <;> simp
  simp_rw [h]
  rw [sum_add_distrib, ← Complex.re_sum, ← Complex.re_sum, small_sum]
  refine add_le_add ?_ (Complex.re_le_norm _)
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.re_sum, mul_left_comm ((1/J)^k)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [mul_sum]
  refine sum_le_sum fun χ _ => ?_
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_mul, norm_star, norm_pow, shift_scaled ps hj, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity : 0 ≤ 1/J), mul_pow]
  exact mul_le_of_le_one_left (by positivity) (χ.norm_le_one _)

theorem shift_split (ps D : Finset ℕ) (k : ℕ) {J : ℝ} (hj : 0 < J)
    (hd : ∀ d ∈ D, 0 < d) (L : ℝ) (t : ℤ) :
    jointResidue ps D k t ≤ (1/J)^k * smallMoment ps D J k L + shiftError ps D k L t := by
  unfold jointResidue smallMoment shiftError
  rw [mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun d h => shift_row ps k hj (hd d h) L t

end ShellAnalysis.V08
