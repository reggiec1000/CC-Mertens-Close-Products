import ShellAnalysis.Paper2Modulus

/-!
# Paper 2, §3.2. Passing from q₀ = gq to q

Every residue class modulo q contains at most g occupied classes modulo q₀.
Cauchy–Schwarz inside each coarse class bounds the increase in the number
of ordered congruent pairs, including all diagonal pairs.
-/
noncomputable section
namespace ShellAnalysis.Paper2
open Finset

private def freq (B : Finset ℕ) (q t : ℕ) : ℝ :=
  ((B.filter fun a => a % q = t).card:ℝ)

private theorem regroup_residues (B : Finset ℕ) (q : ℕ) (w : ℕ → ℝ) :
    (∑ t ∈ B.image (· % q), freq B q t * w t) = ∑ a ∈ B, w (a % q) := by
  have hh := sum_fiberwise_eq_sum_filter' B (B.image (· % q)) (· % q) w
  rw [filter_eq_self.mpr (fun _ h => mem_image_of_mem (· % q) h)] at hh
  simpa only [freq, sum_const, nsmul_eq_mul] using hh

private theorem residue_squares (B : Finset ℕ) (q : ℕ) :
    residueCount B q = ∑ t ∈ B.image (· % q), freq B q t ^ 2 := by
  simp only [sq]
  rw [regroup_residues]
  have hid (a : ℕ) : freq B q (a % q) = ∑ b ∈ B, if b % q = a % q then (1:ℝ) else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    rfl
  simp_rw [hid]
  rw [sum_comm, ← sum_product', ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  rfl

private theorem class_size {q q₀ g : ℕ} (hq : q₀ = g*q) (hq₀ : 0 < q₀)
    (B : Finset ℕ) (t : ℕ) : ((B.image (· % q₀)).filter fun u => u % q = t).card ≤ g := by
  have hq' : 0 < q := Nat.pos_of_mul_pos_left (hq ▸ hq₀ : 0 < g*q)
  rw [← card_range g]
  apply card_le_card_of_injOn (fun u => u / q)
  · intro u hu
    obtain ⟨a,_,rfl⟩ := mem_image.mp (mem_filter.mp hu).1
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hq').mpr ((Nat.mod_lt a hq₀).trans_eq hq))
  · intro u hu v hv he
    have hmod := (mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm
    change u / q = v / q at he
    calc
      u = u % q + q * (u / q) := (Nat.mod_add_div _ _).symm
      _ = v := by rw [hmod, he, Nat.mod_add_div]

theorem residue_refinement {q q₀ g : ℕ} (hq : q₀ = g*q) (hq₀ : 0 < q₀) (B : Finset ℕ) :
    residueCount B q ≤ (g:ℝ) * residueCount B q₀ := by
  have hd : q ∣ q₀ := ⟨g, hq.trans (Nat.mul_comm _ _)⟩
  let U := B.image (· % q₀)
  let V := B.image (· % q)
  have hmap : ∀ u ∈ U, u % q ∈ V := by
    intro u hu
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
    rw [Nat.mod_mod_of_dvd _ hd]
    exact mem_image_of_mem _ ha
  have hf (t : ℕ) :
      ∑ u ∈ U.filter (fun u => u % q = t), freq B q₀ u = freq B q t := by
    have hh := regroup_residues B q₀ (fun u => if u % q = t then 1 else 0)
    simpa only [U, freq, Nat.mod_mod_of_dvd _ hd, mul_ite, mul_one, mul_zero,
      ← sum_filter, sum_const, nsmul_eq_mul] using hh
  rw [residue_squares, residue_squares,
    ← sum_fiberwise_of_maps_to (g := fun u => u % q) hmap, mul_sum]
  refine sum_le_sum fun t _ => ?_
  have hs := sum_mul_sq_le_sq_mul_sq (U.filter fun u => u % q = t)
    (fun _ => (1:ℝ)) (freq B q₀)
  simp only [one_mul, hf, one_pow, sum_const, nsmul_eq_mul, mul_one] at hs
  exact hs.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (class_size hq hq₀ B t))
    (sum_nonneg fun _ _ => sq_nonneg _))

end ShellAnalysis.Paper2
