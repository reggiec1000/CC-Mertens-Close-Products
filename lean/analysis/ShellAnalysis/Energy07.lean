import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# The finite energy estimate in §3 of the Mertens paper

The coefficient sequence is arbitrary and nonnegative. The set of moduli
need not be an interval. We use signed differences and count ordered pairs,
so there is no extra factor of two in the off-diagonal estimate.
-/

noncomputable section
namespace ShellAnalysis.V07
open Finset

/-- Signed difference. This orientation makes divisibility equivalent to
the congruence from the first coordinate to the second. -/
def gap (p : ℕ × ℕ) : ℤ := (p.2 : ℤ) - p.1

/-- Only differences that occur, excluding the diagonal. -/
def gaps (A : Finset ℕ) : Finset ℤ := ((A ×ˢ A).image gap).erase 0

/-- Number of ordered representations of a difference. -/
def representations (A : Finset ℕ) (t : ℤ) : ℝ :=
  ((A ×ˢ A).filter fun p => gap p = t).card

/-- Number of distinct moduli dividing the signed difference. -/
def incidence (D : Finset ℕ) (t : ℤ) : ℝ :=
  (D.filter fun d : ℕ => (d : ℤ) ∣ t).card

/-- Number of additive quadruples, with the second pair reversed. -/
def energy (A : Finset ℕ) : ℝ :=
  ∑ p ∈ A ×ˢ A, ∑ q ∈ A ×ˢ A, if p.1 + q.2 = p.2 + q.1 then (1 : ℝ) else 0

/-- Weighted congruence count, including the diagonal. -/
def collisions (A D : Finset ℕ) (c : ℕ → ℝ) : ℝ :=
  ∑ d ∈ D, ∑ p ∈ A ×ˢ A, if (d : ℤ) ∣ gap p then c p.1 * c p.2 else 0

theorem incidence_nonneg (D : Finset ℕ) (t : ℤ) : 0 ≤ incidence D t := by
  unfold incidence
  positivity

/-- Regroup a sum over pairs by its signed difference. -/
private theorem regroup (A : Finset ℕ) (S : Finset ℤ) (f : ℤ → ℝ) :
    (∑ t ∈ S, representations A t * f t) =
      ∑ p ∈ A ×ˢ A, if gap p ∈ S then f (gap p) else 0 := by
  simpa only [representations, sum_const, nsmul_eq_mul, sum_filter] using
    sum_fiberwise_eq_sum_filter' (A ×ˢ A) S gap f

theorem energy_eq_sum_sq (A : Finset ℕ) :
    energy A = ∑ t ∈ (A ×ˢ A).image gap, representations A t ^ 2 := by
  simp only [sq]
  rw [regroup]
  unfold energy
  refine sum_congr rfl fun p hp => ?_
  rw [ite_eq_left (mem_image_of_mem gap hp)]
  have eq (q : ℕ × ℕ) : p.1 + q.2 = p.2 + q.1 ↔ gap q = gap p := by
    unfold gap
    omega
  simp_rw [eq]
  rw [← sum_filter]
  simp [representations]

theorem gaps_sq_le_energy (A : Finset ℕ) :
    ∑ t ∈ gaps A, representations A t ^ 2 ≤ energy A := by
  rw [energy_eq_sum_sq]
  exact sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _ => sq_nonneg _

private theorem diagonal (A D : Finset ℕ) (c : ℕ → ℝ) (C : ℝ) :
    (∑ p ∈ A ×ˢ A, if p.1 = p.2 then (D.card : ℝ) * C * c p.1 else 0) =
      (D.card : ℝ) * C * (∑ n ∈ A, c n) := by
  rw [sum_product, mul_sum]
  exact sum_congr rfl fun n hn => by simp [hn]

private theorem collisions_eq (A D : Finset ℕ) (c : ℕ → ℝ) :
    collisions A D c = ∑ p ∈ A ×ˢ A, incidence D (gap p) * (c p.1 * c p.2) := by
  unfold collisions
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [← sum_filter]
  simp [incidence]

theorem collisions_le_sum (A D : Finset ℕ) (c : ℕ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hc : ∀ n ∈ A, 0 ≤ c n ∧ c n ≤ C) :
    collisions A D c ≤ (D.card : ℝ) * C * (∑ n ∈ A, c n) +
      C^2 * (∑ t ∈ gaps A, representations A t * incidence D t) := by
  rw [collisions_eq, ← diagonal, regroup, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨ha, hb⟩ := mem_product.mp hp
  by_cases he : p.1 = p.2
  · have hg : gap p = 0 := by simp [gap, he]
    have hz : incidence D 0 = D.card := by simp [incidence]
    rw [ite_eq_left he, hg, hz, ite_eq_right (show (0 : ℤ) ∉ gaps A by simp [gaps]),
      mul_zero, add_zero, mul_assoc, ← he]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (hc _ ha).2 (hc _ ha).1) (Nat.cast_nonneg _)
  · have hg : gap p ≠ 0 := by unfold gap; omega
    have hm : gap p ∈ gaps A := mem_erase.mpr ⟨hg, mem_image_of_mem gap hp⟩
    rw [ite_eq_right he, ite_eq_left hm, zero_add, mul_comm (C^2), sq]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (hc _ ha).2 (hc _ hb).2 (hc _ hb).1 hC) (incidence_nonneg _ _)

/-- The §3 collision bound. The two external inputs on the right are
the energy of the distinct products and the total incidence on nonzero gaps. -/
theorem collision_bound (A D : Finset ℕ) (c : ℕ → ℝ) {C M : ℝ}
    (hC : 0 ≤ C) (_hM : 0 ≤ M) (hc : ∀ n ∈ A, 0 ≤ c n ∧ c n ≤ C)
    (hN : ∀ t ∈ gaps A, incidence D t ≤ M) :
    collisions A D c ≤ (D.card : ℝ) * C * (∑ n ∈ A, c n) +
      C ^ 2 * Real.sqrt (energy A) * Real.sqrt (M * (∑ t ∈ gaps A, incidence D t)) := by
  have hsq : (∑ t ∈ gaps A, incidence D t ^ 2) ≤ M * (∑ t ∈ gaps A, incidence D t) := by
    rw [mul_sum]
    refine sum_le_sum fun t ht => ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_right (hN t ht) (incidence_nonneg D t)
  refine (collisions_le_sum A D c hC hc).trans ?_
  rw [mul_assoc (C ^ 2)]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  refine (Real.sum_mul_le_sqrt_mul_sqrt (gaps A) (representations A) (incidence D)).trans ?_
  exact mul_le_mul (Real.sqrt_le_sqrt (gaps_sq_le_energy A)) (Real.sqrt_le_sqrt hsq)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- Average of the squared norm of the coefficient polynomial over all
characters, with each modulus carrying mass one. -/
def characterMoment (A D : Finset ℕ) (c : ℕ → ℝ) : ℝ :=
  ∑ d ∈ D, (1 / (d.totient : ℝ)) *
    ∑ χ : DirichletCharacter ℂ d, ‖∑ n ∈ A, (c n : ℂ) * χ (n : ZMod d)‖ ^ 2

private theorem roots (n : ℕ) [NeZero n] : HasEnoughRootsOfUnity ℂ n where
  prim := ⟨_, Complex.isPrimitiveRoot_exp n (NeZero.ne n)⟩
  cyc := rootsOfUnity.isCyclic ℂ n

private theorem character_kernel {d : ℕ} [NeZero d] (a b : ZMod d) :
    (∑ χ : DirichletCharacter ℂ d, star (χ a) * χ b).re ≤
      if a = b then (d.totient : ℝ) else 0 := by
  let _ : HasEnoughRootsOfUnity ℂ (Monoid.exponent (ZMod d)ˣ) := roots _
  by_cases hu : IsUnit a
  · have he (χ : DirichletCharacter ℂ d) : star (χ a) = χ a⁻¹ := by
      apply left_inv_eq_right_inv (a := χ a)
      · rw [MulChar.star_apply', ← MulChar.mul_apply, inv_mul_cancel, MulChar.one_apply hu]
      · rw [← map_mul, ZMod.mul_inv_of_unit a hu, map_one]
    simp_rw [he]
    rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu b]
    split <;> simp
  · have he (χ : DirichletCharacter ℂ d) : χ a = 0 := MulChar.map_nonunit χ hu
    simp_rw [he]
    split <;> simp

private theorem expand_square (A : Finset ℕ) (z : ℕ → ℂ) :
    ‖∑ n ∈ A, z n‖ ^ 2 = ∑ p ∈ A ×ˢ A, (star (z p.1) * z p.2).re := by
  rw [← Complex.re_sum, sum_product, ← sum_mul_sum A A (fun x => star (z x)) z, ← star_sum, mul_comm,
    Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private theorem factor_kernel {d : ℕ} (a b : ZMod d) (u v : ℝ) :
    (∑ χ : DirichletCharacter ℂ d, (star ((u : ℂ) * χ a) * ((v : ℂ) * χ b)).re) =
      (u * v) * (∑ χ : DirichletCharacter ℂ d, star (χ a) * χ b).re := by
  rw [Complex.re_sum, mul_sum]
  refine sum_congr rfl fun χ _ => ?_
  have h : star ((u : ℂ) * χ a) * ((v : ℂ) * χ b) =
      ((u * v : ℝ) : ℂ) * (star (χ a) * χ b) := by
    rw [star_mul, Complex.ofReal_mul]
    have h' : star (u : ℂ) = (u : ℂ) := by simp
    rw [h']
    ring
  rw [h, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- Orthogonality with the coprimality restriction dropped using nonnegative weights. -/
theorem characterMoment_le_collisions (A D : Finset ℕ) (c : ℕ → ℝ)
    (hd : ∀ d ∈ D, 0 < d) (hc : ∀ n ∈ A, 0 ≤ c n) :
    characterMoment A D c ≤ collisions A D c := by
  unfold characterMoment collisions
  refine sum_le_sum fun d h => ?_
  let _ : NeZero d := ⟨(hd d h).ne'⟩
  have ht : (0 : ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr (hd d h)
  simp_rw [expand_square]
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨ha, hb⟩ := mem_product.mp hp
  rw [factor_kernel]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (character_kernel (p.1 : ZMod d) (p.2 : ZMod d))
       (mul_nonneg (hc _ ha) (hc _ hb))) (by positivity : (0 : ℝ) ≤ 1 / d.totient)).trans ?_
  simp only [ZMod.natCast_eq_natCast_iff, Nat.modEq_iff_dvd]
  unfold gap
  split
  · rw [← mul_assoc, mul_comm (1 / _ : ℝ), mul_assoc, one_div, inv_mul_cancel₀ ht.ne', mul_one]
  · simp

theorem characterMoment_bound (A D : Finset ℕ) (c : ℕ → ℝ) {C M : ℝ}
    (hd : ∀ d ∈ D, 0 < d) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hc : ∀ n ∈ A, 0 ≤ c n ∧ c n ≤ C) (hN : ∀ t ∈ gaps A, incidence D t ≤ M) :
    characterMoment A D c ≤ (D.card : ℝ) * C * (∑ n ∈ A, c n) +
      C ^ 2 * Real.sqrt (energy A) * Real.sqrt (M * (∑ t ∈ gaps A, incidence D t)) :=
  (characterMoment_le_collisions A D c hd fun n hn => (hc n hn).1).trans
    (collision_bound A D c hC hM hc hN)

private theorem multiples_card (A : Finset ℕ) {X d : ℕ} (ha : ∀ n ∈ A, n ≤ X)
    (hd : 0 < d) :
    #((gaps A).filter (fun t => (d : ℤ) ∣ t)) ≤ 2 * (X/d) := by
  let S := Ioc 0 (X/d)
  let f (m : ℕ) : ℤ := ((d*m : ℕ) : ℤ)
  have hsub : (gaps A).filter (fun t => (d : ℤ) ∣ t) ⊆
      S.image f ∪ S.image (fun m => -f m) := by
    intro t ht
    obtain ⟨hg, ht'⟩ := mem_filter.mp ht
    obtain ⟨hne, hm⟩ := mem_erase.mp hg
    have hsize : t.natAbs ≤ X := by
      obtain ⟨p,hp,hpt⟩ := mem_image.mp hm
      obtain ⟨ha₁,ha₂⟩ := mem_product.mp hp
      have h₁ := ha _ ha₁
      have h₂ := ha _ ha₂
      unfold gap at hpt
      omega
    obtain ⟨m, he⟩ := Int.natCast_dvd.mp ht'
    have hm : m ∈ S := by
      apply mem_Ioc.mpr
      constructor
      · by_contra! hm
        have hm' : m = 0 := by omega
        rw [hm', mul_zero] at he
        omega
      · rw [Nat.le_div_iff_mul_le hd, mul_comm, ← he]
        exact hsize
    have hf : f m = (t.natAbs : ℤ) := by unfold f; rw [he]
    apply mem_union.mpr
    by_cases ht0 : 0 ≤ t
    · exact Or.inl (mem_image.mpr ⟨m, hm, by omega⟩)
    · exact Or.inr (mem_image.mpr ⟨m, hm, by omega⟩)
  refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
  refine (Nat.add_le_add card_image_le card_image_le).trans ?_
  simp [S, two_mul]

/-- Count multiples for both signs, then sum over the moduli. -/
theorem incidence_sum_le (A D : Finset ℕ) {X : ℕ}
    (ha : ∀ n ∈ A, n ≤ X) (hd : ∀ d ∈ D, 0 < d) :
    ∑ t ∈ gaps A, incidence D t ≤ ∑ d ∈ D, 2 * (X : ℝ) / d := by
  have he (t : ℤ) : incidence D t = ∑ d ∈ D, if (d : ℤ) ∣ t then (1 : ℝ) else 0 := by
    rw [← sum_filter]
    simp [incidence]
  simp_rw [he]
  rw [sum_comm]
  refine sum_le_sum fun d h => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, mul_div_assoc]
  have hcard := Nat.cast_le (α := ℝ) |>.mpr (multiples_card A ha (hd d h))
  rw [Nat.cast_mul, Nat.cast_ofNat] at hcard
  exact hcard.trans (mul_le_mul_of_nonneg_left Nat.cast_div_le (by norm_num))

/-- The corrected §3 saving. This uses separate quantitative hypotheses
for the energy, the moduli, the coefficients and the incidences. The
powers of k cancel in the off-diagonal. The only bound on k needed in
this finite deduction is its upper bound. -/
theorem characterMoment_spare (A D : Finset ℕ) (c : ℕ → ℝ) {X k θ ρ ε : ℝ}
    (hX : 1 ≤ X) (hlarge : 2 ≤ X ^ (θ/20))
    (hk : k ≤ 3/5) (ht : 0 < θ) (hr : 2*θ ≤ ρ) (he : ε ≤ θ/50)
    (hd : ∀ d ∈ D, 0 < d)
    (hsize : (D.card : ℝ) ≤ X ^ ((1-θ)*(1-k)+ε))
    (hc : ∀ n ∈ A, 0 ≤ c n ∧ c n ≤ X ^ (k-1+ε))
    (hmass : (∑ n ∈ A, c n) ≤ X ^ ε)
    (henergy : energy A ≤ X ^ (3*(1-k)-ρ+ε))
    (hN : ∀ t ∈ gaps A, incidence D t ≤ X ^ ε)
    (hinc : (∑ t ∈ gaps A, incidence D t) ≤ X ^ (1-k*(1-θ)+ε)) :
    characterMoment A D c ≤ X ^ (-θ/4) := by
  have hx : 0 < X := lt_of_lt_of_le zero_lt_one hX
  have htk := mul_le_mul_of_nonneg_left hk ht.le
  have hcn : 0 ≤ X ^ (k-1+ε) := Real.rpow_nonneg hx.le _
  have hmn : 0 ≤ X ^ ε := Real.rpow_nonneg hx.le _
  have diag : (D.card : ℝ) * X ^ (k-1+ε) * (∑ n ∈ A, c n) ≤ X ^ (-3*θ/10) := by
    have m0 := sum_nonneg (s := A) (f := c) fun n hn => (hc n hn).1
    refine (mul_le_mul (mul_le_mul_of_nonneg_right hsize hcn) hmass m0
      (mul_nonneg (Real.rpow_nonneg hx.le _) hcn)).trans ?_
    rw [← Real.rpow_add hx, ← Real.rpow_add hx]
    exact Real.rpow_le_rpow_of_exponent_le hX (by linarith)
  have off : (X ^ (k-1+ε)) ^ 2 * Real.sqrt (energy A) *
      Real.sqrt (X ^ ε * (∑ t ∈ gaps A, incidence D t)) ≤ X ^ (-3*θ/10) := by
    have h₁ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt henergy)
      (sq_nonneg (X ^ (k-1+ε)))
    have h₂ := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hinc hmn)
    refine (mul_le_mul h₁ h₂ (Real.sqrt_nonneg _)
      (mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _))).trans ?_
    rw [← Real.rpow_mul_natCast hx.le, ← Real.rpow_add hx, Real.sqrt_eq_rpow,
      Real.sqrt_eq_rpow, ← Real.rpow_mul hx.le, ← Real.rpow_mul hx.le,
      ← Real.rpow_add hx, ← Real.rpow_add hx]
    apply Real.rpow_le_rpow_of_exponent_le hX
    norm_num
    linarith
  refine (characterMoment_bound A D c hd hcn hmn hc hN).trans ((add_le_add diag off).trans ?_)
  rw [← two_mul]
  refine (mul_le_mul_of_nonneg_right hlarge (Real.rpow_nonneg hx.le _)).trans_eq ?_
  rw [← Real.rpow_add hx, show θ/20 + -3*θ/10 = -θ/4 by ring]

/-- Rounded form of the §3 bound. -/
theorem characterMoment_saving (A D : Finset ℕ) (c : ℕ → ℝ) {X k θ ρ ε : ℝ}
    (hX : 1 ≤ X) (hlarge : 2 ≤ X ^ (θ/20))
    (hk : k ≤ 3/5) (ht : 0 < θ) (hr : 2*θ ≤ ρ) (he : ε ≤ θ/50)
    (hd : ∀ d ∈ D, 0 < d)
    (hsize : (D.card : ℝ) ≤ X ^ ((1-θ)*(1-k)+ε))
    (hc : ∀ n ∈ A, 0 ≤ c n ∧ c n ≤ X ^ (k-1+ε))
    (hmass : (∑ n ∈ A, c n) ≤ X ^ ε)
    (henergy : energy A ≤ X ^ (3*(1-k)-ρ+ε))
    (hN : ∀ t ∈ gaps A, incidence D t ≤ X ^ ε)
    (hinc : (∑ t ∈ gaps A, incidence D t) ≤ X ^ (1-k*(1-θ)+ε)) :
    characterMoment A D c ≤ X ^ (-θ/5) := by
  exact (characterMoment_spare A D c hX hlarge hk ht hr he hd hsize hc hmass henergy hN hinc).trans
    (Real.rpow_le_rpow_of_exponent_le hX (by linarith))

end ShellAnalysis.V07
