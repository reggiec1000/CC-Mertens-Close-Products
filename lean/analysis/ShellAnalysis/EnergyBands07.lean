import ShellAnalysis.Energy07
import ShellAnalysis.Conductors07

/-! # Character moments of the original prime sum

Expand an ordered power, group the coefficients at the distinct integer
products, then use the finite energy inequality and extract the remaining
powers by the trivial character bound. The argument accepts arbitrary
finite prime lists represented as sets. Primality is needed only for the
separate size and multiplicity estimates supplied to the last theorem.
-/

noncomputable section
namespace ShellAnalysis.V07
open Finset

def bandTuples (ps : Finset ℕ) (v : ℕ) : Finset (Fin v → ℕ) :=
  Fintype.piFinset fun _ => ps

def bandProducts (ps : Finset ℕ) (v : ℕ) : Finset ℕ :=
  (bandTuples ps v).image fun p => ∏ i, p i

/-- The ordered multiplicity is retained in the coefficient, not the support. -/
def bandCoefficient (ps : Finset ℕ) (J : ℝ) (v n : ℕ) : ℝ :=
  ∑ p ∈ bandTuples ps v with (∏ i, p i) = n, ∏ i, J / (p i : ℝ)

def bandMoment (ps D : Finset ℕ) (J : ℝ) (u : ℕ) : ℝ :=
  ∑ d ∈ D, (1 / (d.totient : ℝ)) *
    ∑ χ : DirichletCharacter ℂ d, ‖bandSum ps J χ‖ ^ u

theorem bandCoefficient_nonneg (ps : Finset ℕ) {J : ℝ} (hJ : 0 ≤ J) (v n : ℕ) :
    0 ≤ bandCoefficient ps J v n := by
  unfold bandCoefficient
  exact sum_nonneg fun _ _ => prod_nonneg fun _ _ => div_nonneg hJ (Nat.cast_nonneg _)

theorem bandCoefficient_mass (ps : Finset ℕ) (J : ℝ) (v : ℕ) :
    (∑ n ∈ bandProducts ps v, bandCoefficient ps J v n) =
      (∑ p ∈ ps, J / (p : ℝ)) ^ v := by
  unfold bandCoefficient bandProducts
  rw [sum_fiberwise_of_maps_to (fun _ => mem_image_of_mem _), sum_pow']
  rfl

theorem bandSum_pow (ps : Finset ℕ) (J : ℝ) (v : ℕ) {d : ℕ} (χ : DirichletCharacter ℂ d) :
    (bandSum ps J χ) ^ v =
      ∑ n ∈ bandProducts ps v, (bandCoefficient ps J v n : ℂ) * χ (n : ZMod d) := by
  unfold bandSum
  rw [sum_pow']
  change (∑ p ∈ bandTuples ps v, ∏ i, (J : ℂ) / p i * χ (p i : ZMod d)) = _
  let f (p : Fin v → ℕ) := ∏ i, p i
  have hmem : ∀ p ∈ bandTuples ps v, f p ∈ bandProducts ps v :=
    fun _ hp => mem_image_of_mem f hp
  rw [← sum_fiberwise_of_maps_to hmem]
  refine sum_congr rfl fun n _ => ?_
  unfold bandCoefficient
  rw [Complex.ofReal_sum, sum_mul]
  refine sum_congr rfl fun p hp => ?_
  have he : (∏ i, p i) = n := (mem_filter.mp hp).2
  rw [← he, Nat.cast_prod, map_prod, prod_mul_distrib, Complex.ofReal_prod]
  simp only [Complex.ofReal_div, Complex.ofReal_natCast]

/-- At $u=2v$ this is the grouped second moment exactly. For larger $u$
the factor in front is the cost of all excess powers. -/
theorem bandMoment_reduction (ps D : Finset ℕ) {J : ℝ} {u v : ℕ}
    (hJ : 0 ≤ J) (hu : 2*v ≤ u) :
    bandMoment ps D J u ≤ (∑ p ∈ ps, J / (p : ℝ)) ^ (u-2*v) *
      characterMoment (bandProducts ps v) D (bandCoefficient ps J v) := by
  unfold bandMoment characterMoment
  rw [mul_sum]
  refine sum_le_sum fun d _ => ?_
  conv_rhs =>
    rw [mul_left_comm]
    arg 2
    rw [mul_sum]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun χ _ => ?_)
    (by positivity : (0 : ℝ) ≤ 1 / d.totient)
  rw [← bandSum_pow, norm_pow, ← pow_mul, mul_comm v 2]
  conv_lhs => rw [← Nat.sub_add_cancel hu, pow_add]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (bandSum_norm_le χ ps hJ) _) (by positivity)

/-- Proposition 3.1, with the growth and energy estimates separated as
explicit finite inequalities. No estimate of a character sum is an input. -/
theorem bandMoment_saving (ps D : Finset ℕ) {J X k θ ρ ε : ℝ} {u v : ℕ}
    (hJ : 0 ≤ J) (hu : 2*v ≤ u)
    (hX : 1 ≤ X) (hlarge : 2 ≤ X ^ (θ/20))
    (hk : k ≤ 3/5) (ht : 0 < θ) (hr : 2*θ ≤ ρ) (he : ε ≤ θ/50)
    (hd : ∀ d ∈ D, 0 < d) (hsize : (D.card : ℝ) ≤ X ^ ((1-θ)*(1-k)+ε))
    (hc : ∀ n ∈ bandProducts ps v, bandCoefficient ps J v n ≤ X ^ (k-1+ε))
    (hmass : (∑ p ∈ ps, J / (p : ℝ)) ^ v ≤ X ^ ε)
    (hexcess : (∑ p ∈ ps, J / (p : ℝ)) ^ (u-2*v) ≤ X ^ ε)
    (henergy : energy (bandProducts ps v) ≤ X ^ (3*(1-k)-ρ+ε))
    (hN : ∀ t ∈ gaps (bandProducts ps v), incidence D t ≤ X ^ ε)
    (hinc : (∑ t ∈ gaps (bandProducts ps v), incidence D t) ≤ X ^ (1-k*(1-θ)+ε)) :
    bandMoment ps D J u ≤ X ^ (-θ/5) := by
  have hbound := characterMoment_spare (bandProducts ps v) D (bandCoefficient ps J v)
    hX hlarge hk ht hr he hd hsize (fun n hn => ⟨bandCoefficient_nonneg ps hJ v n, hc n hn⟩)
    ((bandCoefficient_mass ps J v).trans_le hmass) henergy hN hinc
  have hx := lt_of_lt_of_le zero_lt_one hX
  have h0 : 0 ≤ ∑ p ∈ ps, J / (p : ℝ) :=
    sum_nonneg fun _ _ => div_nonneg hJ (Nat.cast_nonneg _)
  refine (bandMoment_reduction ps D hJ hu).trans ?_
  refine (mul_le_mul_of_nonneg_left hbound (pow_nonneg h0 _)).trans ?_
  refine (mul_le_mul_of_nonneg_right hexcess (Real.rpow_nonneg hx.le _)).trans ?_
  rw [← Real.rpow_add hx]
  exact Real.rpow_le_rpow_of_exponent_le hX (by linarith)

end ShellAnalysis.V07
