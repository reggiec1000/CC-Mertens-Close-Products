import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Paper v0.7, §§4 and 6.1 — short orders and induced character moments

We use a finite prime set and actual complex Dirichlet characters. A primitive
moment at the small conductor and the number of prime divisors suffice to
control the sum of the maximal induced moments. The large sieve needed to
estimate the primitive moment is a separate step.
-/

noncomputable section

namespace ShellAnalysis.V07
open Real

/-- Normalized prime sum $J S_d$ at level $d$. -/
def bandSum (ps : Finset ℕ) (J : ℝ) {d : ℕ} (χ : DirichletCharacter ℂ d) : ℂ :=
  ∑ p ∈ ps, (J : ℂ) / p * χ (p : ZMod d)

variable {f d : ℕ} {ps : Finset ℕ} {R J : ℝ}

/-- The change of level removes terms only at primes dividing the new modulus.
Use the number of distinct prime factors of $d$ as the loss. -/
theorem bandSum_changeLevel (χ : DirichletCharacter ℂ f) (hfd : f ∣ d) (hd : d ≠ 0)
    (hps : ∀ p ∈ ps, Nat.Prime p ∧ R ≤ (p : ℝ)) (hR : 0 < R) (hJ : 0 ≤ J) :
    ‖bandSum ps J (DirichletCharacter.changeLevel hfd χ) - bandSum ps J χ‖ ≤
      J * d.primeFactors.card / R := by
  unfold bandSum
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ p ∈ ps, if p ∈ d.primeFactors then J / R else 0 := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hp', hpr⟩ := hps p hp
      by_cases h : p ∈ d.primeFactors
      · have hnu : ¬ IsUnit (p : ZMod d) := fun hu =>
          hp'.coprime_iff_not_dvd.mp ((ZMod.isUnit_iff_coprime p d).mp hu)
            (Nat.dvd_of_mem_primeFactors h)
        rw [ite_eq_left h, MulChar.map_nonunit _ hnu, mul_zero, zero_sub, norm_neg,
          norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg hJ, Complex.norm_natCast]
        exact (mul_le_of_le_one_right (by positivity) (χ.norm_le_one _)).trans
          (div_le_div_of_nonneg_left hJ hR hpr)
      · have hc : Nat.Coprime p d := hp'.coprime_iff_not_dvd.mpr
          (fun hdvd => h (hp'.mem_primeFactors hdvd hd))
        have he := DirichletCharacter.changeLevel_eq_cast_of_dvd χ hfd (ZMod.unitOfCoprime p hc)
        rw [ZMod.coe_unitOfCoprime, ZMod.cast_natCast hfd] at he
        rw [ite_eq_right h, he, sub_self, norm_zero]
    _ ≤ J * d.primeFactors.card / R := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hc : (ps.filter fun p => p ∈ d.primeFactors).card ≤ d.primeFactors.card :=
        Finset.card_le_card (fun p hp => (Finset.mem_filter.mp hp).2)
      exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (div_nonneg hJ hR.le)).trans_eq
        (by ring)

open scoped Classical

/-- All primitive characters at level $f$, including conductor one. -/
def primitives (f : ℕ) : Finset (DirichletCharacter ℂ f) :=
  Finset.univ.filter fun χ : DirichletCharacter ℂ f => χ.IsPrimitive

/-- Maximum over the represented moduli divisible by $f$, with empty value zero. -/
def maximalInduced (ps D : Finset ℕ) (J : ℝ) (r : ℕ) (χ : DirichletCharacter ℂ f) : ℝ :=
  (insert 0 D : Finset ℕ).sup' (Finset.insert_nonempty _ _) fun d =>
    if h : d ≠ 0 ∧ f ∣ d then ‖bandSum ps J (DirichletCharacter.changeLevel h.2 χ)‖ ^ r
    else 0

theorem induced_le_maximal {D : Finset ℕ} (hd : d ∈ D) (h0 : d ≠ 0) (hfd : f ∣ d)
    (χ : DirichletCharacter ℂ f) (r : ℕ) :
    ‖bandSum ps J (DirichletCharacter.changeLevel hfd χ)‖ ^ r ≤ maximalInduced ps D J r χ := by
  unfold maximalInduced
  apply Finset.le_sup'_of_le _ (Finset.mem_insert_of_mem hd)
  rw [dite_eq_left (And.intro h0 hfd)]

/-- Bound both terms after taking the power. This allows any order,
including the trivial order zero and the even orders used in the paper. -/
theorem maximalInduced_le {D : Finset ℕ} {B : ℝ} (χ : DirichletCharacter ℂ f) (r : ℕ)
    (hps : ∀ p ∈ ps, Nat.Prime p ∧ R ≤ (p : ℝ)) (hR : 0 < R) (hJ : 0 ≤ J)
    (hB : 0 ≤ B) (hD : ∀ d ∈ D, J * d.primeFactors.card ≤ B) :
    maximalInduced ps D J r χ ≤ 2^(r-1) * (‖bandSum ps J χ‖^r + (B/R)^r) := by
  unfold maximalInduced
  apply Finset.sup'_le
  intro d hd
  split_ifs with h
  · have hm : d ∈ D := (Finset.mem_insert.mp hd).resolve_left h.1
    have hdiff := (bandSum_changeLevel χ h.2 h.1 hps hR hJ).trans
      (div_le_div_of_nonneg_right (hD d hm) hR.le)
    have bound := (norm_le_norm_add_norm_sub' (bandSum ps J (DirichletCharacter.changeLevel h.2 χ))
      (bandSum ps J χ)).trans (add_le_add le_rfl hdiff)
    exact (pow_le_pow_left₀ (norm_nonneg _) bound r).trans
      (add_pow_le (norm_nonneg _) (div_nonneg hB hR.le) r)
  · positivity

/-- A dyadic block with positive integer lower endpoint $F$ contains at
most $2F^2$ primitive characters across all its levels. -/
theorem primitive_block_card {F : ℕ} (hF : 0 < F) :
    (∑ f ∈ Finset.Ico F (2*F), ((primitives f).card : ℝ)) ≤ 2 * (F : ℝ)^2 := by
  calc
    _ ≤ ∑ _f ∈ Finset.Ico F (2*F), (2 * (F : ℝ)) := by
      apply Finset.sum_le_sum
      intro f hf
      obtain ⟨hl, hu⟩ := Finset.mem_Ico.mp hf
      let _ : NeZero f := ⟨(hF.trans_le hl).ne'⟩
      let _ : HasEnoughRootsOfUnity ℂ (Monoid.exponent (ZMod f)ˣ) :=
        { prim := ⟨_, Complex.isPrimitiveRoot_exp _ (NeZero.ne _)⟩
          cyc := rootsOfUnity.isCyclic ℂ _ }
      have h := Finset.card_le_univ (primitives f)
      rw [← Nat.card_eq_fintype_card,
        DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity] at h
      exact_mod_cast h.trans ((Nat.totient_le f).trans hu.le)
    _ = 2 * (F : ℝ)^2 := by
      have heq : 2*F - F = F := by omega
      rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico, heq]
      ring

/-- Sum after maximizing separately above each primitive character. The
cost of the deleted primes is paid only once per primitive character. -/
theorem induced_block_moment {F : ℕ} {D : Finset ℕ} {B : ℝ} (hF : 0 < F)
    (r : ℕ) (hps : ∀ p ∈ ps, Nat.Prime p ∧ R ≤ (p : ℝ)) (hR : 0 < R) (hJ : 0 ≤ J)
    (hB : 0 ≤ B) (hD : ∀ d ∈ D, J * d.primeFactors.card ≤ B) :
    (∑ f ∈ Finset.Ico F (2*F), ∑ χ ∈ primitives f, maximalInduced ps D J r χ) ≤
      2^(r-1) * ((∑ f ∈ Finset.Ico F (2*F), ∑ χ ∈ primitives f, ‖bandSum ps J χ‖^r)
        + 2 * (F : ℝ)^2 * (B/R)^r) := by
  calc
    _ ≤ ∑ f ∈ Finset.Ico F (2*F), ∑ χ ∈ primitives f,
        2^(r-1) * (‖bandSum ps J χ‖^r + (B/R)^r) := by
      exact Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun χ _ =>
        maximalInduced_le χ r hps hR hJ hB hD
    _ = 2^(r-1) * ((∑ f ∈ Finset.Ico F (2*F), ∑ χ ∈ primitives f, ‖bandSum ps J χ‖^r)
        + (∑ f ∈ Finset.Ico F (2*F), ((primitives f).card : ℝ)) * (B/R)^r) := by
      simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
        nsmul_eq_mul, ← Finset.sum_mul]
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (mul_le_mul_of_nonneg_right (primitive_block_card hF)
          (pow_nonneg (div_nonneg hB hR.le) r))) (by positivity)

/-- Length after cancelling c factors, equation (4.1). The input on c
comes from the lower cutoff R ≥ P^(1-4/J) and log gcd ≤ E. -/
theorem residual_length {a H E : ℝ} {c : ℕ} (ha : 0 < a) (hJ : 20 ≤ J)
    (hE : 0 ≤ E) (hH : 0 ≤ H) (hc : (c : ℝ) * (a * (1 - 4/J)) ≤ E) :
    let u := ⌊(H+E)/a⌋₊ - c
    H - a - 5*E/J ≤ (u : ℝ)*a ∧ (u : ℝ)*a ≤ H+E := by
  let r := ⌊(H+E)/a⌋₊
  have hJ0 : 0 < J := by linarith
  have hp : 0 < 1 - 4/J := sub_pos.mpr ((div_lt_iff₀ hJ0).mpr (by linarith))
  have hcancel : (c : ℝ)*a ≤ E + 5*E/J := by
    apply le_of_mul_le_mul_right _ hp
    rw [mul_assoc]
    refine hc.trans ?_
    have heq : (E + 5*E/J)*(1 - 4/J) - E = E*(J-20)/J^2 := by
      field_simp
      ring
    apply sub_nonneg.mp
    rw [heq]
    exact div_nonneg (mul_nonneg hE (sub_nonneg.mpr hJ)) (sq_nonneg J)
  have hlo : H+E < ((r : ℝ) + 1)*a := (div_lt_iff₀ ha).mp (Nat.lt_floor_add_one _)
  have hhi : (r : ℝ)*a ≤ H+E := (le_div_iff₀ ha).mp (Nat.floor_le (by positivity))
  constructor
  · have hr : (r : ℝ) ≤ ((r-c : ℕ) : ℝ) + (c : ℝ) := by
      exact_mod_cast (show r ≤ r-c+c by omega)
    have hrr := mul_le_mul_of_nonneg_right hr ha.le
    change H - a - 5*E/J ≤ ((r-c : ℕ) : ℝ)*a
    linarith only [hrr, hcancel, hlo]
  · exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le r c)) ha.le).trans hhi

/-- The fixed order in §3 and dyadic large-sieve order in §4.3 both
fit after cancellation. In particular the correct bound on twice the
short order is H/(2a). The case F=1 is included. -/
theorem conductor_orders {a H E F : ℝ} {c : ℕ} (ha : 0 < a) (hJ : 20 ≤ J)
    (hH : 20*a ≤ H) (hE : 0 ≤ E) (hE' : E ≤ H/50)
    (hc : (c : ℝ) * (a * (1 - 4/J)) ≤ E) (hF : 1 ≤ F) (hF' : log F ≤ H/8) :
    let u := ⌊(H+E)/a⌋₊ - c
    let v := ⌊H/(4*a)⌋₊
    let w := ⌊2*log F/a⌋₊
    2*v ≤ u ∧ u ≤ 6*v ∧ 2*(w : ℝ) ≤ H/(2*a) ∧ H/(2*a) < (u : ℝ) := by
  let u := ⌊(H+E)/a⌋₊ - c
  let v := ⌊H/(4*a)⌋₊
  let w := ⌊2*log F/a⌋₊
  have hH0 : 0 ≤ H := by linarith
  have hJ0 : 0 < J := by linarith
  obtain ⟨hlo,hhi⟩ := residual_length ha hJ hE hH0 hc
  have hloss : 5*E/J ≤ E := (div_le_iff₀ hJ0).mpr (by
    linarith only [hE, mul_le_mul_of_nonneg_left hJ hE])
  have hu : H/(2*a) < (u : ℝ) := by
    rw [div_lt_iff₀ (by positivity : 0 < 2*a)]
    change H - a - 5*E/J ≤ (u : ℝ)*a at hlo
    linarith only [hlo, ha, hH, hloss, hE']
  have hv₁ : (v : ℝ)*(4*a) ≤ H :=
    (le_div_iff₀ (by positivity : 0 < 4*a)).mp (Nat.floor_le (by positivity))
  have hv₂ : H < ((v : ℝ)+1)*(4*a) :=
    (div_lt_iff₀ (by positivity : 0 < 4*a)).mp (Nat.lt_floor_add_one _)
  have hw : (w : ℝ)*a ≤ 2*log F := (le_div_iff₀ ha).mp
    (Nat.floor_le (div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg hF)) ha.le))
  refine ⟨?_, ?_, ?_, hu⟩
  · have hv : 2*(v : ℝ) ≤ H/(2*a) :=
      (le_div_iff₀ (by positivity : 0 < 2*a)).mpr (by linarith only [hv₁])
    exact_mod_cast hv.trans hu.le
  · have hbound : (u : ℝ) ≤ 6*(v : ℝ) := by
      apply le_of_mul_le_mul_right _ ha
      change (u : ℝ)*a ≤ H+E at hhi
      linarith only [hhi, hE', hv₂, hH, ha]
    exact_mod_cast hbound
  · change 2*(w : ℝ) ≤ H/(2*a)
    rw [le_div_iff₀ (by positivity : 0 < 2*a)]
    linarith only [hw, hF']

/-- Trivial norm bound for every character, with no primitive hypothesis. -/
theorem bandSum_norm_le (χ : DirichletCharacter ℂ f) (ps : Finset ℕ) (hJ : 0 ≤ J) :
    ‖bandSum ps J χ‖ ≤ ∑ p ∈ ps, J / (p : ℝ) := by
  unfold bandSum
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro p _
  rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg hJ, Complex.norm_natCast]
  exact mul_le_of_le_one_right (by positivity) (χ.norm_le_one _)

/-- Extract the excess powers and sum the weights above one conductor,
before applying the short moment estimate. -/
theorem induced_weighted_le {D : Finset ℕ} {M A : ℝ} {w : ℕ → ℝ} {r u : ℕ}
    (χ : DirichletCharacter ℂ f) (hJ : 0 ≤ J)
    (hM : (∑ p ∈ ps, J / (p : ℝ)) ≤ M) (hr : r ≤ u)
    (hD : ∀ d ∈ D, d ≠ 0) (hw : ∀ d ∈ D, 0 ≤ w d)
    (hA : (∑ d ∈ D, if f ∣ d then w d else 0) ≤ A) :
    (∑ d ∈ D, if h : f ∣ d then w d *
      ‖bandSum ps J (DirichletCharacter.changeLevel h χ)‖ ^ u else 0) ≤
      A * M^(u-r) * maximalInduced ps D J r χ := by
  have hm : 0 ≤ M := (Finset.sum_nonneg (fun _ _ => by positivity)).trans hM
  have hmax : 0 ≤ maximalInduced ps D J r χ := by
    unfold maximalInduced
    apply Finset.le_sup'_of_le _ (Finset.mem_insert_self 0 D)
    simp
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hA (mul_nonneg (by positivity) hmax))
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro d hd
  by_cases h : f ∣ d
  · rw [dite_eq_left h, ite_eq_left h]
    apply mul_le_mul_of_nonneg_left _ (hw d hd)
    rw [show u = u-r+r from (Nat.sub_add_cancel hr).symm, pow_add, Nat.add_sub_cancel]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) ((bandSum_norm_le _ ps hJ).trans hM) _)
      (induced_le_maximal hd (hD d hd) h χ r) (by positivity) (by positivity)
  · rw [dite_eq_right h, ite_eq_right h, zero_mul]

/-- Dyadic block inequality of §4.3. The two remaining analytic estimates
are a bound A for the mass above one conductor and the primitive moment
on the right side. The choice w(d) = 1/φ(d) recovers the paper's weights. -/
theorem induced_weighted_block {D : Finset ℕ} {F r u : ℕ} {A M B : ℝ} {w : ℕ → ℝ}
    (hF : 0 < F) (hr : r ≤ u) (hps : ∀ p ∈ ps, Nat.Prime p ∧ R ≤ (p : ℝ))
    (hR : 0 < R) (hJ : 0 ≤ J) (hB : 0 ≤ B) (hB' : ∀ d ∈ D, J * d.primeFactors.card ≤ B)
    (hD : ∀ d ∈ D, d ≠ 0) (hw : ∀ d ∈ D, 0 ≤ w d)
    (hA : ∀ f ∈ Finset.Ico F (2*F), (∑ d ∈ D, if f ∣ d then w d else 0) ≤ A)
    (hM : (∑ p ∈ ps, J / (p : ℝ)) ≤ M) :
    (∑ f ∈ Finset.Ico F (2*F), ∑ χ ∈ primitives f, ∑ d ∈ D,
      if h : f ∣ d then w d * ‖bandSum ps J (DirichletCharacter.changeLevel h χ)‖ ^ u
      else 0) ≤
      A * M^(u-r) * (2^(r-1) * ((∑ f ∈ Finset.Ico F (2*F), ∑ χ ∈ primitives f,
        ‖bandSum ps J χ‖^r) + 2 * (F : ℝ)^2 * (B/R)^r)) := by
  have hm : 0 ≤ M := (Finset.sum_nonneg (fun _ _ => by positivity)).trans hM
  have ha : 0 ≤ A := by
    refine le_trans ?_ (hA F (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩))
    apply Finset.sum_nonneg
    intro d hd
    split_ifs
    · exact hw d hd
    · exact le_rfl
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (induced_block_moment hF r hps hR hJ hB hB')
    (by positivity))
  simp only [Finset.mul_sum]
  exact Finset.sum_le_sum fun f hf => Finset.sum_le_sum fun χ _ =>
    induced_weighted_le χ hJ hM hr hD hw (hA f hf)

end ShellAnalysis.V07
