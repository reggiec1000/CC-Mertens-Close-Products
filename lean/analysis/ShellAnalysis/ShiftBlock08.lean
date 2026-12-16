import ShellAnalysis.ShiftExponent08
import ShellAnalysis.PrimitiveSieve08
import ShellAnalysis.Mass08

/-! # Paper 1, §6.1. The small conductors on a dyadic interval

Use the reciprocal primes directly. The cost of a fixed constant to
the k-th power and the normalization by J^k are paid at the end.
The prime factors of d are all at least exp(1), so the cost of passage
from the primitive character to level d uses at most H primes.
-/
noncomputable section
namespace ShellAnalysis.V08
open Finset Real V07

theorem shift_mass {ps : Finset ℕ} {a : ℝ} (ha : 20 ≤ a)
    (hp : ∀ p ∈ ps, Nat.Prime p ∧ exp (a*(4/5)) ≤ (p:ℝ) ∧ (p:ℝ) ≤ exp a) :
    (∑ p ∈ ps, 1 / (p:ℝ)) ≤ 5 := by
  refine (critical_mass (J := 20) le_rfl ha ?_).trans (by norm_num)
  rwa [show (1-4/20:ℝ) = 4/5 by norm_num]

theorem shift_block {ps D : Finset ℕ} {H J a X C : ℝ} {F k : ℕ}
    (hc : 0 < C) (hs : LargeSieveAt C) (hJ : 1000 ≤ J) (he : exp J = H)
    {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1/10) (ha : 2*J ≤ r*a) (hx : 0 < X)
    (hp : ∀ p ∈ ps, Nat.Prime p ∧ exp (a*(1-r)) ≤ (p:ℝ) ∧ (p:ℝ) ≤ exp a)
    (hd : ∀ d ∈ D, 0 < d ∧ (d:ℝ) ≤ exp H) (hd' : ∀ d ∈ D, d.primeFactors ⊆ ps)
    (hw : ∀ f : ℕ, 0 < f → (∑ d ∈ D, if f ∣ d then 1/(d.totient:ℝ) else 0) ≤
      X*(f:ℝ)^(r-1))
    (hf : 0 < F) (hf' : log (F:ℝ) ≤ H/2) (hk : 2*(1+5*r)*log (F:ℝ) ≤ (k:ℝ)*a) :
    (∑ f ∈ Ico F (2*F), ∑ χ ∈ primitives f, ∑ d ∈ D,
      if h : f ∣ d then 1 / (d.totient:ℝ) *
        ‖bandSum ps 1 (DirichletCharacter.changeLevel h χ)‖ ^ k else 0) ≤
      X * exp a * ((200:ℝ)^k * (2*C+2)) := by
  let v := ⌊(1+5*r)*log (F:ℝ)/a⌋₊
  have hR := exp_pos (a*(1-r))
  have hF₁ : 1 ≤ (F:ℝ) := by exact_mod_cast hf
  have ha₂ : 20 ≤ a := le_of_mul_le_mul_left (by linarith only [ha,hJ,hr']) hr
  have ha₀ : 0 < a := by linarith only [ha₂]
  have hh : 0 < H := (exp_pos J).trans_eq he
  have hl := mul_le_mul_of_nonneg_left (by linarith only [hr'] : 4/5 ≤ 1-r) ha₀.le
  have hm : (∑ p ∈ ps, 1 / (p:ℝ)) ≤ 100 := by
    refine (shift_mass ha₂ ?_).trans (by norm_num)
    exact fun p h => ⟨(hp p h).1,(exp_le_exp.mpr hl).trans (hp p h).2.1,(hp p h).2.2⟩
  have hD (d : ℕ) (hm' : d ∈ D) : 1 * (d.primeFactors.card:ℝ) ≤ H := by
    rw [mul_comm, ← exp_le_exp, exp_natCast_mul, ← prod_const]
    refine le_trans ?_ ((Nat.cast_le.mpr (Nat.le_of_dvd (hd d hm').1
      d.prod_primeFactors_dvd)).trans (hd d hm').2)
    rw [Nat.cast_prod]
    refine prod_le_prod₀ (fun _ _ => (exp_pos _).le) fun p h =>
      (exp_le_exp.mpr ?_).trans (hp p (hd' d hm' h)).2.1
    linarith only [ha₂,hl]
  have horder : 2*v ≤ k := by
    have hv : (v:ℝ)*a ≤ (1+5*r)*log (F:ℝ) := (le_div_iff₀ ha₀).mp
      (Nat.floor_le (div_nonneg (mul_nonneg (by positivity) (log_nonneg hF₁)) ha₀.le))
    have h : (2:ℝ)*v ≤ k := le_of_mul_le_mul_right
      (by linarith only [hv,hk]) ha₀
    exact_mod_cast h
  have hweight (f : ℕ) (hm' : f ∈ Ico F (2*F)) :
      (∑ d ∈ D, if f ∣ d then 1/(d.totient:ℝ) else 0) ≤ X*(F:ℝ)^(r-1) := by
    have h := (mem_Ico.mp hm').1
    exact (hw f (hf.trans_le h)).trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr hf) (Nat.cast_le.mpr h) (by linarith only [hr'])) hx.le)
  obtain ⟨hv,hlen,hpow,herr⟩ := shift_exponent hJ he hr hr' ha hF₁ hf'
  have hprim := primitive_sieve hc hs hf zero_lt_one hR hp hm hv hlen
  have hblock := induced_weighted_block (ps := ps) (D := D)
    (w := fun d => 1 / (d.totient:ℝ)) hf horder
    (fun p h => ⟨(hp p h).1,(hp p h).2.1⟩) hR zero_le_one hh.le hD
    (fun d h => (hd d h).1.ne') (fun _ _ => by positivity) hweight hm
  refine hblock.trans (shift_balance hc (Nat.cast_pos.mpr hf) hx horder ?_ herr)
  exact hprim.trans (by
    rw [mul_assoc (2*C)]
    exact mul_le_mul_of_nonneg_left hpow (by positivity))

end ShellAnalysis.V08
