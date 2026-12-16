import ShellAnalysis.ConductorMass08
import ShellAnalysis.PrimitiveSieve08
import ShellAnalysis.SieveExponent08
import ShellAnalysis.SplitGap08

/-! # Paper 1, §4.3. A uniform bound for one block of conductors

The Rankin weight supplies F^(-9/10) and the short primitive moment
costs at most F^(9/10). Their product is independent of F. Include the
change-of-level error before cancelling these two powers.
-/
noncomputable section
namespace ShellAnalysis.V08
open Finset Real V07

private theorem balance_block {u v : ℕ} {C F X a S Y : ℝ}
    (hC : 0 < C) (hF : 0 < F) (hX : 0 < X) (hv : 2*v ≤ u)
    (hS : S ≤ 2*C*(exp a * F^(9/10:ℝ))) (hY : F^2 * Y ≤ exp a * F^(9/10:ℝ)) :
    X * F^(-(9/10:ℝ)) * 100^(u-2*v) * (2^(2*v-1) * (S + 2*F^2 * Y)) ≤
      X * exp a * ((200:ℝ)^u * (2*C+2)) := by
  have hsum : S + 2*F^2*Y ≤ (2*C+2) * (exp a * F^(9/10:ℝ)) := by
    linarith only [hS,hY]
  have hcost : (100:ℝ)^(u-2*v) * 2^(2*v-1) ≤ 200^u := by
    rw [show (200:ℝ) = 100 * 2 by norm_num, mul_pow]
    exact mul_le_mul (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _))
      (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity) (by positivity)
  have hF' : F^(-(9/10:ℝ)) * F^(9/10:ℝ) = 1 := by
    rw [← rpow_add hF, neg_add_cancel, rpow_zero]
  let A := X * F^(-(9/10:ℝ))
  have hA : 0 ≤ A := by unfold A; positivity
  rw [← mul_assoc, mul_assoc (X * _)]
  refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcost hA) (by positivity)).trans_eq ?_
  unfold A
  calc
    _ = X * exp a * ((200:ℝ)^u * (2*C+2)) * (F^(-(9/10:ℝ)) * F^(9/10:ℝ)) := by ring
    _ = _ := by rw [hF',mul_one]

variable {ps : Finset ℕ} {H J a C : ℝ}

theorem normalized_mass (s : LowerScale H J a)
    (hp : ∀ p ∈ ps, Nat.Prime p ∧ exp (a*(1-4/J)) ≤ (p:ℝ) ∧ (p:ℝ) ≤ exp a) :
    (∑ p ∈ ps, J / (p:ℝ)) ≤ 100 := by
  have h := critical_mass (by linarith only [s.large]) s.ja hp
  have he := mul_le_mul_of_nonneg_left h s.jpos.le
  rw [mul_sum, mul_div_cancel₀ _ s.jpos.ne'] at he
  simpa only [mul_one_div] using he

theorem lower_block (s : LowerScale H J a) (hc : 0 < C) (hs : LargeSieveAt C)
    (hp : ∀ p ∈ ps, Nat.Prime p ∧ exp (a*(1-4/J)) ≤ (p:ℝ) ∧ (p:ℝ) ≤ exp a)
    {F u : ℕ} (hf : 0 < F) (hf' : log (F:ℝ) ≤ H/8) (hu : H/(2*a) < (u:ℝ)) :
    (∑ f ∈ Ico F (2*F), ∑ χ ∈ primitives f, ∑ d ∈ lowerModuli ps H a,
      if h : f ∣ d then 1 / (d.totient:ℝ) *
        ‖bandSum ps J (DirichletCharacter.changeLevel h χ)‖ ^ u else 0) ≤
      exp (-(J/a)*H/80) * exp a * ((200:ℝ)^u * (2*C+2)) := by
  let v := ⌊2*log (F:ℝ)/a⌋₊
  have hR := exp_pos (a*(1-4/J))
  have hF₁ : 1 ≤ (F:ℝ) := by exact_mod_cast hf
  have ha := s.pos
  have hh := s.hpos
  have hJ := s.jpos
  have hm := normalized_mass s hp
  have hpr (p : ℕ) (h : p ∈ ps) := (hp p h).1
  have hD (d : ℕ) (hd : d ∈ lowerModuli ps H a) :
      J * d.primeFactors.card ≤ H := by
    have hℓ := factors_le hpr hd
    refine (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hℓ) hJ.le).trans ?_
    rw [mul_comm]
    refine (mul_le_mul_of_nonneg_left s.ja (Nat.cast_nonneg _)).trans ?_
    exact s.modulus_size.1.trans (by linarith only [hh])
  have horder : 2*v ≤ u := by
    have hv : (v:ℝ)*a ≤ 2*log (F:ℝ) := (le_div_iff₀ ha).mp
      (Nat.floor_le (div_nonneg (mul_nonneg (by norm_num) (log_nonneg hF₁)) ha.le))
    have hu' := (div_lt_iff₀ (by positivity : 0 < 2*a)).mp hu
    have h : (2:ℝ)*v ≤ u := le_of_mul_le_mul_right
      (by linarith only [hv,hu',hf']) ha
    exact_mod_cast h
  obtain ⟨hv,hlen,hpow,herr⟩ := sieve_exponent ha (by linarith only [s.large])
    s.height s.upper hF₁ hf'
  have hprim := primitive_sieve hc hs hf hJ hR hp hm hv hlen
  have hblock := induced_weighted_block (ps := ps) (D := lowerModuli ps H a)
    (w := fun d => 1 / (d.totient:ℝ)) hf horder
    (fun p h => ⟨(hp p h).1,(hp p h).2.1⟩) hR hJ.le hh.le hD
    (fun _ hd => (band_pos hpr hd).ne') (fun _ _ => by positivity)
    (fun _ h => conductor_block_mass s hp hf (mem_Ico.mp h).1) hm
  refine hblock.trans (balance_block hc (Nat.cast_pos.mpr hf) (exp_pos _) horder ?_ herr)
  exact hprim.trans (by
    rw [mul_assoc (2*C)]
    exact mul_le_mul_of_nonneg_left hpow (by positivity))

end ShellAnalysis.V08
