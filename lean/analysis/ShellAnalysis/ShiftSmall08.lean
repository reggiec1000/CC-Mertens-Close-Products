import ShellAnalysis.ShiftWeight08
import ShellAnalysis.ShiftBlock08
import ShellAnalysis.ShiftCover08
import ShellAnalysis.ShiftBudget08

/-! # Paper 1, §6.1. The contribution of small conductors

The logarithm of the cutoff is τH, with τ fixed strictly below 1/2.
The conductor weight retains κ until the choice of the primitive moment.
This allows τ to approach 1/2 even though the residue moduli may be larger.
-/
noncomputable section
namespace ShellAnalysis.V08
open Real Filter Finset V07

theorem shift_modulus {ps : Finset ℕ} {P L : ℝ} {d : ℕ}
    (hd : d ∈ jointDivisors ps P (exp L)) :
    0 < d ∧ (d:ℝ) ≤ exp L ∧ d.primeFactors ⊆ ps := by
  obtain ⟨hd,_,hs⟩ := mem_filter.mp hd
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hd
  exact ⟨h₁,(Nat.cast_le.mpr h₂).trans (Nat.floor_le (exp_pos _).le),hs⟩

theorem shift_small_finite {H J a m C θ σ τ r : ℝ} {ps : Finset ℕ} {k : ℕ}
    (s : ShiftScale H J a m) (hc : 0 < C) (hs : LargeSieveAt C) (hc' : 2*C+2 ≤ J)
    (ht : θ ≤ 1) (hτ : τ < 1/2) (hr : 0 < r) (hr' : r ≤ 1/10)
    (hfrac : 2*(1+5*r)*τ ≤ 1-r) (ha : 2*J ≤ r*a)
    (hp : ∀ p ∈ ps, Nat.Prime p ∧ exp (a*(1-r)) ≤ (p:ℝ) ∧ (p:ℝ) ≤ exp a)
    (hk : (1-r)*H ≤ (k:ℝ)*a) (hk' : (k:ℝ) ≤ 2*m) (hgap : 100*log J ≤ (θ-σ)*J) :
    smallMoment ps (jointDivisors ps (exp a) (exp (θ*H))) 1 k (τ*H) ≤
      (1/J)^k * exp (-(σ*m*J)) / 2 := by
  have hj : 1 ≤ J := by linarith only [s.large]
  have hh := (exp_pos J).trans_eq s.height
  have ha₀ : 0 < a := by linarith only [s.room,hj]
  have hτH : τ*H ≤ H/2 := by linarith only [mul_le_mul_of_nonneg_right hτ.le hh.le]
  have hκ : shiftKappa a J ≤ r :=
    (div_le_iff₀ ha₀).mpr (by linarith only [ha,hj,log_nonneg hj])
  have hweak (p : ℕ) (h : p ∈ ps) (b : ℝ) (hb : b ≤ 1-r) :
      Nat.Prime p ∧ exp (a*b) ≤ (p:ℝ) ∧ (p:ℝ) ≤ exp a :=
    ⟨(hp p h).1,(exp_le_exp.mpr (mul_le_mul_of_nonneg_left hb ha₀.le)).trans
      (hp p h).2.1,(hp p h).2.2⟩
  have hm := shift_mass (by linarith only [s.room,s.large] : 20 ≤ a)
    (fun p h => hweak p h _ (by linarith only [hr']))
  let D := jointDivisors ps (exp a) (exp (θ*H))
  let X := exp (a - shiftKappa a J*(θ*H) + 10*exp (shiftKappa a J*a)*5)
  have hd (d : ℕ) (h : d ∈ D) : 0 < d ∧ (d:ℝ) ≤ exp H :=
    ⟨(shift_modulus h).1,(shift_modulus h).2.1.trans
      (exp_le_exp.mpr (mul_le_of_le_one_left hh.le ht))⟩
  have hw (f : ℕ) (hf : 0 < f) :
      (∑ d ∈ D, if f ∣ d then 1/(d.totient:ℝ) else 0) ≤ X*(f:ℝ)^(r-1) := by
    apply (shift_weight_exact (L := θ*H) (by linarith only [s.room,s.large] : 10 ≤ a)
      s.positive s.small hf (fun p h => hweak p h _ (by linarith only [hr'])) hm).trans
    exact mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_exponent_le (by exact_mod_cast hf) (by linarith only [hκ])) (exp_pos _).le
  refine le_trans (small_cover hh.le (show τ*H ≤ H by linarith only [hτH,hh])
    (A := X * exp a * ((200:ℝ)^k * (2*C+2))) (by unfold X; positivity)
    (fun d h => (hd d h).1) ?_) (shift_small_budget s hc hc' ht hk' hgap)
  intro F hf hF
  refine shift_block hc hs s.large s.height hr hr' ha (exp_pos _) hp hd
    (fun _ h => (shift_modulus h).2.2) hw hf (hF.trans hτH) ?_
  refine (mul_le_mul_of_nonneg_left hF (by positivity : 0 ≤ 2*(1+5*r))).trans ?_
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hfrac hh.le).trans hk

/-- The normalization and all block costs are already included.
The threshold for H is independent of the chosen m and order k. -/
theorem shift_small {K l u C θ σ τ A : ℝ} (hc : 0 < A) (hs : LargeSieveAt A)
    (hl : 0 < l) (ht : θ ≤ 1) (hg : σ < θ) (hτ : 0 ≤ τ) (hτ' : τ < 1/2) :
    ∀ᶠ H : ℝ in atTop, ∀ m : ℝ, H^(1/3:ℝ) ≤ m → m*(log H)^2/H ∈ Set.Icc l u →
      ∀ k : ℕ, |(k:ℝ)-m| ≤ C*m/log H →
      smallMoment (edgePool K H m)
        (jointDivisors (edgePool K H m) (exp (H/m)) (exp (θ*H))) 1 k (τ*H) ≤
        (1/log H)^k * exp (-(σ*m*log H)) / 2 := by
  obtain ⟨r,hr,hr',hfrac⟩ := shift_fraction hτ hτ'
  filter_upwards [shift_scale (K := K) (u := u) (C := C) hl hr hr',
    tendsto_log_atTop.eventually_ge_atTop (2*A+2),
    tendsto_log_atTop.eventually (shift_log_cost (sub_pos.mpr hg))] with H h hA hgap
  intro m hm hξ k hk
  obtain ⟨s,ha,hp,hk'⟩ := h m hm hξ
  obtain ⟨h₁,h₂⟩ := hk' k hk
  exact shift_small_finite s hc hs hA ht hτ' hr hr' hfrac ha hp h₁ h₂ hgap

end ShellAnalysis.V08
