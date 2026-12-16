import ShellAnalysis.Critical08
import ShellAnalysis.Incidence08
import ShellAnalysis.Mass08
import ShellAnalysis.Multiplicity08
import ShellAnalysis.Rankin08
import ShellAnalysis.Total08

/-!
# v0.8, §§3–4, critical range

For any subset of the prime band the only additional number-theoretic
bound in the theorem below is its additive energy. The remaining
hypotheses are the band endpoints, parameter range and explicit slack.
This bounds the character expression after the congruence reduction.
-/
noncomputable section
namespace ShellAnalysis.V08
open Real Finset ShellAnalysis.V07

/-- From the energy inequality to the sum over all cancellation counts
in §4.2. All ordered multiplicities, divisor counts and moduli are included.
The conclusion retains a power saving after paying exp E. -/
theorem critical_of_energy (ps : Finset ℕ) {a H J θ ρ ε E : ℝ}
    (ha : 0 < a) (hJ : 20 ≤ J) (hlog : J = log H) (hH : 20*a ≤ H)
    (ht : 0 < θ) (ht' : θ ≤ 1/4) (hk : |J/a - 1/2| ≤ 1/10)
    (hE₀ : 0 ≤ E) (hE : E ≤ criticalLambda θ * (J/a) * H)
    (hp : ∀ p ∈ ps, Nat.Prime p ∧ exp (a*(1-4/J)) ≤ (p:ℝ) ∧ (p:ℝ) ≤ exp a)
    (hr : 2*θ ≤ ρ) (hε : 0 < ε) (he : ε ≤ θ/50) (hlarge : 4000 ≤ J*ε) :
    let v := ⌊H/(4*a)⌋₊
    let X := (exp a)^v
    let k := J/a
    let r := ⌊(H+E)/a⌋₊
    let I := (range (r+1)).filter fun c : ℕ => (c : ℝ) * (a * (1 - 4/J)) ≤ E
    let D := bandProducts ps ⌊(1-θ)*(v : ℝ)⌋₊
    let ω := ∑ p ∈ ps, 1 / (p : ℝ)
    1 ≤ (v:ℝ)*ε/4 →
    energy (bandProducts ps v) ≤ X ^ (3*(1-k)-ρ+ε) →
    (∀ u : ℕ, 2*v ≤ u → u ≤ 6*v → bandMoment ps D J u ≤ X ^ (-θ/5)) ∧
    4 * (r.factorial : ℝ) *
      (∑ c ∈ I, (r.choose c : ℝ) * ω^c * exp E * (1/J)^(r-c) * bandMoment ps D J (r-c)) ≤
      4 * (r.factorial : ℝ) * ((ω + 1/J)^r * exp (-(θ/5)*H/8)) := by
  intro v X k r I D ω hv henergy
  have hJ₀ : 0 < J := by linarith
  have hH₀ : 0 < H := by linarith
  have hk' : J/a ≤ 3/5 := by linarith [(abs_le.mp hk).2]
  have hJa : J ≤ a := by linarith [(div_le_iff₀ ha).mp hk']
  have hθ : θ ≤ 1 := by linarith
  have h₁ : 4/J ≤ ε/4 := (div_le_iff₀ hJ₀).mpr (by linarith)
  have h₂ : 4000 ≤ a*ε := hlarge.trans (mul_le_mul_of_nonneg_right hJa hε.le)
  have hl₂ : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have h₃ : log 2 ≤ (v:ℝ)*a*ε/4 := by
    linarith only [hJ,hJa,hl₂,mul_le_mul_of_nonneg_left hv ha.le]
  have hl : 100*log 2 ≤ θ*H := by
    linarith only [hl₂,h₂,mul_le_mul_of_nonneg_right hH hε.le,
      mul_le_mul_of_nonneg_right he hH₀.le]
  have hpr := fun p h => (hp p h).1
  have hband := fun p h => (hp p h).2
  have hwide (p : ℕ) (h : p ∈ ps) :
      Nat.Prime p ∧ exp (a/2) ≤ (p:ℝ) ∧ (p:ℝ) ≤ exp a := by
    have hw : 4/J ≤ 1/2 := (div_le_iff₀ hJ₀).mpr (by linarith)
    exact ⟨hpr p h, (exp_le_exp.mpr (by nlinarith)).trans (hband p h).1, (hband p h).2⟩
  have hexp : exp J = H := hlog ▸ exp_log hH₀
  have hvu : (v:ℝ)*(4*a) ≤ H :=
    (le_div_iff₀ (by positivity : 0 < 4*a)).mp (Nat.floor_le (by positivity))
  have hvl : H ≤ 5*((v:ℝ)*a) := by
    have hb : H < ((v:ℝ)+1)*(4*a) :=
      (div_lt_iff₀ (by positivity : 0 < 4*a)).mp (Nat.lt_floor_add_one _)
    linarith only [hb,hH]
  have hvJ : (v:ℝ)*J ≤ exp J := by
    rw [hexp]
    exact (mul_le_mul_of_nonneg_left hJa (Nat.cast_nonneg _)).trans (by linarith)
  have hw := critical_mass hJ hJa hp
  have hmass : (∑ p ∈ ps, J / (p:ℝ)) ≤ exp (a*ε/4) := by
    calc
      _ = J * ∑ p ∈ ps, 1 / (p:ℝ) := by simp only [mul_sum, mul_one_div]
      _ ≤ J * (100/J) := mul_le_mul_of_nonneg_left hw hJ₀.le
      _ ≤ _ := by rw [mul_div_cancel₀ _ hJ₀.ne']; linarith [add_one_le_exp (a*ε/4)]
  have hcost : 2 * exp J * (∑ p ∈ ps, 1 / (p:ℝ)) ≤ (v:ℝ)*a*ε/4 := by
    rw [hexp]
    refine (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ 2*H)).trans ?_
    rw [← mul_div_assoc, div_le_iff₀ hJ₀]
    linarith only [hvl,mul_le_mul_of_nonneg_left hlarge (by positivity : 0 ≤ (v:ℝ)*a)]
  have hcard := band_count ha hJ hk' hθ hband hcost
  have hX : 1 ≤ X := one_le_pow₀ (Real.one_le_exp ha.le)
  have hd : (D.card:ℝ) ≤ X ^ ((1-θ)*(1-k)+ε) :=
    hcard.trans (rpow_le_rpow_of_exponent_le hX (by linarith))
  have hc := coefficient_max (ε := ε) hpr hJ₀ ha (by linarith) (fun p h => (hband p h).1) hvJ
  have hn := incidence_power_bound (ε := ε) ps v ⌊(1-θ)*(v:ℝ)⌋₊ ha hwide (by linarith)
  have hi := total_incidence (k := k) ha hJ ht hθ hε.le h₁ hv h₃ hband hcard
  refine ⟨?_, critical_cancellation_sum ps ha hJ hH ht hk hE₀ hE hpr hr hε.le he hl hmass
    hd hc henergy hn hi⟩
  intro u hu hu'
  have h0 : 0 ≤ ∑ p ∈ ps, J / (p:ℝ) := sum_nonneg (fun _ _ => by positivity)
  have hX' : 2 ≤ X ^ (θ/20) := by
    unfold X
    rw [rpow_def_of_pos (by positivity), Real.log_pow, Real.log_exp,
      ← Real.log_le_iff_le_exp (by norm_num : (0:ℝ) < 2)]
    linarith only [hl, mul_le_mul_of_nonneg_left hvl ht.le]
  have hd₀ (d : ℕ) (h : d ∈ D) : 0 < d := by
    have hpos := (bandProduct_size hband h).1
    exact Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hpos)
  exact bandMoment_saving ps D hJ₀.le hu hX hX' hk' ht hr he hd₀ hd hc
    (critical_prime_power ha hε.le h0 hmass (by omega : v ≤ 4*v))
    (critical_prime_power ha hε.le h0 hmass (by omega : u-2*v ≤ 4*v))
    henergy hn hi

end ShellAnalysis.V08
