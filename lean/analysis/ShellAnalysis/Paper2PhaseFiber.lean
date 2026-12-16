import ShellAnalysis.Paper2Local
import ShellAnalysis.Paper2Smooth

/-! # Paper 2, §6. Spacing within one phase fiber

Two points with the same lift integer r satisfy two inequalities on
their difference. Adding them after scaling gives a single estimate
for every Q, including ξ = 0. The common gcd g and the smooth divisor d
then give spacing qd without assuming d is coprime to q. -/
noncomputable section
namespace ShellAnalysis.Paper2
open Real Finset V08

/-- Conditions sufficient for the spacing and diameter estimates.
When the quotient m/g is small we take d = m/g itself. -/
structure PhaseFiber (X P Q T ξ c : ℝ) (a : ℤ) (q g d : ℕ) (r : ℤ) (m : ℕ) : Prop where
  size : (m:ℝ) ≤ X*P/Q
  residue : ∃ j : ℤ, r = a*m-(q:ℤ)*j
  arc : (r:ℝ)+(q:ℝ)*ξ*m ∈ Set.Icc ((q:ℝ)*c) ((q:ℝ)*c+(q:ℝ)/Q)
  gcd : Nat.gcd m q = g
  divides : g*d ∣ m
  choice : m = g*d ∨ T ≤ (d:ℝ)*P

variable {X P Q T ξ c : ℝ} {a r : ℤ} {q g d m n : ℕ}

private theorem phase_residue_dvd (ha : Nat.Coprime a.natAbs q)
    (hm : PhaseFiber X P Q T ξ c a q g d r m)
    (hn : PhaseFiber X P Q T ξ c a q g d r n) (hle : n ≤ m) : q ∣ m-n := by
  obtain ⟨j,hj⟩ := hm.residue
  obtain ⟨k,hk⟩ := hn.residue
  have hz : (q:ℤ) ∣ a*((m-n:ℕ):ℤ) := by
    refine ⟨j-k,?_⟩
    rw [Int.ofNat_sub hle]
    linarith only [hj,hk]
  rw [Int.natCast_dvd,Int.natAbs_mul,Int.natAbs_natCast] at hz
  exact ha.symm.dvd_mul_left.mp hz

private theorem phase_spacing (hq : 0 < q) (ha : Nat.Coprime a.natAbs q)
    (hm : PhaseFiber X P Q T ξ c a q g d r m)
    (hn : PhaseFiber X P Q T ξ c a q g d r n) (hle : n ≤ m) : q*d ∣ m-n := by
  have hq' := phase_residue_dvd ha hm hn hle
  have hd := Nat.dvd_sub hm.divides hn.divides
  have hgm : g ∣ m := hm.gcd ▸ Nat.gcd_dvd_left m q
  have hgq : g ∣ q := hm.gcd ▸ Nat.gcd_dvd_right m q
  have hgr := hgq.trans hq'
  have hc := Nat.coprime_div_gcd_div_gcd (m := m) (n := q) (Nat.gcd_pos_of_pos_right m hq)
  rw [hm.gcd] at hc
  have hc' := hc.of_dvd_left ((Nat.dvd_div_iff_mul_dvd hgm).mpr hm.divides)
  have h₁ : d ∣ (m-n)/g := (Nat.dvd_div_iff_mul_dvd hgr).mpr hd
  have h₂ : q/g ∣ (m-n)/g := (Nat.dvd_div_iff_mul_dvd hgr).mpr
    (by rw [Nat.mul_div_cancel' hgq]; exact hq')
  have h := (Nat.dvd_div_iff_mul_dvd hgr).mp (hc'.symm.mul_dvd_of_dvd_of_dvd h₂ h₁)
  rwa [← mul_assoc,Nat.mul_div_cancel' hgq] at h

private theorem phase_diameter (hx : 0 < X) (hp : 1 ≤ P) (hq : 0 < q)
    (hQ : Q = (q:ℝ)*(1+X*|ξ|)) (hT : X/Q^2 ≤ T)
    (hm : PhaseFiber X P Q T ξ c a q g d r m)
    (hn : PhaseFiber X P Q T ξ c a q g d r n) (hle : n ≤ m) :
    ((m-n:ℕ):ℝ) ≤ 2*P*(q:ℝ)*T := by
  have hq₀ : 0 < (q:ℝ) := Nat.cast_pos.mpr hq
  have hQ₀ : 0 < Q := by rw [hQ]; positivity
  have hp₀ := zero_lt_one.trans_le hp
  have hξ : (q:ℝ)*|ξ| * ((m:ℝ)-n) ≤ (q:ℝ)/Q := by
    rcases le_total 0 ξ with h|h
    · rw [abs_of_nonneg h]
      linarith only [hm.arc.2,hn.arc.1]
    · rw [abs_of_nonpos h]
      linarith only [hn.arc.2,hm.arc.1]
  rw [Nat.cast_sub hle]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hT (by positivity : 0 ≤ 2*P*(q:ℝ)))
  rw [← mul_div_assoc,le_div_iff₀ (by positivity : 0 < Q^2)]
  have hd := (sub_le_self (m:ℝ) (Nat.cast_nonneg n)).trans hm.size
  have h₁ := mul_le_mul_of_nonneg_left ((le_div_iff₀ hQ₀).mp hd) hq₀.le
  have h₂ := mul_le_mul_of_nonneg_left ((le_div_iff₀ hQ₀).mp hξ) hx.le
  have h₃ := mul_le_mul_of_nonneg_left hp (mul_pos hq₀ hx).le
  have h₄ := congrArg (fun z : ℝ => ((m:ℝ)-n)*z*Q) hQ
  linarith only [h₁,h₂,h₃,h₄]

theorem phase_fiber_card (hx : 0 < X) (hp : 1 ≤ P) (hq : 0 < q)
    (ha : Nat.Coprime a.natAbs q) (hQ : Q = (q:ℝ)*(1+X*|ξ|)) (hT : X/Q^2 ≤ T)
    (hd : 0 < d) (S : Finset ℕ) (hS : ∀ m ∈ S, PhaseFiber X P Q T ξ c a q g d r m) :
    S.card ≤ ⌊2*P^2⌋₊+1 := by
  rcases S.eq_empty_or_nonempty with h|h
  · simp [h]
  let n := S.min' h
  have hn := hS n (S.min'_mem h)
  have hle : ∀ m ∈ S, n ≤ m := fun m hm => S.min'_le m hm
  have hdiv : ∀ m ∈ S, q*d ∣ m-n := fun m hm => phase_spacing hq ha (hS m hm) hn (hle m hm)
  rw [← card_range (⌊2*P^2⌋₊+1)]
  apply card_le_card_of_injOn (fun m => (m-n)/(q*d))
  · intro m hm
    have hm' := hS m hm
    have hb : ((m-n:ℕ):ℝ) ≤ 2*P^2*((q*d:ℕ):ℝ) := by
      by_cases hw : T ≤ (d:ℝ)*P
      · refine (phase_diameter hx hp hq hQ hT hm' hn (hle m hm)).trans ?_
        rw [Nat.cast_mul]
        exact (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ 2*P*(q:ℝ))).trans_eq (by ring)
      · rw [hm'.choice.resolve_right hw,hn.choice.resolve_right hw,Nat.sub_self,Nat.cast_zero]
        positivity
    apply mem_range.mpr
    apply Nat.lt_succ_of_le
    apply Nat.le_floor
    apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr (Nat.mul_pos hq hd) : (0:ℝ) < (q*d:ℕ))
    rw [← Nat.cast_mul,Nat.div_mul_cancel (hdiv m hm)]
    exact hb
  · intro m hm k hk he
    have hs := congrArg (fun z : ℕ => z*(q*d)) he
    dsimp only at hs
    rw [Nat.div_mul_cancel (hdiv m hm),Nat.div_mul_cancel (hdiv k hk)] at hs
    have hm' := hle m hm
    have hk' := hle k hk
    omega

end ShellAnalysis.Paper2
