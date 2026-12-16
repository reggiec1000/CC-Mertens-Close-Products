import ShellAnalysis.EnergyBands07
import Mathlib.Data.List.Sublists
import Mathlib.Algebra.BigOperators.Associated

/-!
# Pointwise divisor incidence for the critical band

Filter the prime factors of a nonzero gap to the given band. The list has
length at most 2v, counting repetitions. Each admissible divisor is the
product of a sublist, so the estimate is uniform in the divisor length.
-/
noncomputable section
namespace ShellAnalysis.V08
open Real Finset ShellAnalysis.V07

private theorem list_size (L : List ℕ) {a : ℝ}
    (h : ∀ p ∈ L, exp (a/2) ≤ (p:ℝ)) : exp (a/2)^L.length ≤ (L.prod : ℝ) := by
  induction L with
  | nil => simp
  | cons p l ih =>
    rw [List.length_cons, pow_succ', List.prod_cons, Nat.cast_mul]
    exact mul_le_mul (h p (by simp)) (ih (fun q hq => h q (by simp [hq])))
      (by positivity) (by positivity)

theorem incidence_count_bound (ps : Finset ℕ) (v ℓ : ℕ) {a : ℝ} (ha : 0 < a)
    (hps : ∀ p ∈ ps, Nat.Prime p ∧ Real.exp (a/2) ≤ (p:ℝ) ∧ (p:ℝ) ≤ Real.exp a)
    (t : ℤ) (ht : t ∈ gaps (bandProducts ps v)) :
    incidence (bandProducts ps ℓ) t ≤ (2:ℝ)^(2*v) := by
  have upper (n : ℕ) (h : n ∈ bandProducts ps v) : (n : ℝ) ≤ exp a ^ v := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp h
    rw [Nat.cast_prod]
    calc
      _ ≤ ∏ _ : Fin v, exp a := Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _)
        fun i _ => (hps (p i) (Fintype.mem_piFinset.mp hp i)).2.2
      _ = _ := by simp
  obtain ⟨hne,hm⟩ := mem_erase.mp ht
  have hn : t.natAbs ≠ 0 := by omega
  have hsize : (t.natAbs : ℝ) ≤ exp a ^ v := by
    obtain ⟨p,hp,hpt⟩ := mem_image.mp hm
    obtain ⟨hp₁,hp₂⟩ := mem_product.mp hp
    unfold gap at hpt
    rcases le_total p.1 p.2 with h|h
    · exact (Nat.cast_le.mpr (show t.natAbs ≤ p.2 by omega)).trans (upper _ hp₂)
    · exact (Nat.cast_le.mpr (show t.natAbs ≤ p.1 by omega)).trans (upper _ hp₁)
  let L := t.natAbs.primeFactorsList.filter (fun p => decide (p ∈ ps))
  have hlen : L.length ≤ 2*v := by
    have hsub : L.Sublist t.natAbs.primeFactorsList := List.filter_sublist
    have hdvd := hsub.prod_dvd_prod
    rw [Nat.prod_primeFactorsList hn] at hdvd
    have hlo := list_size L (a := a)
      (fun p hp => (hps p (of_decide_eq_true (List.mem_filter.mp hp).2)).2.1)
    have hh := hlo.trans ((Nat.cast_le.mpr (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd)).trans hsize)
    rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, Real.exp_le_exp] at hh
    have aux : (L.length:ℝ) ≤ 2*(v:ℝ) := by
      apply le_of_mul_le_mul_right _ ha
      linarith
    exact_mod_cast aux
  have hsubset : ((bandProducts ps ℓ).filter fun d : ℕ => (d : ℤ) ∣ t) ⊆
      (L.sublists.map List.prod).toFinset := by
    intro d hd
    obtain ⟨hd,hdv⟩ := mem_filter.mp hd
    have hdt := Int.natCast_dvd.mp hdv
    have hd0 : d ≠ 0 := by
      intro he
      rw [he,zero_dvd_iff] at hdt
      exact hn hdt
    have hs := (Nat.primeFactorsList_sublist_of_dvd hdt hn).filter (fun p => decide (p ∈ ps))
    have he : d.primeFactorsList.filter (fun p => decide (p ∈ ps)) = d.primeFactorsList := by
      apply List.filter_eq_self.mpr
      intro q hq
      apply decide_eq_true
      have hprime := Nat.prime_of_mem_primeFactorsList hq
      have hqd := Nat.dvd_of_mem_primeFactorsList hq
      obtain ⟨p,hp,hprod⟩ := mem_image.mp hd
      rw [← hprod] at hqd
      obtain ⟨i,_,hi⟩ := (hprime.prime.dvd_finsetProd_iff _).mp hqd
      have hi' := Fintype.mem_piFinset.mp hp i
      have hEq : q = p i := ((Nat.dvd_prime (hps _ hi').1).mp hi).resolve_left hprime.ne_one
      rw [hEq]
      exact hi'
    rw [he] at hs
    exact List.mem_toFinset.mpr (List.mem_map.mpr
      ⟨d.primeFactorsList,List.mem_sublists.mpr hs,Nat.prod_primeFactorsList hd0⟩)
  have hc := (card_le_card hsubset).trans (List.toFinset_card_le _)
  rw [List.length_map,List.length_sublists] at hc
  have hc' := hc.trans (Nat.pow_le_pow_right (by decide : 0 < 2) hlen)
  unfold incidence
  exact_mod_cast hc'

theorem incidence_power_bound (ps : Finset ℕ) (v ℓ : ℕ) {a ε : ℝ} (ha : 0 < a)
    (hps : ∀ p ∈ ps, Nat.Prime p ∧ Real.exp (a/2) ≤ (p:ℝ) ∧ (p:ℝ) ≤ Real.exp a)
    (he : 2 * Real.log 2 ≤ a * ε) (t : ℤ) (ht : t ∈ gaps (bandProducts ps v)) :
    incidence (bandProducts ps ℓ) t ≤ ((Real.exp a)^v)^ε := by
  refine (incidence_count_bound ps v ℓ ha hps t ht).trans ?_
  rw [Real.rpow_def_of_pos (by positivity : 0 < (exp a)^v), Real.log_pow, Real.log_exp]
  rw [← Real.exp_log (show 0 < (2:ℝ) ^ (2*v) by positivity), Real.exp_le_exp, Real.log_pow]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) v)]

end ShellAnalysis.V08
