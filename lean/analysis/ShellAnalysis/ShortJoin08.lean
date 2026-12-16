import ShellAnalysis.CoverData
import ShellAnalysis.EdgeShort08

/-! # Paper 1, §6.3. Assembling the short strips

The upper endpoint of every strip controls all its products, including
tuples in which a prime occurs several times. The same half-open strips
give the exact polynomial decomposition and the variance in each cost. -/
noncomputable section
namespace ShellAnalysis.V08
open Real

private theorem strip_product_le (xs : List ℕ) (c : ℝ)
    (hx : ∀ p ∈ xs, (p:ℝ) ≤ exp c) :
    (xs.prod : ℝ) ≤ exp ((xs.length:ℝ)*c) := by
  induction xs with
  | nil => simp
  | cons p xs ih =>
    obtain ⟨hp,ht⟩ := List.forall_mem_cons.mp hx
    rw [List.prod_cons,Nat.cast_mul,List.length_cons,Nat.cast_succ,add_mul,
      one_mul,exp_add,mul_comm (exp _)]
    exact mul_le_mul hp (ih ht) (Nat.cast_nonneg _) (exp_pos _).le

theorem short_join {A T m ρ rate a : ℝ} (ht : 0 < T) (β : ℕ → ℂ) (n : ℕ)
    (b : ℕ → ℝ) (r : ℕ → ℕ) (v : ℕ → ℝ) (hb : Antitone b) (hz : b n = 0)
    (hp : ∀ k < n, 0 < v k) (hs : (∑ k ∈ Finset.range n, v k) ≤ ρ*m/2)
    (hn : (n:ℝ) ≤ exp m) (hlen : ∀ k < n, (r k:ℝ)*b k ≤ log T)
    (hcost : ∀ k < n, A * ((r k).factorial:ℝ) * (∑ p ∈ (primeCutoff a).filter
      (fun p : ℕ => b (k+1) < log p ∧ log p ≤ b k), ‖scaled β p‖^2)^(r k) ≤
      (v k)^(2*r k) * exp (-(rate+m))) :
    ShortRemainder A T m ρ rate (strip a 0 (b 0) β) := by
  let ps (k : ℕ) := (primeCutoff a).filter (fun p : ℕ => b (k+1) < log p ∧ log p ≤ b k)
  have hps (k : ℕ) (p : ℕ) (h : p ∈ (ps k).toList) : p.Prime ∧ log p ≤ b k := by
    obtain ⟨hc,_,hu⟩ := Finset.mem_filter.mp (Finset.mem_toList.mp h)
    exact ⟨(mem_primeCutoff.mp hc).1,hu⟩
  rw [← Fin.sum_univ_eq_sum_range] at hs
  refine ⟨n,fun i => (ps i.val).toList,fun _ => scaled β,fun i => r i.val,fun i => v i.val,
    fun i => (ps i.val).nodup_toList,fun i p h => PrimeBounds.natPrime_iff.mp (hps i.val p h).1,
    ?_,?_,fun i => hp _ i.isLt,hs,hn,?_⟩
  · intro i xs hxs
    obtain ⟨hl,hmem⟩ := Shell.Coefficients.mem_tuples.mp hxs
    refine (strip_product_le xs (b i.val) ?_).trans ?_
    · intro p h
      obtain ⟨hpr,hu⟩ := hps i.val p (hmem p h)
      exact (log_le_iff_le_exp (Nat.cast_pos.mpr hpr.pos)).mp hu
    · rw [hl]
      exact (exp_le_exp.mpr (hlen _ i.isLt)).trans_eq (exp_log ht)
  · funext t
    have h := strip_split a β t b n hb
    rw [hz,← Fin.sum_univ_eq_sum_range] at h
    rw [h]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [shortPoly,Finset.toList_toFinset]
    rfl
  · intro i
    rw [Finset.toList_toFinset]
    exact hcost _ i.isLt

end ShellAnalysis.V08
