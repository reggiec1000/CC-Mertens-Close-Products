import ShellAnalysis.JointResidues08

/-! # Paper 1, §6.2. Support and product lengths at the edge

The right endpoints place the bands in the common prime pool. The left
endpoints give individual upper cutoffs, retaining the full length saving
in the weighted sum of orders.
-/
namespace ShellAnalysis.V08
open Finset Real

theorem joint_length {n : ℕ} (G : EdgeGrid n) {T H m η C : ℝ} {r : Fin n → ℕ}
    (ht : 0 < T) (hh : log T = H) (hh' : 1 < H) (hm : 1 < m)
    (hr : AdmissibleOrders H m η C G.left r) :
    (∀ i, ∀ p ∈ edgePrimes G H m i, Nat.Prime p) ∧
    Pairwise (fun i j => Disjoint (edgePrimes G H m i) (edgePrimes G H m j)) ∧
    (∀ i, edgePrimes G H m i ⊆ edgePool G.K H m) ∧
    ∀ N ∈ jointSupport (edgePrimes G H m) r, 0 < (N:ℝ) ∧
      (N:ℝ) ≤ T * exp (η*m*log H) := by
  have hH := zero_lt_one.trans hh'
  have hJ := log_pos hh'
  have hU := log_pos hm
  have ha := div_pos hH (zero_lt_one.trans hm)
  have hprime (i : Fin n) (p : ℕ) (hp : p ∈ edgePrimes G H m i) : Nat.Prime p :=
    (mem_primeCutoff.mp (mem_filter.mp hp).1).1
  have hpos (i : Fin n) (p : ℕ) (hp : p ∈ edgePrimes G H m i) : 0 < (p:ℝ) :=
    Nat.cast_pos.mpr (hprime i p hp).pos
  refine ⟨hprime,?_,?_,?_⟩
  · intro i j hij
    exact disjoint_left.mpr fun _ hi hj =>
      Set.disjoint_left.mp (G.separate hij) (mem_filter.mp hi).2 (mem_filter.mp hj).2
  · intro i p hp
    refine mem_filter.mpr ⟨(mem_filter.mp hp).1,(le_log_iff_exp_le (hpos i p hp)).mp ?_⟩
    have hb : 1 - log p/(H/m) ≤ G.K/log m :=
      (le_div_iff₀ hU).mpr ((mul_comm _ _).trans_le
        ((mem_filter.mp hp).2.2.le.trans (G.stop i)))
    rw [mul_comm]
    exact (le_div_iff₀ ha).mp (by linarith only [hb])
  · intro N hN
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hN
    have hmem (i : Fin n) (j : Fin (r i)) : p i j ∈ edgePrimes G H m i :=
      Fintype.mem_piFinset.mp (Fintype.mem_piFinset.mp hp i) j
    let a (i : Fin n) := (H/m)*(1-G.left i/log m)
    have hcut (i : Fin n) (j : Fin (r i)) : (p i j:ℝ) ≤ exp (a i) := by
      have hb : G.left i/log m ≤ 1-log (p i j)/(H/m) :=
        (div_le_iff₀ hU).mpr ((mem_filter.mp (hmem i j)).2.1.trans_eq (mul_comm _ _))
      apply (log_le_iff_le_exp (hpos i _ (hmem i j))).mp
      unfold a
      rw [mul_comm]
      exact (div_le_iff₀ ha).mp (by linarith only [hb])
    have hlen : (∑ i, (r i:ℝ)*a i) ≤ H + η*m*log H := by
      have he : η*(m*(log H)^2/H)*H/log H = η*m*log H := by field_simp
      unfold a
      simp only [← mul_assoc]
      rw [← he]
      exact hr.2
    simp only [jointProd,Nat.cast_prod]
    refine ⟨prod_pos fun i _ => prod_pos fun j _ => hpos i _ (hmem i j),?_⟩
    calc
      _ ≤ ∏ i, ∏ _ : Fin (r i), exp (a i) := prod_le_prod₀
        (fun i _ => prod_nonneg fun _ _ => Nat.cast_nonneg _) fun i _ =>
          prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun j _ => hcut i j
      _ = exp (∑ i, (r i:ℝ)*a i) := by
        rw [Real.exp_sum]
        refine prod_congr rfl fun i _ => ?_
        rw [← Real.exp_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      _ ≤ exp (H + η*m*log H) := exp_le_exp.mpr hlen
      _ = _ := by rw [exp_add, ← hh, exp_log ht]

end ShellAnalysis.V08
