import ShellAnalysis.EdgeMajorant08

/-! # Paper 1, §§6–7. Exact partition of the prime polynomial

The bands cover [0,K) in the edge coordinate. Equality at K belongs
to the short remainder, including any prime at the cutoff. -/
noncomputable section
namespace ShellAnalysis.V08
open Real Finset

variable {n : ℕ}

def edgeRemainder (G : EdgeGrid n) (H m : ℝ) (β : ℕ → ℂ) (t : ℝ) : ℂ :=
  ∑ p ∈ primeCutoff (H/m) \ univ.biUnion (edgePrimes G H m), scaled β p * wave p t

theorem edge_split (G : EdgeGrid n) (H m : ℝ) (β : ℕ → ℂ) (t : ℝ) :
    primePoly (H/m) β t = edgeRemainder G H m β t + ∑ i, edgePoly G H m β i t := by
  have hsub : univ.biUnion (edgePrimes G H m) ⊆ primeCutoff (H/m) := by
    intro p hp
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hp
    exact (mem_filter.mp hi).1
  have hd : Set.PairwiseDisjoint (↑(univ : Finset (Fin n))) (edgePrimes G H m) := by
    intro i _ j _ hij
    exact disjoint_left.mpr fun _ hi hj =>
      Set.disjoint_left.mp (G.separate hij) (mem_filter.mp hi).2 (mem_filter.mp hj).2
  unfold primePoly edgeRemainder edgePoly
  rw [← sum_biUnion hd,sum_sdiff hsub]

theorem edge_outside_iff (G : EdgeGrid n) {H m : ℝ} (hh : 0 < H) (hm : 1 ≤ m)
    {p : ℕ} (hp : p ∈ primeCutoff (H/m)) :
    p ∉ univ.biUnion (edgePrimes G H m) ↔ G.K ≤ log m * (1-log p/(H/m)) := by
  have hm₀ := zero_lt_one.trans_le hm
  obtain ⟨hpr,hup⟩ := mem_primeCutoff.mp hp
  have hlog := (log_le_iff_le_exp (Nat.cast_pos.mpr hpr.pos)).mpr hup
  have hz := mul_nonneg (log_nonneg hm)
    (sub_nonneg.mpr ((div_le_one (div_pos hh hm₀)).mpr hlog))
  constructor
  · intro hout
    by_contra! hlt
    obtain ⟨i,hi⟩ := G.cover _ ⟨hz,hlt⟩
    exact hout (mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨hp,hi⟩⟩)
  · intro hge hin
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hin
    exact ((mem_filter.mp hi).2.2.trans_le (G.stop i)).not_ge hge

theorem edge_remainder_strip (G : EdgeGrid n) {H m : ℝ} (hh : 0 < H) (hm : 1 < m)
    (β : ℕ → ℂ) (t : ℝ) :
    edgeRemainder G H m β t = strip (H/m) 0 ((H/m)*(1-G.K/log m)) β t := by
  have ha := div_pos hh (zero_lt_one.trans hm)
  have hU := log_pos hm
  unfold edgeRemainder strip
  refine sum_congr ?_ fun _ _ => rfl
  ext p
  rw [mem_sdiff,mem_filter]
  refine and_congr_right fun hp => ?_
  have hpr := (mem_primeCutoff.mp hp).1
  have hlog := log_pos (Nat.one_lt_cast.mpr hpr.one_lt : (1:ℝ) < p)
  rw [edge_outside_iff G hh hm.le hp,and_iff_right hlog,
    mul_comm (log m),← div_le_iff₀ hU,le_sub_comm,mul_comm (H/m),← div_le_iff₀ ha]

end ShellAnalysis.V08
