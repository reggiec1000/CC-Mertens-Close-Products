import ShellAnalysis.Paper2MomentCover
import ShellAnalysis.Paper2MomentSum

/-! # Paper 2, Theorem 6(ii). Real moments

The size threshold works simultaneously for every admissible
multiplicative sequence. No independence of the coefficient sequence
from X is needed. -/
noncomputable section
namespace ShellAnalysis.Paper2
open Filter Real Topology MeasureTheory V08

/-- The moment bound for every fixed real p ≥ 2. -/
theorem moment_bound {ι : Type} {L : Filter ι} {X P : ι → ℝ} {k p : ℝ}
    (hk : 2 < k) (hp : 2 ≤ p) (hx : Tendsto X L atTop) (hy : ∀ᶠ i in L, 0 < P i)
    (h : Tendsto (fun i => log (P i)/log (log (X i))) L (𝓝 k)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in L, ∀ c : ℕ → ℂ, (∀ n, ‖c n‖ ≤ 1) → PointMult c →
      (∫ t in Set.Icc (0:ℝ) 1, ‖trigPoly (smoothNumbers (X i) (P i)) c t‖^p) ≤
        (psi (X i) (P i):ℝ)^p / X i * X i^(max 0 (1/k-(p-2)*(k-2)/(4*k))+ε) := by
  intro ε he
  have hk₁ : 1 < k := by linarith only [hk]
  obtain ⟨δ,hd,hbudget⟩ := moment_budget hk hp he
  filter_upwards [hx.eventually (moment_cover hd), hx.eventually hbudget,
    hx.eventually (eventually_gt_atTop (0:ℝ)), smooth_count_full hk₁
      (le_rfl : (1:ℝ) ≤ 1) hx hy h δ hd, local_mean_square hk₁ hx hy h δ hd,
    pointwise_bound hk hx hy h δ hd] with i hcover hB hx₀ hψ hL hpt
  intro c hc hm
  obtain ⟨S,hs,hz,ht⟩ := hcover
  let W := momentWeight (X i) k p δ (psi (X i) (P i))
  have hw (z : ℝ × ℝ) (hmem : z ∈ S) : 0 ≤ W z.2 := by
    have hr := zero_lt_one.trans_le ((hz z hmem).1.trans (hz z hmem).2.1)
    unfold W momentWeight
    positivity
  refine moment_sum (X := X i) (P := P i) (c := c) (B := X i^δ) hx₀ hp
    (by positivity) (by positivity) S hs hz W hw ?_ ?_
  · intro t hmem
    obtain ⟨z,hz',x,hx',j,hj,ξ,heq,hξ,hlo,hhi⟩ := ht t hmem
    obtain ⟨ha,hr,_⟩ := hz z hz'
    obtain ⟨_,_,hlt,hcop⟩ := mem_arcSet.mp hx'
    have hq := Nat.zero_lt_of_lt hlt
    have hc' : Nat.Coprime ((x.2:ℤ).natAbs) x.1 := by simpa using hcop
    have hsup := (hpt (x.2:ℤ) x.1 ξ hq hc' hhi c hc hm).2
    refine ⟨z,hz',moment_at_arc hk hp hx₀ ha hr hx' hj heq hξ hlo ?_⟩
    simpa only [center,Int.cast_natCast] using hsup
  · intro z hz'
    obtain ⟨ha,hr,hrx⟩ := hz z hz'
    have hlocal := hL z.1 z.2 ha hr hrx c hc
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlocal (hw z hz'))
      (by positivity : 0 ≤ 2*X i^δ)).trans (hB _ hψ.1 _ _ ha hr hrx)

end ShellAnalysis.Paper2
