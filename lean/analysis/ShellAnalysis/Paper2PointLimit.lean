import ShellAnalysis.Paper2PointData

/-! # Paper 2, §6. Uniform losses and the two forms of Theorem 5

The cutoff P eventually dominates log X. We reserve half of the
exponent tolerance for changing the normalization from X^α to Ψ. -/
noncomputable section
namespace ShellAnalysis.Paper2
open Filter Topology Real V08

theorem point_inputs_limit {ι : Type} {L : Filter ι} {X P : ι → ℝ} {k : ℝ}
    (hk : 1 < k) (hx : Tendsto X L atTop) (hp : ∀ᶠ i in L, 0 < P i)
    (h : Tendsto (fun i => log (P i)/log (log (X i))) L (𝓝 k)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in L, ∃ E : ℝ, LocalInputs (X i) (P i) (1-1/k) E ∧ 1+log (X i) ≤ E ∧
      1000000*E^20 ≤ (X i)^(ε/2) ∧
      (X i)^((1-1/k)-ε/2) ≤ (psi (X i) (P i):ℝ) := by
  filter_upwards [local_inputs_limit hk hx hp h (by positivity : 0 < ε/4),
    smooth_count_full hk (le_rfl : (1:ℝ) ≤ 1) hx hp h _ (half_pos he),
    hx.eventually (tendsto_log_atTop.eventually_gt_atTop 1),
    h.eventually (Ioi_mem_nhds hk)] with i ih ih' hlog hr
  obtain ⟨E,hi,hl⟩ := ih
  have hx₀ : 0 < X i := by linarith only [hi.1]
  have hp₀ := zero_lt_one.trans_le hi.2.1
  have hlog₀ := zero_lt_one.trans hlog
  have hb : log (X i) ≤ P i := by
    apply (log_le_log_iff hlog₀ hp₀).mp
    exact ((one_lt_div (log_pos hlog)).mp hr).le
  refine ⟨E,hi,by linarith only [hi.2.2.2.2.2.1,hb],?_,ih'.1⟩
  calc
    _ = (1000*E^10)^2 := by ring
    _ ≤ ((X i)^(ε/4))^2 := pow_le_pow_left₀ (by positivity) hl _
    _ = _ := by rw [sq,← Real.rpow_add hx₀,show ε/4+ε/4=ε/2 by ring]

theorem point_normalize {X Q P E α ε k Z : ℝ} (hx : 1 ≤ X) (hq : 0 < Q)
    (he : 0 < ε) (hk : 0 < k) (ha : α = 1-1/k)
    (hl : 1000000*E^20 ≤ X^(ε/2)) (hψ : X^(α-ε/2) ≤ (psi X P:ℝ))
    (hz : Z ≤ 1000000*E^20 * (X^α*Q^(1/2-α))) :
    Z ≤ X^(α+ε)*Q^(1/2-α) ∧
    Z ≤ (psi X P:ℝ)*Q^(-(k-2)/(2*k))*X^ε := by
  have hx₀ := zero_lt_one.trans_le hx
  have hb : 1/2-α = -(k-2)/(2*k) := by rw [ha]; field_simp; ring
  have ht := hz.trans (mul_le_mul_of_nonneg_right hl
    (by positivity : 0 ≤ X^α*Q^(1/2-α)))
  constructor
  · rw [Real.rpow_add hx₀]
    exact ht.trans ((mul_le_mul_of_nonneg_right
      (rpow_le_rpow_of_exponent_le hx (show ε/2 ≤ ε by linarith)) (by positivity)).trans_eq
        (by ring))
  · refine ht.trans (le_trans ?_ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hψ (by positivity)) (by positivity)))
    have hex : X^ε = X^(ε/2)*X^(ε/2) := by rw [← rpow_add hx₀,add_halves]
    rw [hb,Real.rpow_sub hx₀,hex]
    exact le_of_eq (by field_simp)

end ShellAnalysis.Paper2
