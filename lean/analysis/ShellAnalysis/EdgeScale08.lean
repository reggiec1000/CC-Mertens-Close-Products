import ShellAnalysis.SharpTail08

/-! # Paper 1, §6. Uniform scalar estimates for the mixed moment

On a fixed ξ interval, U = J − 2 log J + log ξ. A single tolerance δ
controls the loss in U/J, in log U and in log R. The exact identity
R(U−w) = (1+ηξ/J)U accounts for the full w shift.
-/
namespace ShellAnalysis.V08
open Real Filter

private theorem edge_window {l u δ : ℝ} (hl : 0 < l)
    (hd : 0 < δ) (hd' : δ ≤ 1/2) (K q : ℝ) :
    ∀ᶠ H : ℝ in atTop, ∀ m : ℝ, 0 < m → m*(log H)^2/H ∈ Set.Icc l u →
      let J := log H
      let U := log m
      0 < J ∧ K < U ∧ J/2 ≤ U ∧ (1-δ)*J ≤ U ∧ U ≤ J ∧
        log J + 1 + q ≤ J ∧ 0 ≤ log U + q := by
  have hg : ∀ᶠ J : ℝ in atTop,
      0 < J ∧ 2*K < J ∧ 2*exp (-q) ≤ J ∧ log J + 1 + q ≤ J ∧
      2*log J - log l ≤ δ*J ∧ log u ≤ 2*log J := by
    filter_upwards [eventually_ge_atTop (1:ℝ), eventually_gt_atTop (2*K),
      eventually_ge_atTop (2*exp (-q)), eventually_ge_atTop (2*(1+q)),
      eventually_ge_atTop (-(2*log l)/δ), tendsto_log_atTop.eventually_ge_atTop (log u/2),
      isLittleO_log_id_atTop.bound (show 0 < δ/4 by positivity)]
      with J hJ hk hq hq' hlow hu hsmall
    have hj := zero_lt_one.trans_le hJ
    simp only [id_eq, Real.norm_of_nonneg hj.le, Real.norm_of_nonneg (log_nonneg hJ)] at hsmall
    exact ⟨hj,hk,hq,by linarith only [hsmall,hq',mul_le_mul_of_nonneg_right hd' hj.le,hj],
      by linarith only [hsmall,(div_le_iff₀ hd).mp hlow],by linarith only [hu]⟩
  filter_upwards [eventually_gt_atTop (0:ℝ), tendsto_log_atTop.eventually hg] with H hH h
  intro m hm hx J U
  obtain ⟨hj,hk,hq,hq',hlo,hhi⟩ := h
  have hs := log_le_log hl hx.1
  have ht := log_le_log (hl.trans_le hx.1) hx.2
  rw [log_div (by positivity) hH.ne', log_mul hm.ne' (by positivity), log_pow,
    Nat.cast_ofNat] at hs ht
  have hlow : (1-δ)*log H ≤ log m := by linarith only [hs,hlo]
  have hhalf : log H/2 ≤ log m := by
    linarith only [hlow,mul_le_mul_of_nonneg_right hd' hj.le]
  have hlog := log_le_log (exp_pos (-q)) (by linarith only [hhalf,hq] : exp (-q) ≤ log m)
  rw [log_exp] at hlog
  exact ⟨hj,by unfold U; linarith only [hhalf,hk],hhalf,hlow,
    by unfold U J; linarith only [ht,hhi],hq',by unfold U; linarith only [hlog]⟩

private theorem edge_ratio {J U K M t w : ℝ}
    (hj : 0 < J) (hhalf : J/2 ≤ U) (ht : 0 ≤ t) (ht' : t ≤ M)
    (hw : 0 ≤ w) (hw' : w ≤ K) (hsmall : 2*(M+2*K)/J ≤ 1) :
    let R := (1+t/J)/(1-w/U)
    1 ≤ R ∧ R ≤ 2 ∧ R ≤ 1+2*(M+2*K)/J ∧ R*(U-w) = (1+t/J)*U := by
  intro R
  have hU := (half_pos hj).trans_le hhalf
  have hsum : t/J + w/U ≤ 2*(M+2*K)/J / 2 := by
    have hd : w/U ≤ 2*K/J := by
      apply (div_le_div_iff₀ hU hj).mpr
      linarith only [mul_le_mul_of_nonneg_right hw' hj.le,
        mul_le_mul_of_nonneg_left hhalf (hw.trans hw')]
    refine (add_le_add (div_le_div_of_nonneg_right ht' hj.le) hd).trans_eq ?_
    ring
  have hp := div_nonneg ht hj.le
  have hden : 1/2 ≤ 1-w/U := by linarith only [hsum,hsmall,hp]
  have hd := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) hden
  have hc : 0 ≤ 2*(M+2*K)/J := by linarith only [hp,hsum,div_nonneg hw hU.le]
  have hr : R ≤ 1+2*(M+2*K)/J := by
    apply (div_le_iff₀ hd).mpr
    linarith only [hsum,mul_le_mul_of_nonneg_left hden hc]
  refine ⟨(one_le_div hd).mpr (by linarith only [hp,div_nonneg hw hU.le]),
    hr.trans (by linarith only [hsmall]),hr,?_⟩
  rw [show U-w = (1-w/U)*U by rw [sub_mul,one_mul,div_mul_cancel₀ _ hU.ne'],
    ← mul_assoc]
  exact congrArg (· * U) (div_mul_cancel₀ _ hd.ne')

private theorem edge_compare {J U q M ρ δ t R w : ℝ}
    (hj : 0 < J) (hhalf : J/2 ≤ U) (hlow : (1-δ)*J ≤ U) (hpos : 0 ≤ log U + q)
    (hd : 0 < δ) (hd' : δ ≤ 1/2) (hρ : δ*(M+3) ≤ ρ)
    (ht : 0 ≤ t) (ht' : t ≤ M) (hr : 1 ≤ R) (hr' : R ≤ 1+δ)
    (heq : R*(U-w) = (1+t/J)*U) :
    U + log J + 1 + q + t - ρ ≤ R*(U + log U + 1 + q - log R - w) := by
  have hU := (half_pos hj).trans_le hhalf
  have hjlog : log J - log U ≤ 2*δ := by
    have h := log_le_sub_one_of_pos (div_pos hj hU)
    rw [log_div hj.ne' hU.ne'] at h
    apply h.trans
    rw [sub_le_iff_le_add, div_le_iff₀ hU]
    linarith only [hlow,mul_le_mul_of_nonneg_left hhalf hd.le]
  have hrlog : log R ≤ δ := by
    linarith only [hr',log_le_sub_one_of_pos (zero_lt_one.trans_le hr)]
  have hrmul := le_mul_of_one_le_left
    (by linarith only [hpos,hrlog,hd'] : 0 ≤ log U + 1 + q - log R) hr
  have htlow : t*(1-δ) ≤ t/J*U := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hj]
    linarith only [mul_le_mul_of_nonneg_left hlow ht]
  linarith only [heq,hjlog,hrlog,hrmul,htlow,hρ,mul_le_mul_of_nonneg_left ht' hd.le]

theorem edge_scale {l u K η q ρ : ℝ} (hl : 0 < l) (hu : 0 < u) (hk : 0 ≤ K)
    (he : 0 < η) (hp : 0 < ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ H : ℝ in atTop, ∀ m w : ℝ, 0 < m →
      m*(log H)^2/H ∈ Set.Icc l u → w ∈ Set.Icc 0 K →
      let J := log H
      let U := log m
      let ξ := m*J^2/H
      let R := (1 + η*ξ/J)/(1-w/U)
      let B := U + log U + 1 + q - log R
      0 < J ∧ K < U ∧ 1 ≤ R ∧ R ≤ 2 ∧ R ≤ 1+C/J ∧ B ≤ 2*J ∧
        U + log J + 1 + q + η*ξ - ρ ≤ R*(B-w) := by
  let M := η*u
  let C := 2*(M+2*K)
  let δ := min (1/2) (ρ/(M+3))
  have hm₀ : 0 < M := mul_pos he hu
  have hc : 0 < C := by unfold C; positivity
  have hd : 0 < δ := by unfold δ; positivity
  have hd' : δ ≤ 1/2 := min_le_left _ _
  have hρ : δ*(M+3) ≤ ρ := (le_div_iff₀ (by positivity : 0 < M+3)).mp (min_le_right _ _)
  refine ⟨C,hc,?_⟩
  filter_upwards [edge_window (u := u) hl hd hd' K q,
    tendsto_log_atTop.eventually_ge_atTop (C/δ)] with H h hlarge
  intro m w hm hx hw J U ξ R B
  obtain ⟨hj,hk',hhalf,hlow,hupper,hq,hpos⟩ := h m hm hx
  have hsmall : C/J ≤ δ := (div_le_iff₀ hj).mpr
    (by rw [mul_comm]; exact (div_le_iff₀ hd).mp hlarge)
  have ht : 0 ≤ η*ξ := mul_nonneg he.le (hl.le.trans hx.1)
  have ht' : η*ξ ≤ M := mul_le_mul_of_nonneg_left hx.2 he.le
  obtain ⟨hr,hr₂,hr',heq⟩ := edge_ratio hj hhalf ht ht' hw.1 hw.2
    (hsmall.trans (by linarith only [hd']))
  refine ⟨hj,hk',hr,hr₂,hr',?_,edge_compare hj hhalf hlow hpos hd hd' hρ ht ht' hr
    (hr'.trans (add_le_add le_rfl hsmall)) heq⟩
  have hlog := log_le_log ((half_pos hj).trans_le hhalf) hupper
  change U + log U + 1 + q - log R ≤ 2*J
  change log U ≤ log J at hlog
  change U ≤ J at hupper
  change log J + 1 + q ≤ J at hq
  linarith only [hupper,hlog,hq,log_nonneg (show 1 ≤ R from hr)]

end ShellAnalysis.V08
