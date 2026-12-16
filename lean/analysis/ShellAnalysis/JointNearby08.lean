import ShellAnalysis.JointAbsorb08
import ShellAnalysis.JointCancel08
import ShellAnalysis.JointDivisor08
import ShellAnalysis.JointRange08

/-! # Paper 1, §6.2. From §6.1 to the unequal-product estimate

The second product after cancellation is large enough to supply a
divisor in (Q/P,Q]. Use the residue bound for each signed difference.
The strict gap between σ and η absorbs every fixed exponential loss. -/
noncomputable section
namespace ShellAnalysis.V08
open Real Filter Finset V07

theorem joint_sizes (C : ℝ) :
    ∀ᶠ H : ℝ in atTop, ∀ m : ℕ, ⌈H^(1/3:ℝ)⌉₊ ≤ m → m < ⌊2*H/log H⌋₊ →
      1 < H ∧ 2 ≤ log H ∧ 1 < (m:ℝ) ∧ (m:ℝ) ≤ H ∧
      ∀ R : ℝ, |R-m| ≤ C*m/log H → R ≤ 2*m := by
  filter_upwards [eventually_gt_atTop (1:ℝ), tendsto_log_atTop.eventually_ge_atTop 2,
    tendsto_log_atTop.eventually_ge_atTop C,
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).eventually_gt_atTop 1]
    with H hh hj hC hlow
  intro m hm hm'
  have hh₀ := zero_lt_one.trans hh
  have hj₀ := log_pos hh
  have hm₀ := hlow.trans_le ((Nat.le_ceil _).trans (Nat.cast_le.mpr hm))
  have hm₁ : (m:ℝ) ≤ 2*H/log H := (Nat.cast_le.mpr hm'.le).trans (Nat.floor_le (by positivity))
  refine ⟨hh,hj,hm₀,hm₁.trans ((div_le_iff₀ hj₀).mpr ?_),?_⟩
  · simpa only [mul_comm H] using mul_le_mul_of_nonneg_right hj hh₀.le
  · intro R hr
    have hle : C*m/log H ≤ m := (div_le_iff₀ hj₀).mpr
      ((mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg m)).trans_eq (mul_comm _ _))
    linarith only [(abs_le.mp hr).2,hle]

private theorem pool_bounds {K H m : ℝ} (p : ℕ) (hp : p ∈ edgePool K H m) :
    Nat.Prime p ∧ exp ((H/m)*(1-K/log m)) ≤ (p:ℝ) ∧ (p:ℝ) ≤ exp (H/m) := by
  obtain ⟨ha,hb⟩ := mem_filter.mp hp
  exact ⟨(mem_primeCutoff.mp ha).1,hb,(mem_primeCutoff.mp ha).2⟩

private theorem pool_divisor {K H m θ : ℝ} {k y : ℕ}
    (hh : 0 < H) (hm : 0 < m) (ht : 0 < θ)
    (hk : θ*H ≤ (k:ℝ)*((H/m)*(1-K/log m)))
    (hy : y ∈ bandProducts (edgePool K H m) k) :
    ∃ d ∈ jointDivisors (edgePool K H m) (exp (H/m)) (exp (θ*H)), d ∣ y := by
  refine joint_divisor (one_lt_exp_iff.mpr (by positivity)) (one_le_exp_iff.mpr (by positivity))
    (fun p hp => ⟨(pool_bounds p hp).1,(pool_bounds p hp).2.2⟩) hy ?_
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
  refine (exp_le_exp.mpr hk).trans ?_
  rw [exp_natCast_mul, Nat.cast_prod]
  have hprod := prod_le_prod₀ (s := univ) (fun (_ : Fin k) _ =>
    (exp_pos ((H/m)*(1-K/log m))).le) fun i _ =>
      (pool_bounds _ (Fintype.mem_piFinset.mp hp i)).2.1
  simpa only [prod_const,card_univ,Fintype.card_fin] using hprod

/-- Only the residue bound at the given excess and enlarged order window is used. -/
theorem joint_nearby_at {K l u η C M : ℝ}
    (hk : 0 < K) (hl : 0 < l) (hlu : l ≤ u) (he : 0 < η) (he' : η < 66/107)
    (hc : 0 < C) (hM : 0 < M)
    (hres : ∃ θ σ : ℝ, η < σ ∧ σ < θ ∧ θ < 66/107 ∧ ∀ᶠ H : ℝ in atTop,
      ∀ m : ℕ, ⌈H^(1/3:ℝ)⌉₊ ≤ m → m < ⌊2*H/log H⌋₊ →
        (m:ℝ)*(log H)^2/H ∈ Set.Icc l u →
        ∀ k : ℕ, |(k:ℝ) - m| ≤ (C+2*u)*m/log H →
          ∀ t ∈ signedOffsets (exp (η*m*log H)),
            jointResidue (edgePool K H m)
              (jointDivisors (edgePool K H m) (exp (H/m)) (exp (θ*H))) k t ≤
              (1/log H)^k * exp (-(σ*m*log H))) :
    ∀ᶠ H : ℝ in atTop, ∀ m : ℕ, ⌈H^(1/3:ℝ)⌉₊ ≤ m → m < ⌊2*H/log H⌋₊ →
      (m:ℝ)*(log H)^2/H ∈ Set.Icc l u → ∀ r : ℕ, |(r:ℝ)-m| ≤ C*m/log H →
        nearbyWeight (edgePool K H m) r (exp (η*m*log H)) ≤ (1/(M*log H))^r := by
  have hu := hl.trans_le hlu
  obtain ⟨θ,σ,hs,hs',ht,hres'⟩ := hres
  filter_upwards [hres', joint_sizes C, joint_reduced_range hk hu he he' hc ht,
    joint_absorb (K := K) hs hM] with H h Hs hred habs
  intro m hm hm' hξ r hr
  obtain ⟨hh,hj,hmp,hmH,hR⟩ := Hs m hm hm'
  have hm₀ := zero_lt_one.trans hmp
  have hh₀ := zero_lt_one.trans hh
  have hj₀ := log_pos hh
  have hlow : H^(1/3:ℝ) ≤ (m:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hm)
  refine le_trans (joint_cancel _ r hk (log_pos hmp) (by positivity) (a := H/m)
      (L := 2*exp (η*m*log H)*exp (-(σ*m*log H))) pool_bounds ?_)
    (habs m r hlow hmH (hR r hr))
  intro c hcan
  obtain ⟨hclose,hsize⟩ := hred m r hlow hξ.2 hr c hcan
  have ht₀ := he.trans (hs.trans hs')
  refine coprime_residue _ (jointDivisors (edgePool K H m) (exp (H/m)) (exp (θ*H)))
    (r-c) (by positivity) (exp_pos _).le
    (fun _ hy => pool_divisor hh₀ hm₀ ht₀ hsize hy) ?_
  intro t ht'
  have hpow : (1/log H)^(r-c) ≤ 1 :=
    pow_le_one₀ (by positivity) ((div_le_one hj₀).mpr (by linarith))
  exact (h m hm hm' hξ (r-c) hclose t ht').trans
    (mul_le_of_le_one_left (exp_pos _).le hpow)

/-- Every fixed M is allowed, independently of the chosen moment orders. -/
theorem joint_nearby (hres : ResidueEstimate) {K l u η C M : ℝ}
    (hk : 0 < K) (hl : 0 < l) (hlu : l ≤ u) (he : 0 < η) (he' : η < 66/107)
    (hc : 0 < C) (hM : 0 < M) :
    ∀ᶠ H : ℝ in atTop, ∀ m : ℕ, ⌈H^(1/3:ℝ)⌉₊ ≤ m → m < ⌊2*H/log H⌋₊ →
      (m:ℝ)*(log H)^2/H ∈ Set.Icc l u → ∀ r : ℕ, |(r:ℝ)-m| ≤ C*m/log H →
        nearbyWeight (edgePool K H m) r (exp (η*m*log H)) ≤ (1/(M*log H))^r :=
  joint_nearby_at hk hl hlu he he' hc hM
    (hres K l u η (C+2*u) hk hl hlu he he' (by have := hl.trans_le hlu; positivity))

end ShellAnalysis.V08
