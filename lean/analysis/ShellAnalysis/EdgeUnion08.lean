import ShellAnalysis.EdgeMesh08
import ShellAnalysis.EdgeJoint08
import ShellAnalysis.EdgeShort08

/-! # Paper 1, §6.3. From mixed moments to a sharp tail

One fixed mesh works for every large block and every polynomial with
the prescribed variance budget. All losses, including the union over
profiles, are bounded before taking the eventual limit. -/
noncomputable section
namespace ShellAnalysis.V08
open Real Filter MeasureTheory Set

private theorem mesh_union {n : ℕ} {T ρ m rate : ℝ} (ht : 0 < T) (hm : 0 < m)
    (P : Fin n → ℝ → ℂ) (F : ℝ → ℂ) (s : Finset (Fin n → ℝ)) (E : Set ℝ)
    (hn : (s.card:ℝ)+1 ≤ exp (ρ*m))
    (hcover : ∀ t ∈ Icc T (2*T), t ∈ E → ρ*m/2 < ‖F t‖ ∨ (2-ρ)*m ≤ ‖∑ i, P i t‖)
    (hmesh : ∀ (P : Fin n → ℂ) (m : ℝ), 0 < m → (2-ρ)*m ≤ ‖∑ i, P i‖ →
        ∃ c ∈ s, ∀ i, c i*m ≤ ‖P i‖)
    (haway : (volume.restrict (Icc T (2*T))).real {t | ρ*m/2 < ‖F t‖} ≤ T*exp (-rate))
    (hprof : ∀ c ∈ s, (volume.restrict (Icc T (2*T))).real {t | ∀ i, c i*m ≤ ‖P i t‖} ≤
      T*exp (-rate)) :
    (volume.restrict (Icc T (2*T))).real E ≤ T*exp (ρ*m-rate) := by
  let μ := volume.restrict (Icc T (2*T))
  let S := {t | ρ*m/2 < ‖F t‖}
  let A (c : Fin n → ℝ) := {t | ∀ i, c i*m ≤ ‖P i t‖}
  have hsub : E ∩ Icc T (2*T) ⊆ (S ∪ ⋃ c ∈ s, A c) ∩ Icc T (2*T) := by
    rintro t ⟨h,hmem⟩
    refine ⟨?_,hmem⟩
    rcases hcover t hmem h with hf|hp
    · exact Or.inl hf
    · obtain ⟨c,hc,hlarge⟩ := hmesh (fun i => P i t) m hm hp
      exact Or.inr (mem_iUnion₂.mpr ⟨c,hc,hlarge⟩)
  calc
    _ ≤ μ.real (S ∪ ⋃ c ∈ s, A c) := by
      unfold μ
      rw [measureReal_restrict_apply' measurableSet_Icc,measureReal_restrict_apply' measurableSet_Icc]
      exact measureReal_mono hsub (measure_ne_top_of_subset inter_subset_right measure_Icc_lt_top.ne)
    _ ≤ μ.real S + μ.real (⋃ c ∈ s, A c) := measureReal_union_le _ _
    _ ≤ T*exp (-rate) + ∑ _c ∈ s, T*exp (-rate) :=
      add_le_add haway ((measureReal_biUnion_finset_le s A).trans (Finset.sum_le_sum hprof))
    _ = ((s.card:ℝ)+1) * (T*exp (-rate)) := by rw [Finset.sum_const,nsmul_eq_mul]; ring
    _ ≤ exp (ρ*m) * (T*exp (-rate)) := mul_le_mul_of_nonneg_right hn (by positivity)
    _ = _ := by rw [mul_left_comm, ← exp_add,sub_eq_add_neg]

theorem sharp_tail_union (n : ℕ) {l u K η v ρ : ℝ} (hl : 0 < l) (hu : 0 < u) (hk : 0 ≤ K)
    (he : 0 < η) (hv : 0 < v) (hp : 0 < ρ) (hp' : ρ ≤ 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ H : ℝ in atTop, ∀ T m : ℝ, 0 < T → log T = H →
      H^(1/3:ℝ) ≤ m → m ≤ 2*H/log H → m*(log H)^2/H ∈ Icc l u →
      ∀ (w D : Fin n → ℝ) (P : Fin n → ℝ → ℂ) (F : ℝ → ℂ) (E : Set ℝ),
      (∀ i, w i ∈ Icc 0 K) → (∀ i, 0 < D i) →
      (∑ i, exp (-w i)*D i) ≤ exp ρ*v →
      (∀ i, Continuous (P i)) → JointMoment T m η C ρ w D P →
      (volume.restrict (Icc T (2*T))).real {t | ρ*m/2 < ‖F t‖} ≤ T*exp (-edgeRate v η 0 H m) →
      (∀ t ∈ Icc T (2*T), t ∈ E → ρ*m/2 < ‖F t‖ ∨ (2-ρ)*m ≤ ‖∑ i, P i t‖) →
      (volume.restrict (Icc T (2*T))).real E ≤ T * exp (-edgeRate v η (9*ρ) H m) := by
  obtain ⟨s,hs,hmesh⟩ := edge_mesh n hp (by linarith)
  obtain ⟨C,hC,hprof⟩ := one_profile n hl hu hk he hv hp hp'
  refine ⟨C,hC,?_⟩
  filter_upwards [hprof, edge_loss n s.card hp, eventually_gt_atTop (0:ℝ)] with H h hN hh
  intro T m ht heq hlo hhi hξ w D P F E hw hD hvar hcont hjoint haway hcover
  have hm := (rpow_pos_of_pos hh _).trans_le hlo
  have hrate : -edgeRate v η 0 H m ≤ -edgeRate v η (8*ρ) H m := by
    unfold edgeRate
    linarith only [mul_pos hp hm]
  have heq' : -edgeRate v η (9*ρ) H m = ρ*m - edgeRate v η (8*ρ) H m := by
    unfold edgeRate
    ring
  rw [heq']
  exact mesh_union ht hm P F s E (hN m hlo hhi).2.2 hcover hmesh
    (haway.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hrate) ht.le))
    (fun c hc => h T m ht heq hlo hhi hξ w D c P hw hD hvar hcont hjoint
      (hs c hc).1 (hs c hc).2)

end ShellAnalysis.V08
