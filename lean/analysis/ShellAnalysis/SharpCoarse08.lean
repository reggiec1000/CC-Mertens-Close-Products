import ShellAnalysis.SharpLevels08
import ShellAnalysis.PaperV07

/-!
# Paper 1, §§5 and 8.1. Coarse bounds at the scaled shift

Use the capped gain min(2V,cξ) at all real levels. The starting height
is the only restriction on T needed for these two bounds.
-/
noncomputable section
namespace ShellAnalysis.V08
open Real Set Filter MeasureTheory V07

def CoarseBlock (c D Y T : ℝ) : Prop :=
  let H := log T
  let m₀ := ⌈H^(1/3 : ℝ)⌉₊
  let n := ⌊2*H/log H⌋₊ - m₀
  let B := fun m : ℝ => m*(log m + max (log (Y/H)) 0 + 3)
  (∀ t ∈ Icc T (2*T), zetaLog (1/2+1/Y) t ≤ B ((m₀:ℝ)+n)) ∧
    ∀ m : ℝ, H^(1/3:ℝ) ≤ m → m ≤ 2*H/log H →
      (volume.restrict (Icc T (2*T))).real {t | B m < zetaLog (1/2+1/Y) t} ≤
        T * exp (-cappedRate c D H m)

private theorem coarse_formula {C K t₀ b : ℝ} (hc : 0 < C) (hk : 0 < K)
    (hf : FormulaBound C t₀)
    (hm : ∀ a ≥ (1:ℝ), (∑ p ∈ primeCutoff a, 1/(p:ℝ)) ≤ K * (1+log a))
    (hb : 0 < b) :
    ∀ᶠ x : ℝ in atTop, ∀ T : ℝ, 0 < T → (log x)^(1/3:ℝ) ≤ log T →
      FormulaBlock C K t₀ (sharpHeight b x) T := by
  obtain ⟨H₀, hs⟩ := eventually_atTop.mp (eventually_majorant_size C K)
  have ht : Tendsto (fun x : ℝ => (log x)^(1/3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/3)).comp tendsto_log_atTop
  filter_upwards [tendsto_log_atTop.eventually_gt_atTop 0,
    ht.eventually_ge_atTop t₀, ht.eventually_ge_atTop H₀, scaled_height_size hb]
    with x hL h₀ h₁ hY
  intro T hT hH
  have ht₀ : t₀ ≤ T := (h₀.trans hH).trans
    ((log_le_sub_one_of_pos hT).trans (by linarith))
  have hY₁ : 1 ≤ sharpHeight b x := by linarith only [hY.1]
  refine ⟨hc,hk,hf,hm,hT,ht₀,hY₁,?_,hs _ (h₁.trans hH)⟩
  have hJ := log_le_log (rpow_pos_of_pos hL _) hH
  rw [log_rpow hL] at hJ
  linarith only [hJ,hY.2]

theorem coarse_blocks (h : Lemma21) (h2 : LongMoments) {b : ℝ} (hb : 0 < b) :
    ∃ c D : ℝ, 0 < c ∧ ∀ᶠ x : ℝ in atTop, ∀ T : ℝ, 0 < T →
      (log x)^(1/3:ℝ) ≤ log T → CoarseBlock c D (sharpHeight b x) T := by
  obtain ⟨A,ha,hmajor⟩ := exists_majorant
  obtain ⟨C,t₀,hc,hf⟩ := h
  obtain ⟨K,hk,hm⟩ := prime_harmonic
  obtain ⟨c,D,hc',hready⟩ := all_levels_two h2 A (6*C) ha (by positivity)
  obtain ⟨H₀,hblocks⟩ := eventually_atTop.mp hready
  have hx : Tendsto (fun x : ℝ => (log x)^(1/3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/3)).comp tendsto_log_atTop
  refine ⟨c,D,hc',?_⟩
  filter_upwards [coarse_formula hc hk hf hm hb,hx.eventually_ge_atTop H₀] with x hp h₀
  intro T ht hH
  have htop := hp T ht hH
  let H := log T
  let J := log H
  let m₀ := ⌈H^(1/3 : ℝ)⌉₊
  let N := ⌊2*H/J⌋₊
  constructor
  · intro t hmem
    have hn : (N:ℝ) ≤ (m₀ : ℝ) + (N-m₀ : ℕ) := by
      exact_mod_cast (show N ≤ m₀ + (N-m₀) by omega)
    have hn' : 2*H/J - 1 ≤ (m₀ : ℝ) + (N-m₀ : ℕ) := by
      have hf : 2*H/J < (N:ℝ)+1 := Nat.lt_floor_add_one _
      linarith only [hn,hf]
    refine (htop.top hmem).trans ((htop.size.terminal hn').trans ?_)
    exact mul_le_mul_of_nonneg_left (le_add_of_le_of_nonneg
      (le_add_of_nonneg_right (le_max_right _ _)) (by norm_num)) (by positivity)
  · intro m hl hu
    obtain ⟨hβ,hlarge⟩ := htop.prime_large hl hu
    have hhit := hblocks H (h₀.trans hH) m hl hu _ hβ
    rw [show exp H = T from Real.exp_log ht] at hhit
    obtain ⟨μ,hμ,hmaj⟩ := hmajor T ht
    obtain ⟨ι,s,f,u,costs,r,hp,hpiece,hcover,total⟩ := hhit.cover hlarge
    exact tail_union ht _ s f u costs r hp
      (fun i hi => ((hpiece i hi).bounds ha ht hmaj).1)
      (fun i hi => ((hpiece i hi).bounds ha ht hmaj).2) hcover total

end ShellAnalysis.V08
