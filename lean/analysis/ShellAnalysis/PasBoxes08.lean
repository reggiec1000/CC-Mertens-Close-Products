import ShellAnalysis.PasInput08
import ShellAnalysis.PasBins08
import ShellAnalysis.PasCount08
import ShellAnalysis.PasSplit08
import ShellAnalysis.PasGeometry08
import ShellAnalysis.PasCoefficients08

/-! # Paper 1, §6.1. Application of the external theorem on all boxes

The box sizes can vary with the four indices, while the cutoff,
shift, and external constants work simultaneously for every box. -/
noncomputable section
namespace ShellAnalysis.V08
open Real Filter Finset V07

theorem pas_boxes (hp : Pascadi) {θ : ℝ} (ht : 1/2 ≤ θ) (ht' : θ < 66/107) :
    ∃ e δ W q : ℝ, 0 < e ∧ 1000*e < 66/107 - θ ∧ 0 < δ ∧ 0 < W ∧ 0 < q ∧
      ∀ᶠ H : ℝ in atTop, ∀ r : ℝ, r ≤ 1/10 → 1 ≤ r*H → 6*r ≤ q →
      ∀ ps D : Finset ℕ, (∀ p ∈ ps, Nat.Prime p) → ∀ i k : ℕ,
        PasRange (bandProducts ps i) (1-θ-10*e) r H →
        PasRange (bandProducts ps k) (2*θ-1+20*e) r H →
        PasRange D θ r H →
        ∀ t : ℤ, t ≠ 0 → |(t:ℝ)| ≤ exp (δ/2*H) →
          shiftError ps D (i+i+k) (e/2*H) t ≤
            (10*H)*(10*H)*(10*H)*(10*H) *
              (((i+i+k).factorial:ℝ)*(W*(2*H)^4 / exp (min (δ/2) (e/4)*H))) := by
  obtain ⟨e₀,he₀,hp'⟩ := hp
  obtain ⟨b,hb,hb'⟩ := pascadi_epsilon ht ht'
  obtain ⟨e,he,hmin⟩ := exists_between (lt_min he₀ hb)
  obtain ⟨he₁,he₂⟩ := lt_min_iff.mp hmin
  obtain ⟨he',_,_⟩ := hb' e he he₂
  obtain ⟨δ,W,hd,hw,hmain⟩ := hp' e he he₁
  obtain ⟨q,hq,hgeo⟩ := pas_geometry ht he he' hd
  refine ⟨e,δ,W,q,he,he',hd,hw,hq,?_⟩
  filter_upwards [hgeo,eventually_ge_atTop (1:ℝ)] with H hg hH
  intro r hr hrH hrq ps D hpr i k ha hc hD t ht₀ hshift
  have hh := zero_lt_one.trans_le hH
  have ha' := pas_count ha hH (by linarith only [he,ht]) hr
  have hc' := pas_count hc hH (by linarith only [he',ht',he]) hr
  have hD' := pas_count hD hH (by linarith only [ht']) hr
  let X := W*(2*H)^4 / exp (min (δ/2) (e/4)*H)
  have hx : 0 ≤ X := by unfold X; positivity
  rw [pas_split]
  refine le_trans (pas_bins _ _ _ _ _ _ _ _ _ (X := ((i+i+k).factorial:ℝ)*X) ?_) ?_
  · intro a h₁ b h₂ c h₃ d h₄
    have h := hg (2^a) (2^b) (2^c) (2^d) (by positivity) (by positivity)
      (by positivity) (by positivity)
      ((pas_endpoint ha hh hrH h₁).trans hrq) ((pas_endpoint ha hh hrH h₂).trans hrq)
      ((pas_endpoint hc hh hrH h₃).trans hrq) ((pas_endpoint hD hh hrH h₄).trans hrq)
    obtain ⟨hm,hn,hl,hd',hx',_,hlog,hcut,hδ,hbox⟩ := h
    have hA := pas_part ha a
    have hB := pas_part ha b
    have hC := pas_part hc c
    have hR := pas_part hD d
    refine pas_coefficients hpr (by positivity) (by positivity) (by positivity)
      hA.1 hB.1 hC.1 hA.2 hB.2 hC.2 hx ?_
    intro α β γ hα hβ hγ
    refine (hmain _ _ _ _ hm hn hl hd' hx' hbox t ht₀ (hshift.trans hδ) _
      (one_le_exp_iff.mpr (by positivity)) hcut _ _ _ _ hA.1 hB.1 hC.1 hR.1
      α β γ hα hβ hγ).trans ?_
    exact mul_le_mul_of_nonneg_left (pas_denominator hh hw hx' hlog hδ) (by positivity)
  · apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact mul_le_mul (mul_le_mul (mul_le_mul ha' ha' (by positivity) (by positivity))
      hc' (by positivity) (by positivity)) hD' (by positivity) (by positivity)

end ShellAnalysis.V08
