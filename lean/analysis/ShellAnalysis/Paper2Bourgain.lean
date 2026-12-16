import ShellAnalysis.Paper2Reduction
import ShellAnalysis.Paper2Iteration

/-! # Paper 2 §3.3. The external theorem and the depth of expansion

Bourgain, C. R. Math. 344 (2007), Theorem 1, p. 350,
https://doi.org/10.1016/j.crma.2007.01.019. This is an explicit
hypothesis, not an additional Lean axiom. The threshold and both
exponents precede the arbitrary modulus. The set may contain nonunits.
-/
noncomputable section
namespace ShellAnalysis.Paper2
open Finset Filter Real
open scoped Pointwise

/-- Lemma 2.3, stated using the quotient ring maps and the pointwise
sum and product of two finite sets. -/
def Bourgain : Prop :=
  ∀ δ₁ δ₂ : ℝ, 0 < δ₁ → 0 < δ₂ →
  ∃ ε γ : ℝ, 0 < ε ∧ 0 < γ ∧ ∀ᶠ q : ℕ in atTop, ∀ T : Finset (ZMod q),
    (T.card:ℝ) < (q:ℝ)^(1-δ₁) →
    (∀ z : ℕ, ∀ hz : z ∣ q, (q:ℝ)^ε < z →
      (z:ℝ)^δ₂ < (T.image (ZMod.castHom hz (ZMod z))).card) →
    (q:ℝ)^γ * T.card < ((T+T).card:ℝ) + (T*T).card

/-- Fix n and the projection cutoff before choosing the tolerance for
§3.2. The number n works for every starting family with the stated
projections and every sufficiently large modulus. -/
theorem growth_plan (hB : Bourgain) {δ₁ δ₂ : ℝ} (h₁ : 0 < δ₁) (h₂ : 0 < δ₂) :
    ∃ n : ℕ, ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ N : ℝ in atTop, ∀ q : ℕ, N ≤ (q:ℝ) →
      ∀ D : Finset (ZMod q), D.Nonempty →
        (∀ z : ℕ, z ∣ q → (q:ℝ)^ε < z → (z:ℝ)^δ₂ < (projection z D).card) →
        (q:ℝ)^(1-δ₁) ≤ ((grow D n).card:ℝ) := by
  obtain ⟨ε,γ,he,hg,hq⟩ := hB δ₁ δ₂ h₁ h₂
  obtain ⟨n,hn⟩ := iteration_count hg
  obtain ⟨q₀,hlarge⟩ := eventually_atTop.mp hq
  obtain ⟨X,hdepth⟩ := eventually_atTop.mp hn
  refine ⟨n,ε,he,?_⟩
  filter_upwards [eventually_ge_atTop (q₀:ℝ),eventually_ge_atTop X,
      eventually_ge_atTop (1:ℝ)] with N h₀ hx hN
  intro q hqN D hd hp
  have hq' := hlarge q (Nat.cast_le.mp (h₀.trans hqN))
  have hQ := hN.trans hqN
  let _ : NeZero q := ⟨(Nat.cast_pos.mp (zero_lt_one.trans_le hQ)).ne'⟩
  have hstep := expansion_of_projections D δ₁ δ₂ ε γ hp (by
    intro T ht hproj
    apply hq' T ht
    intro z hz hz'
    rw [← projection_card hz]
    exact hproj z hz hz')
  have hsize : (q:ℝ)^(1-δ₁) ≤ (q:ℝ) := by
    exact (rpow_le_rpow_of_exponent_le hQ (sub_le_self _ h₁.le)).trans_eq (rpow_one _)
  have hpow := hsize.trans (hdepth q (hx.trans hqN))
  exact (grow_lower hd (by positivity) hstep n).elim id (hpow.trans ·)

end ShellAnalysis.Paper2
