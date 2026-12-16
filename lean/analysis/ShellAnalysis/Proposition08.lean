import ShellAnalysis.Growth08
import ShellAnalysis.Smooth08

/-!
# v0.8 Proposition 3.1 and its use in §4.2

The input is the companion's energy saving on [3/2,3] and the uniform
upper count of smooth integers there. The statement does not use RH.
-/
noncomputable section
namespace ShellAnalysis.V08
open Real Finset ShellAnalysis.V07 Filter

/-- The energy and counting inputs of §3. The exponent ρ is fixed
before the arbitrarily small error in the smooth number count. -/
def SmoothInput : Prop :=
  ∃ ρ : ℝ, 0 < ρ ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop, ∀ P : ℝ, 1 < P →
    3/2 ≤ log P / log (log X) → log P / log (log X) ≤ 3 → SmoothAt ρ ε X P

/-- The character estimate and the entire cancellation sum, with a
single θ and a common threshold for every allowed band and subset. -/
theorem uniform_critical (hs : SmoothInput) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1/4 ∧ ∀ᶠ H : ℝ in atTop,
      let J := log H
      ∀ a : ℝ, 0 < a → |J/a - 1/2| ≤ 1/10 → ∀ ps : Finset ℕ,
      (∀ p ∈ ps, Nat.Prime p ∧ exp (a*(1-4/J)) ≤ (p:ℝ) ∧ (p:ℝ) ≤ exp a) →
      ∀ E : ℝ, 0 ≤ E → E ≤ criticalLambda θ * (J/a) * H →
      let v := ⌊H/(4*a)⌋₊
      let X := (exp a)^v
      let r := ⌊(H+E)/a⌋₊
      let I := (range (r+1)).filter fun c : ℕ => (c : ℝ) * (a * (1 - 4/J)) ≤ E
      let D := bandProducts ps ⌊(1-θ)*(v : ℝ)⌋₊
      let ω := ∑ p ∈ ps, 1 / (p : ℝ)
      (∀ u : ℕ, 2*v ≤ u → u ≤ 6*v → bandMoment ps D J u ≤ X ^ (-θ/5)) ∧
      4 * (r.factorial : ℝ) *
        (∑ c ∈ I, (r.choose c : ℝ) * ω^c * exp E * (1/J)^(r-c) * bandMoment ps D J (r-c)) ≤
        4 * (r.factorial : ℝ) * ((ω + 1/J)^r * exp (-(θ/5)*H/8)) := by
  obtain ⟨ρ,hr,hρ⟩ := hs
  let θ := min (ρ/2) (1/4)
  have ht : 0 < θ := by unfold θ; positivity
  have ht' : θ ≤ 1/4 := min_le_right _ _
  have hr' : 2*θ ≤ ρ := by linarith [show θ ≤ ρ/2 from min_le_left _ _]
  let ε := θ/50
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨x₀,hx⟩ := eventually_atTop.mp (hρ ε he)
  refine ⟨θ,ht,ht',?_⟩
  filter_upwards [eventual_critical he x₀, eventually_gt_atTop (0:ℝ)] with H hg hH
  intro J a ha hk ps hp E hE₀ hE
  let v := ⌊H/(4*a)⌋₊
  let X := (exp a)^v
  obtain ⟨hj,haH,hjε,hv,hvH,hX,hk₁,hk₂⟩ := hg a ha hk
  have hps : SmoothAt ρ ε X (exp a) := by
    apply hx X hX (exp a) (one_lt_exp_iff.mpr ha)
    · rwa [log_exp]
    · rwa [log_exp]
  have hJa : J ≤ a := by
    have hl : J/a ≤ 3/5 := by linarith [(abs_le.mp hk).2]
    linarith [(div_le_iff₀ ha).mp hl]
  have hlarge : 6*log 5 ≤ a*ε :=
    (show 6*log 5 ≤ 4000 by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 5)]).trans
      (hjε.trans (mul_le_mul_of_nonneg_right hJa he.le))
  exact critical_of_energy ps ha hj rfl haH ht ht' hk hE₀ hE hp hr' he le_rfl hjε hv
    (energy_of_smooth ha hj rfl hH hvH hlarge hp hps)

/-- Proposition 3.1, including the principal characters. -/
theorem proposition31 (hs : SmoothInput) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1/4 ∧ ∀ᶠ H : ℝ in atTop,
      let J := log H
      ∀ a : ℝ, 0 < a → |J/a - 1/2| ≤ 1/10 → ∀ ps : Finset ℕ,
      (∀ p ∈ ps, Nat.Prime p ∧ exp (a*(1-4/J)) ≤ (p:ℝ) ∧ (p:ℝ) ≤ exp a) →
      let v := ⌊H/(4*a)⌋₊
      let D := bandProducts ps ⌊(1-θ)*(v : ℝ)⌋₊
      ∀ u : ℕ, 2*v ≤ u → u ≤ 6*v → bandMoment ps D J u ≤ ((exp a)^v)^(-θ/5) := by
  obtain ⟨θ,ht,ht',hh⟩ := uniform_critical hs
  refine ⟨θ,ht,ht',?_⟩
  filter_upwards [hh, eventually_gt_atTop (1:ℝ)] with H h hH
  intro J a ha hk ps hp
  have hJ : 0 < J := log_pos hH
  have hh₀ := zero_lt_one.trans hH
  have hdelta := criticalLambda_pos ht
  exact (h a ha hk ps hp 0 le_rfl (by positivity)).1

end ShellAnalysis.V08
