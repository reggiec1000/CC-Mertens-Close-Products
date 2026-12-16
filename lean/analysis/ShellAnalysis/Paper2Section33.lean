import ShellAnalysis.Paper2Bourgain
import ShellAnalysis.Paper2Thresholds
import ShellAnalysis.Paper2Section32

/-! # Paper 2 §3.3. Many multipliers with small sumsets

The exponent δ controls the error in the final bounds. The iteration
depth n is chosen independently of δ. Only then do we select the
precision for §3.2 and hence the energy and divisibility exponent η.
-/
noncomputable section
namespace ShellAnalysis.Paper2
open Finset Real Filter

/-- The expanded family is literally grow D n. Record the original
modulus and unit, since the collision proof still needs the gcd sum
on B and the lift of F. We do not require units in the expanded set. -/
structure GrownSets (B : Finset ℕ) (N σ K l δ : ℝ) (n q₀ q : ℕ)
    (u : (ZMod q)ˣ) (F D : Finset (ZMod q)) : Prop where
  base : q₀ ∈ B
  base_pos : 0 < q₀
  modulus_pos : 0 < q
  divides : q ∣ q₀
  lift : F ⊆ B.image (fun b : ℕ => (b:ZMod q)*u)
  moment : gcdSum B l q₀ ≤ N^(2+δ)
  lower : N^(1-δ) ≤ (F.card:ℝ)
  threshold : N^(1+3*σ/4-δ) ≤ (q:ℝ)^(1-σ/(4*K))
  reached : (q:ℝ)^(1-σ/(4*K)) ≤ ((grow D n).card:ℝ)
  small : ∀ d ∈ grow D n, dilationSize F d ≤ N^(1+δ)

/-- Choose e small enough for the projection test, the size of the
quotient and the cost of iterating the sumset estimate. -/
theorem input_precision {σ l δ ε : ℝ} (hs : 0 < σ) (hl : 0 < l)
    (hd : 0 < δ) (hε : 0 < ε) (n : ℕ) :
    ∃ e : ℝ, 0 < e ∧ e ≤ σ ∧ e ≤ δ ∧ e ≤ ε*(l/2) ∧
      e*((iterationLoss n:ℝ)+1) ≤ δ := by
  let a := (iterationLoss n:ℝ)+1
  have ha : 0 < a := by unfold a; positivity
  let e := min (min σ δ) (min (ε*(l/2)) (δ/a))
  have h₁ : e ≤ min σ δ := min_le_left _ _
  have h₂ : e ≤ min (ε*(l/2)) (δ/a) := min_le_right _ _
  exact ⟨e,by unfold e; positivity,h₁.trans (min_le_left _ _),h₁.trans (min_le_right _ _),
    h₂.trans (min_le_left _ _),(le_div_iff₀ ha).mp (h₂.trans (min_le_right _ _))⟩

/-- The conclusion of §3.3 at any prescribed positive loss. The only
external input is the explicit sum-product theorem for arbitrary moduli. -/
theorem high_energy_growth (hBourgain : Bourgain) {σ K β : ℝ}
    (hs : 0 < σ) (hs' : σ < 1) (hk : 1+σ < K) (hb : 0 < β) :
    ∃ n : ℕ, ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧ ∀ᶠ N : ℝ in atTop,
      ∀ B C : Finset ℕ, (B.card:ℝ) = N →
      (∀ x ∈ B, N^(1+σ) ≤ (x:ℝ) ∧ (x:ℝ) ≤ N^K) →
      N^σ ≤ (C.card:ℝ) → (∀ x ∈ C, 1 ≤ x ∧ (x:ℝ) ≤ N^K) →
      (∀ d : ℕ, 1 ≤ d → (d:ℝ) ≤ N^K →
        ((B.filter fun b => d ∣ b).card:ℝ) ≤ N^(1+η) * (d:ℝ)^(-β)) →
      (N*C.card)^3 * N^(-η) ≤ V07.energy (products B C) →
      ∃ (q₀ q : ℕ) (u : (ZMod q)ˣ) (F D : Finset (ZMod q)),
        GrownSets B N σ K (min β (σ/(2*K))) δ n q₀ q u F D := by
  have hK : 0 < K := by linarith
  let l := min β (σ/(2*K))
  have hl : 0 < l := by unfold l; positivity
  obtain ⟨n,ε,hε,hplan⟩ := growth_plan hBourgain
    (by positivity : 0 < σ/(4*K)) (half_pos hl)
  refine ⟨n,?_⟩
  intro δ hd
  obtain ⟨e,he,hes,hed,heε,hcost⟩ := input_precision hs hl hd hε n
  obtain ⟨η,hη,hsets⟩ := high_energy_sets hs hs' hk hb (add_pos he he)
  refine ⟨η,hη,?_⟩
  filter_upwards [eventually_gt_atTop (1:ℝ),hsets,hplan] with N hn hdata hstep
  intro B C hN hB hH hC hm hE
  obtain ⟨q₀,q,u,E,F,D,w,hq,_,_⟩ := hdata B C hN hB hH hC hm hE
  rw [show (e+e)/2 = e by ring] at w hq
  have hn0 := zero_lt_one.trans hn
  obtain ⟨hnq,ht⟩ := quotient_threshold hn hs hk he hes hed hq
  have hp := strict_projections D hn hnq hl hε heε w.projections
  have reached := hstep q hnq D w.start hp
  refine ⟨q₀,q,u,F,D,w.base,w.base_pos,w.modulus_pos,w.divides,w.lift,?_,?_,ht,reached,?_⟩
  · refine w.moment.trans ?_
    rw [add_comm (2:ℝ), rpow_add hn0, rpow_two]
    exact mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le hn.le hed) (sq_nonneg _)
  · rw [rpow_sub hn0,rpow_one,div_le_iff₀ (by positivity : 0 < N^δ),mul_comm]
    exact w.lower.trans (mul_le_mul_of_nonneg_right
      (rpow_le_rpow_of_exponent_le hn.le hed) (Nat.cast_nonneg _))
  · intro d hD
    have h1 := one_le_rpow hn.le he.le
    have hiter := dilation_iteration (w.nonempty.mono w.subset) h1 h1 w.growth w.small_dilations n
    exact (dilationSize_mono w.subset d).trans
      ((hiter d hD).trans (iteration_cost n hn.le he w.upper hcost))

end ShellAnalysis.Paper2
