import ShellAnalysis.Paper2Section33

/-! # Paper 2 §3.4 and Theorem 1

The family from §3.3 is large enough that neither the large-gcd pairs
nor the remaining congruences can supply half the required collisions.
The product-set estimate follows from the external Bourgain input alone.
-/
noncomputable section
namespace ShellAnalysis.Paper2
open Finset Real Filter

/-- Apply the two strict collision margins to the actual family grow D n. -/
theorem GrownSets.impossible {B : Finset ℕ} {N σ K l δ : ℝ} {n q₀ q : ℕ}
    {u : (ZMod q)ˣ} {F D : Finset (ZMod q)} (w : GrownSets B N σ K l δ n q₀ q u F D)
    (hn : 1 < N) (hl : 0 < l) (hd : 2 ≤ N^δ)
    (ha : 3*δ < σ/2) (hb : 6*δ < σ*l/4) : False := by
  let _ : NeZero q := ⟨w.modulus_pos.ne'⟩
  let M := N^(1+δ)
  let G := N^(σ/4)
  let T := grow D n
  have hn0 := zero_lt_one.trans hn
  have hm : 0 ≤ M := (rpow_pos_of_pos hn0 _).le
  have hg : 0 < G := rpow_pos_of_pos hn0 _
  have hf : 0 < (F.card:ℝ) := (rpow_pos_of_pos hn0 _).trans_le w.lower
  have ht : 0 < (T.card:ℝ) := (rpow_pos_of_pos hn0 _).trans_le (w.threshold.trans w.reached)
  have hs : 0 ≤ gcdSum B l q₀ :=
    sum_nonneg fun _ _ => rpow_nonneg (Nat.cast_nonneg _) _
  obtain ⟨hsmall,hlarge⟩ := collision_margins hn hd ha hb hm hs le_rfl w.moment
    w.lower (w.threshold.trans w.reached)
  have hc := collision_from_lifts F T B w.divides w.base_pos u w.lift hm hg w.small hl.le
  change (T.card:ℝ) * F.card^4 ≤
    M * ((T.card:ℝ) * F.card * (gcdSum B l q₀ / G^l) + (F.card:ℝ)^4 * G) at hc
  change 2*M*G < (T.card:ℝ) at hsmall
  change 2*M*(gcdSum B l q₀ / G^l) < (F.card:ℝ)^3 at hlarge
  have h₁ := mul_lt_mul_of_pos_left hsmall (pow_pos hf 4)
  have h₂ := mul_lt_mul_of_pos_left hlarge (mul_pos ht hf)
  linarith only [hc,h₁,h₂]

/-- Theorem 1, for the full parameter range. The choice ρ = η suffices.
Both exponents and the size threshold precede the choice of B and C. -/
theorem product_sets (hBourgain : Bourgain) {σ K β : ℝ}
    (hs : 0 < σ) (hs' : σ < 1) (hk : 1+σ < K) (hb : 0 < β) :
    ∃ η ρ : ℝ, 0 < η ∧ 0 < ρ ∧ ∀ᶠ N : ℝ in atTop,
      ∀ B C : Finset ℕ, (B.card:ℝ) = N →
      (∀ x ∈ B, N^(1+σ) ≤ (x:ℝ) ∧ (x:ℝ) ≤ N^K) →
      N^σ ≤ (C.card:ℝ) → (∀ x ∈ C, 1 ≤ x ∧ (x:ℝ) ≤ N^K) →
      (∀ d : ℕ, 1 ≤ d → (d:ℝ) ≤ N^K →
        ((B.filter fun b => d ∣ b).card:ℝ) ≤ N^(1+η) * (d:ℝ)^(-β)) →
      V07.energy (products B C) ≤ (N*C.card)^3 * N^(-ρ) := by
  have hK : 0 < K := by linarith
  let l := min β (σ/(2*K))
  have hl : 0 < l := by unfold l; positivity
  let δ := min (σ/16) (σ*l/32)
  have hd : 0 < δ := by unfold δ; positivity
  have ha : 3*δ < σ/2 := by linarith only [hs,show δ ≤ σ/16 from min_le_left _ _]
  have hc : 6*δ < σ*l/4 := by
    linarith only [mul_pos hs hl,show δ ≤ σ*l/32 from min_le_right _ _]
  obtain ⟨n,hgrow⟩ := high_energy_growth hBourgain hs hs' hk hb
  obtain ⟨η,hη,hN⟩ := hgrow δ hd
  refine ⟨η,η,hη,hη,?_⟩
  filter_upwards [hN,eventually_gt_atTop (1:ℝ),
    (tendsto_rpow_atTop hd).eventually_ge_atTop 2] with N h hn h2
  intro B C hbn hB hH hC hm
  by_contra! hbad
  obtain ⟨q₀,q,u,F,D,w⟩ := h B C hbn hB hH hC hm hbad.le
  exact w.impossible hn hl h2 ha hc

/-- Discharge the case actually used for the Mertens application. -/
theorem product_estimate (hBourgain : Bourgain) : ProductEstimate := by
  unfold ProductEstimate
  rw [neg_div]
  exact product_sets hBourgain (σ := 1/8) (K := 8) (β := 1/3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end ShellAnalysis.Paper2
