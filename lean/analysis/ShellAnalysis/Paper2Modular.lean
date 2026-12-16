import ShellAnalysis.Paper2Dilations
import ShellAnalysis.Paper2Collision

/-!
# Paper 2, the finite contradiction in §§3.2–3.4

Given the overlap, expansion and size hypotheses, grow the multiplier set
and use the gcd moment over the original integer set. Neither the
construction of these data nor the asymptotic margins are assumed to
follow automatically from the size of the product energy.
-/
noncomputable section
namespace ShellAnalysis.Paper2
open Finset

/-- The two strict inequalities make the two collision contributions
each smaller than half the lower bound. -/
theorem modular_obstruction {q q₀ : ℕ} [NeZero q] (hq : q ∣ q₀) (hq₀ : 0 < q₀)
    (u : (ZMod q)ˣ) (B : Finset ℕ) (E F D : Finset (ZMod q)) (n : ℕ)
    {K L b U G l : ℝ} (hK : 1 ≤ K) (hL : 1 ≤ L) (hb : 0 ≤ b)
    (hu : 0 < U) (hU : U ≤ b^n) (hG : 0 < G) (hl : 0 ≤ l)
    (hf : F.Nonempty) (hF : F ⊆ E) (hD : D.Nonempty)
    (hlift : F ⊆ B.image (fun a : ℕ => (a:ZMod q) * u))
    (htr : ((tripleDifference E).card:ℝ) ≤ L * E.card)
    (hover : ∀ d ∈ D, (E ∩ E.image (d * ·)).Nonempty ∧
      ((image₂ (· + ·) E E).card:ℝ) * (image₂ (· - ·) E E).card ≤
        K * E.card * (E ∩ E.image (d * ·)).card)
    (hexp : Expansion D b U)
    (hsmall : 2 * (dilationCost K L n * E.card) * G < U)
    (hlarge : 2 * (dilationCost K L n * E.card) *
      ((∑ p ∈ B ×ˢ B, (Nat.gcd q₀ ((p.1-p.2)+(p.2-p.1)):ℝ)^l) / G^l) <
        (F.card:ℝ)^3) : False := by
  have hinit : ∀ d ∈ D, dilationSize E d ≤ K * E.card :=
    fun d hd => initial_dilation (hover d hd).1 (hover d hd).2
  obtain ⟨T,_,ht,hbound⟩ := grown_dilations n (hf.mono hF) hF hD hK hL hb hU htr hinit hexp
  have hm : 0 ≤ dilationCost K L n * E.card :=
    mul_nonneg (zero_le_one.trans (cost_ge_one hK hL n)) (by positivity)
  have hc := collision_from_lifts F T B hq hq₀ u hlift hm hG hbound hl
  have hfp : 0 < (F.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hf)
  have htp : 0 < (T.card:ℝ) := hu.trans_le ht
  have h₁ := mul_lt_mul_of_pos_left (hsmall.trans_le ht) (pow_pos hfp 4)
  have h₂ := mul_lt_mul_of_pos_left hlarge (mul_pos htp hfp)
  linarith only [hc,h₁,h₂]

open Real

/-- The projection used in Bourgain's hypothesis. For z ∣ q, reduction
of the canonical representative agrees with reduction of any lift. -/
def projection {q : ℕ} (z : ℕ) (T : Finset (ZMod q)) : Finset ℕ :=
  T.image fun t => t.val % z

/-- It suffices to check the projections once, before growing D. The
large-modulus sum-product theorem itself is the hypothesis hB. -/
theorem expansion_of_projections {q : ℕ} (D : Finset (ZMod q))
    (δ₁ δ₂ ε γ : ℝ)
    (hp : ∀ z : ℕ, z ∣ q → (q:ℝ)^ε < z → (z:ℝ)^δ₂ < (projection z D).card)
    (hB : ∀ T : Finset (ZMod q), (T.card:ℝ) < (q:ℝ)^(1-δ₁) →
      (∀ z : ℕ, z ∣ q → (q:ℝ)^ε < z → (z:ℝ)^δ₂ < (projection z T).card) →
      (q:ℝ)^γ * T.card < ((image₂ (· + ·) T T).card:ℝ) + (image₂ (· * ·) T T).card) :
    Expansion D ((q:ℝ)^γ/2) ((q:ℝ)^(1-δ₁)) := by
  intro T hDT hT
  rw [mul_div_cancel₀ _ (two_ne_zero : (2:ℝ) ≠ 0)]
  apply le_of_lt (hB T hT ?_)
  intro z hz he
  exact (hp z hz he).trans_le (Nat.cast_le.mpr
    (card_le_card (image_mono (fun t : ZMod q => t.val % z) hDT)))

/-- The strict margins in §3.4, replacing each o(1) by a common δ.
M bounds the grown sumsets, S is the gcd moment before division by G^l,
f is the size of F, U the target number of multipliers, and G = N^(σ/4).
For fixed σ,l > 0 one can take δ = min (σ/16) (σ*l/32). -/
theorem collision_margins {N σ l δ M S f U : ℝ}
    (hN : 1 < N) (hδ : 2 ≤ N^δ) (ha : 3*δ < σ/2) (hb : 6*δ < σ*l/4)
    (hm : 0 ≤ M) (hs : 0 ≤ S)
    (hM : M ≤ N^(1+δ)) (hS : S ≤ N^(2+δ)) (hf : N^(1-δ) ≤ f)
    (hu : N^(1+3*σ/4-δ) ≤ U) :
    2*M*N^(σ/4) < U ∧ 2*M*(S / (N^(σ/4))^l) < f^3 := by
  have h0 := zero_lt_one.trans hN
  have hm' := mul_le_mul hδ hM hm (by positivity)
  constructor
  · refine (mul_le_mul_of_nonneg_right hm' (by positivity : 0 ≤ N^(σ/4))).trans_lt
      (lt_of_lt_of_le ?_ hu)
    rw [← rpow_add h0, ← rpow_add h0]
    exact rpow_lt_rpow_of_exponent_lt hN (by linarith only [ha])
  · have hr := div_le_div_of_nonneg_right hS (by positivity : 0 ≤ (N^(σ/4))^l)
    refine (mul_le_mul hm' hr (by positivity) (by positivity)).trans_lt
      (lt_of_lt_of_le ?_ (pow_le_pow_left₀ (by positivity) hf 3))
    rw [← rpow_mul h0.le, ← rpow_sub h0, ← rpow_add h0, ← rpow_add h0,
      ← rpow_mul_natCast h0.le]
    apply rpow_lt_rpow_of_exponent_lt hN
    push_cast
    linarith only [hb]

end ShellAnalysis.Paper2
