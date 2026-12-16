import ShellAnalysis.Paper2FactorPairs
import ShellAnalysis.Paper2PhaseArc
import ShellAnalysis.Paper2Kernel
import ShellAnalysis.Paper2PointBilinear
import ShellAnalysis.Paper2PointCombine
import ShellAnalysis.Paper2PointLimit
import ShellAnalysis.Paper2PointMobius

/-! # Paper 2, Theorem 5. Pointwise estimates for multiplicative coefficients

The numerator a may be any integer. The positive denominator q, signed
offset ξ and coefficients are chosen after the size threshold. Both
normalizations hold at once, including when ξ = 0 or q = 1. -/
noncomputable section
namespace ShellAnalysis.Paper2
open Real Filter Topology V08 Finset
open scoped Classical

variable {X P Q E α θ ξ : ℝ} {a : ℤ} {q : ℕ}

theorem point_group (hi : LocalInputs X P α E) (hl : 1+log X ≤ E)
    (hq : 0 < q) (ha : Nat.Coprime a.natAbs q) (ht : θ = (a:ℝ)/q + ξ)
    (hQ : Q = (q:ℝ)*(1+X*|ξ|)) (h₁ : 1 ≤ Q) (hmax : Q ≤ 3*√X)
    (D M : Finset ℕ) (hd : D ⊆ smoothNumbers Q P) (hm : M ⊆ smoothNumbers (X*P/Q) P)
    (f b : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1) (hb : ∀ n, ‖b n‖ ≤ 1) :
    ‖pointBilinear X θ D M f b‖ ≤ 1000*E^5*pointScale X Q α := by
  have hx : 0 < X := by linarith only [hi.1]
  have he : 0 < E := zero_lt_one.trans_le hi.2.2.2.2.1
  have hp := zero_lt_one.trans_le h₁
  let H := 1000*E^6*(max 1 (X/Q^2))^α
  have hH : 0 ≤ H := by unfold H; positivity
  have harc (l : ℝ) : ((M.filter (fun n : ℕ => ∃ j : ℤ, θ*(n:ℝ)-(j:ℝ) ∈
      Set.Icc l (l+1/Q))).card:ℝ) ≤ H := by
    refine le_trans ?_ (phase_arc hi hq ha ht hQ hmax l)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro n hn
    exact mem_filter.mpr ⟨hm (mem_filter.mp hn).1,(mem_filter.mp hn).2⟩
  have hD (d : ℕ) (h : d ∈ D) : 1 ≤ d ∧ (d:ℝ) ≤ Q :=
    ⟨(mem_smoothNumbers.mp (hd h)).1,(mem_smoothNumbers.mp (hd h)).2.1⟩
  have hM (m : ℕ) (h : m ∈ M) : 0 < m := (mem_smoothNumbers.mp (hm h)).1
  exact le_of_sq_le_sq ((point_bilinear_sq hx h₁ D M hD hM hf hb
    (point_kernel h₁ hH M harc)).trans (point_bilinear_budget hi h₁ hmax hl hd hm))
    (by unfold pointScale; positivity)

theorem pointwise_at (hi : LocalInputs X P α E) (hl : 1+log X ≤ E)
    (hq : 0 < q) (ha : Nat.Coprime a.natAbs q) (ht : θ = (a:ℝ)/q + ξ)
    (hQ : Q = (q:ℝ)*(1+X*|ξ|)) (hmax : Q ≤ 3*√X)
    {c : ℕ → ℂ} (hc : ∀ n, ‖c n‖ ≤ 1) (hm : PointMult c) :
    ‖trigPoly (smoothNumbers X P) c θ‖ ≤ 1000000*E^20 * (X^α*Q^(1/2-α)) := by
  have hx : 0 < X := by linarith only [hi.1]
  have he := zero_lt_one.trans_le hi.2.2.2.2.1
  have h₁ : 1 ≤ Q := by
    rw [hQ]
    exact one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr hq)
      (le_add_of_nonneg_right (by positivity))
  have hq₀ := zero_lt_one.trans_le h₁
  rw [← point_scale_eq hx hq₀]
  rcases le_or_gt Q P with hsmall|hbig
  · exact (trigPoly_norm _ hc _).trans (point_small hi h₁ hsmall)
  · have hk : 0 ≤ 1000*E^5*pointScale X Q α := by unfold pointScale; positivity
    exact (point_split hi.1 hi.2.1 hbig hmax θ hc hm hk
      (point_group hi hl hq ha ht hQ h₁ hmax)).trans (point_add_groups hi h₁ hmax hl)

/-- Theorem 5. The same size threshold works for all rational
approximations of the specified quality and all admissible coefficients. -/
theorem pointwise_bound {ι : Type} {L : Filter ι} {X P : ι → ℝ} {k : ℝ}
    (hk : 2 < k) (hx : Tendsto X L atTop) (hp : ∀ᶠ i in L, 0 < P i)
    (h : Tendsto (fun i => log (P i)/log (log (X i))) L (𝓝 k)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in L, ∀ (a : ℤ) (q : ℕ) (ξ : ℝ),
      0 < q → Nat.Coprime a.natAbs q →
      let Q := (q:ℝ)*(1+X i*|ξ|)
      let α := 1-1/k
      Q ≤ 3*√(X i) → ∀ c : ℕ → ℂ, (∀ n, ‖c n‖ ≤ 1) → PointMult c →
        ‖trigPoly (smoothNumbers (X i) (P i)) c ((a:ℝ)/q+ξ)‖ ≤
          X i^(α+ε)*Q^(1/2-α) ∧
        ‖trigPoly (smoothNumbers (X i) (P i)) c ((a:ℝ)/q+ξ)‖ ≤
          (psi (X i) (P i):ℝ)*Q^(-(k-2)/(2*k))*X i^ε := by
  intro ε he
  have hk₁ : 1 < k := by linarith only [hk]
  filter_upwards [point_inputs_limit hk₁ hx hp h he] with i hi
  obtain ⟨E,hE,hlog,hl,hψ⟩ := hi
  intro a q ξ hq ha Q α hmax c hc hm
  have hx₁ : 1 ≤ X i := by linarith only [hE.1]
  have hx₀ := zero_lt_one.trans_le hx₁
  have hq₀ : 0 < Q := by unfold Q; positivity
  exact point_normalize hx₁ hq₀ he (zero_lt_one.trans hk₁) rfl hl hψ
    (pointwise_at hE hlog hq ha (ξ := ξ) rfl rfl hmax hc hm)

end ShellAnalysis.Paper2
