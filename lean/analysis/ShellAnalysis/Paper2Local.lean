import ShellAnalysis.Paper2LocalRows
import ShellAnalysis.Paper2LocalPowers

/-! # Paper 2, Theorem 4. Uniform local mean square

The threshold in X is chosen before A, R and the complex coefficients.
The proof uses the smooth counts and divisor bound, including the part
of the range where X/(AR) is below one. -/
noncomputable section
namespace ShellAnalysis.Paper2
open Real Filter Topology V08 Finset

private theorem local_u_bound {X P B E α : ℝ} (h : LocalInputs X P α E)
    (hb : 0 < B) (hb' : B ≤ X) : ((localU B P).card:ℝ) ≤ B^α*E^2 := by
  obtain ⟨_,hp,_,hα,he,hpe,hex,_,hψ,_⟩ := h
  have hp₁ : 1 ≤ P+64 := by linarith only [hp]
  have hp₀ := zero_lt_one.trans_le hp₁
  have he₀ := zero_lt_one.trans_le he
  have hd : (P+64)*B ≤ X^2 := by
    rw [sq]
    exact mul_le_mul (hpe.trans hex) hb' hb.le (le_trans hb.le hb')
  have hm : (P+64)^α ≤ E :=
    (rpow_le_rpow_of_exponent_le hp₁ hα).trans ((rpow_one _).le.trans hpe)
  have hc : (localU B P).card ≤ psi ((P+64)*B) P := card_filter_le _ _
  refine (Nat.cast_le.mpr hc).trans ((hψ _ (by positivity) hd).trans ?_)
  rw [Real.mul_rpow hp₀.le hb.le]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm
    (by positivity : 0 ≤ B^α)) he₀.le).trans_eq (by ring)

theorem local_mean_square_at {X P A R E α ε : ℝ} (h : LocalInputs X P α E)
    (hloss : 1000*E^10 ≤ X^ε)
    (ha : 1 ≤ A) (hr : A ≤ R) (hrx : R ≤ 8*√X) {c : ℕ → ℂ} (hc : ∀ n, ‖c n‖ ≤ 1) :
    localMeanSquare X P A R c ≤ X^(2*α-1+ε)*(A*R)^(1-α) := by
  have h' := h
  obtain ⟨hx,hp,hα,_,he,_,_,ht,hψ,_⟩ := h'
  have hx₁ : 1 ≤ X := by linarith only [hx]
  have hx₀ := zero_lt_one.trans_le hx₁
  have hy := one_le_mul_of_one_le_of_one_le ha (ha.trans hr)
  have hy₀ := zero_lt_one.trans_le hy
  obtain ⟨hax,hb,hbx,hyx,hl⟩ := local_geometry hx ha hr hrx
  let B := X/(A*R)
  have hb₀ : 0 < B := div_pos hx₀ hy₀
  have hx₂ : X ≤ X^2 := by rw [sq]; exact le_mul_of_one_le_right hx₀.le hx₁
  have hcount := hψ B hb₀ (hbx.trans hx₂)
  have hu := local_u_bound h hb₀ hbx
  have ht' (q : ℕ) (hq : 0 < q) (hqa : (q:ℝ) ≤ A) :=
    ht q hq (hqa.trans hax)
  have hs := local_sum_bound hx₀ ha hr hp hb ht' hc
  have hrow := local_rows_total h ha hr (B := B) rfl hax hyx hc
  exact local_combine hb₀ hy (div_mul_cancel₀ X hy₀.ne').symm hα he hloss
    (Nat.cast_nonneg _) hcount (Nat.cast_nonneg _) hu hrow
    (hs.trans (add_le_add (mul_le_mul_of_nonneg_right hl (by positivity)) le_rfl))

/-- Theorem 4 for every fixed k > 1 and every positive subpower loss.
The limit is along any filter. No energy or sum-product input is required. -/
theorem local_mean_square {ι : Type} {L : Filter ι} {X P : ι → ℝ} {k : ℝ}
    (hk : 1 < k) (hx : Tendsto X L atTop) (hp : ∀ᶠ i in L, 0 < P i)
    (h : Tendsto (fun i => log (P i)/log (log (X i))) L (𝓝 k)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in L,
      ∀ A R : ℝ, 1 ≤ A → A ≤ R → R ≤ 8*√(X i) →
      ∀ c : ℕ → ℂ, (∀ n, ‖c n‖ ≤ 1) →
        localMeanSquare (X i) (P i) A R c ≤
          X i^(2*(1-1/k)-1+ε)*(A*R)^(1-(1-1/k)) := by
  intro ε he
  filter_upwards [local_inputs_limit hk hx hp h he] with i hi
  obtain ⟨E,hE,hloss⟩ := hi
  exact fun _ _ ha hr hrx _ hc => local_mean_square_at hE hloss ha hr hrx hc

end ShellAnalysis.Paper2
