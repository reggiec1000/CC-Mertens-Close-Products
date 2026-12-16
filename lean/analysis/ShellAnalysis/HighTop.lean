import ShellAnalysis.HighPiece
import ShellAnalysis.HighGeometry
import ShellAnalysis.OrdinaryBudget

/-! Cover the top strip at a high level. There are at most exp m pieces,
so summation loses at most one in the exponent per unit of m. -/
noncomputable section
namespace ShellAnalysis
open Real Filter

private theorem detect_piece {n : ℕ} {m : ℝ} (hm : 0 < m) (f : ℕ → ℂ)
    (h : m/2 < ‖∑ i ∈ Finset.range n, f i‖) :
    ∃ i < n, m/2 < (n:ℝ)*‖f i‖ := by
  by_cases hn : n = 0
  · subst n
    simp only [Finset.range_zero, Finset.sum_empty, norm_zero] at h
    exact ((half_pos hm).not_gt h).elim
  have hpos : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  by_contra! hu
  have hsum := Finset.sum_le_sum (s := Finset.range n)
    (fun i hi => hu i (Finset.mem_range.mp hi))
  rw [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, Finset.card_range] at hsum
  exact h.not_ge ((norm_sum_le _ _).trans (le_of_mul_le_mul_left hsum hpos))

theorem high_top (h : SmoothedCharacterEstimate) (τ A K : ℝ)
    (ht : 0 < τ) (ht' : τ < 1/4) (ha : 0 < A) (hk : 0 < K) :
    ∀ᶠ H : ℝ in atTop, ∀ m : ℝ,
      let J := log H
      let V := log J
      let a := H/m
      H^(1/3:ℝ) ≤ m → m ≤ 2*H/J → H / J^(3/2:ℝ) ≤ m →
      ∀ β : ℕ → ℂ, PrimeCoeffBound K (log m) a β →
        Hit A (exp H) (exp (-m * (log m + (1+2*τ)*V - 1)))
          (fun t => m/2 < ‖strip a (a*(1-100*V/J)) a β t‖) := by
  obtain ⟨R, hr, sup⟩ := uniform_band h
  let C := max (12 * max A 1 * R) (3200*101*K)
  have hc : 0 < C := lt_of_lt_of_le (by positivity : 0 < 3200*101*K) (le_max_right _ _)
  let s := τ+1/4
  have hs : 2*τ < s := by unfold s; linarith
  have hs' : s < 1/2 := by unfold s; linarith
  filter_upwards [eventual_high_range hc, Ordinary.eventual_params, eventual_dyadic,
    eventual_high_cost τ s C ht hs hs' hc, sup s (by linarith) (by linarith),
    sup 2 (by norm_num) le_rfl] with H hH h₀ hd hcost hsup hbig
  intro m J V a hl hu hl' β hb
  have q : Ordinary.Params H m J V a := h₀ m hl hu
  obtain ⟨n,u,anti,start,finish,hn,step⟩ := hd m hl' hu
  let B := exp (-m * (log m + (1+2*τ)*V))
  let f (i : ℕ) := strip a (u (i+1)) (u i) β
  refine Hit.family n (fun i t => m/2 < (n:ℝ) * ‖f i t‖) (fun _ => B) ?_ ?_ ?_
  · intro i hi
    obtain ⟨hp, hw, h₁, h₂, h₃⟩ := step i hi
    have hbot : a*(1-100*V/J) ≤ u (i+1) := finish.symm.le.trans (anti hi)
    have hv := q.posV
    obtain ⟨z, hz, ez⟩ := strip_poly (by positivity : 0 < 101*K*V) hw
      (fun p hp hl => top_coeff hk q.posa q.posJ q.hV q.hi hb p hp (hbot.trans_lt hl))
    have hh := dyadic_piece hH ha hk q.posm hr (le_max_left _ _) (le_max_right _ _)
      hp hl' h₁ h₂ h₃ hs' hsup hbig hz (exp_pos _).le (hcost m _ hl' hu h₁ h₂)
    refine hh.weaken ?_ le_rfl
    intro t he
    unfold f at he
    rw [ez t] at he
    exact he
  · intro t he
    have eq := strip_split a β t u n anti
    rw [start, finish] at eq
    rw [eq] at he
    exact detect_piece q.posm (fun i => f i t) he
  · rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range]
    apply (mul_le_mul_of_nonneg_right hn (exp_pos _).le).trans
    rw [← exp_add]
    apply le_of_eq
    congr 1
    ring

end ShellAnalysis
