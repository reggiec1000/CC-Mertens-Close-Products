import ShellAnalysis.StageOne
import ShellAnalysis.OrdinaryBudget

/-! The lower strip and the upper strip have separate moment covers.
Use both, paying the factor two just once in the common rate error. -/
noncomputable section
namespace ShellAnalysis
open Real

theorem prime_split (a b : ℝ) (β : ℕ → ℂ) (t : ℝ) (hb : 0 ≤ b) (hb' : b ≤ a) :
    primePoly a β t = strip a b a β t + strip a 0 b β t := by
  rw [← strip_add _ _ _ _ _ _ hb hb']
  have he : (primeCutoff a).filter (fun p : ℕ => 0 < log p ∧ log p ≤ a) = primeCutoff a := by
    apply Finset.filter_true_of_mem
    intro p hp
    obtain ⟨h, h'⟩ := mem_primeCutoff.mp hp
    exact ⟨log_pos (Nat.one_lt_cast.mpr h.one_lt),
      (log_le_iff_le_exp (Nat.cast_pos.mpr h.pos)).mpr h'⟩
  rw [strip, he]
  rfl

theorem joined_cost {D m V d : ℝ} (hm : 1 ≤ m)
    (hd : d ≤ 2*V) (hD : 0 ≤ D) :
    exp (-m*(log m + d - D)) + exp (-m*(log m + 2*V)) ≤
      exp (-(m*(log m + d - (D+1)))) := by
  have hx : exp (-m*(log m + 2*V)) ≤ exp (-m*(log m + d - D)) :=
    exp_le_exp.mpr (mul_le_mul_of_nonpos_left (by linarith) (by linarith))
  apply (add_le_add le_rfl hx).trans
  rw [← two_mul, show -(m*(log m+d-(D+1))) = m + -m*(log m+d-D) by ring, exp_add]
  exact mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp m]) (exp_pos _).le

theorem join_strips_bound {R H m J V a A D d : ℝ} {β : ℕ → ℂ} (q : Ordinary.Params H m J V a)
    (hd : d ≤ R) (hD : 0 ≤ D)
    (ht : Hit A (exp H) (exp (-m*(log m + d - D)))
      (fun t => m/2 < ‖strip a (a*(1-100*V/J)) a β t‖))
    (hb : Hit A (exp H) (exp (-m*(log m + R)))
      (fun t => m/2 < ‖strip a 0 (a*(1-100*V/J)) β t‖)) :
    Hit A (exp H) (exp (-(m*(log m + d - (D+1))))) (fun t => m < ‖primePoly a β t‖) := by
  have hj := q.posJ
  have hv := q.posV
  have ha := q.posa
  have hjoint := joined_cost (V := R/2) (by linarith [q.hm, q.hJ] : 1 ≤ m)
    (show d ≤ 2*(R/2) by linarith) hD
  rw [show 2*(R/2) = R by ring] at hjoint
  refine (ht.join hb).weaken ?_ hjoint
  intro t he
  have hl : 0 ≤ a*(1-100*V/J) := mul_nonneg ha.le
    (sub_nonneg.mpr ((div_le_one hj).mpr (by linarith [q.thin])))
  have hu : a*(1-100*V/J) ≤ a := mul_le_of_le_one_right ha.le
    (sub_le_self _ (by positivity))
  rw [prime_split _ _ _ _ hl hu] at he
  have := he.trans_le (norm_add_le _ _)
  by_contra! hh
  linarith [hh.1, hh.2]

theorem join_strips {H m J V a A D d : ℝ} {β : ℕ → ℂ} (q : Ordinary.Params H m J V a)
    (hd : d ≤ 2*V) (hD : 0 ≤ D)
    (ht : Hit A (exp H) (exp (-m*(log m + d - D)))
      (fun t => m/2 < ‖strip a (a*(1-100*V/J)) a β t‖))
    (hb : Hit A (exp H) (exp (-m*(log m + 2*V)))
      (fun t => m/2 < ‖strip a 0 (a*(1-100*V/J)) β t‖)) :
    Hit A (exp H) (exp (-(m*(log m + d - (D+1))))) (fun t => m < ‖primePoly a β t‖) :=
  join_strips_bound q hd hD ht hb

end ShellAnalysis
