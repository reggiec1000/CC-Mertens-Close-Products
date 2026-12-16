import ShellAnalysis.Top07
import ShellAnalysis.OrdinaryEndpoint

/-! Construct covers for every level from Theorem 2. The lower part of
the prime polynomial uses the proved short moment. For ξ < 1 the entire
polynomial uses the old ordinary estimate. -/
noncomputable section
namespace ShellAnalysis.V07
open Real Filter Ordinary

variable {H m J V a A K δ C b z : ℝ} {β : ℕ → ℂ} {i : ℕ}

def stripError (C K : ℝ) := 2 + 4 * |log (160000*(C*(101*K)^2))|

theorem one_piece (q : Params H m J V a) (hk : 0 < K) (hb : PrimeCoeffBound K (log m) a β)
    (hi : i < ⌈V⌉₊) (hlo : edge a J V (i+1) ≤ b) (hhi : z ≤ edge a J V i)
    (hw : z*(1-4/J) ≤ b) (hz : a/2 ≤ z)
    (hj : log H = J) (ha : a ≤ J^2) (hc : log (200*(101*K)*massConst) ≤ V)
    (hd : 0 < δ) (hd' : δ ≤ 1/2) (hC : 0 < C) (h : AtHeight δ C H) :
    Hit A (exp H) (exp (-m*(log m+(V+cappedGain (δ/3) H J m)-stripError C K)))
      (fun t => threshold m i/50 < ‖strip a b z β t‖) := by
  have hJ := q.posJ
  have hm := q.posm
  have hp := (half_pos q.posa).trans_le hz
  have hupper := hhi.trans ((q.anti (Nat.zero_le i)).trans_eq q.initial)
  have hu : 0 < threshold m i/50 := by unfold threshold; positivity
  by_cases he : ∃ t, threshold m i/50 < ‖strip a b z β t‖
  · obtain ⟨t, ht⟩ := he
    have hlt : b < z := by
      by_contra! hz'
      have hzero : strip a b z β t = 0 := by
        apply Finset.sum_eq_zero
        intro p hh
        obtain ⟨_, hl, hr⟩ := Finset.mem_filter.mp hh
        exact (hl.not_ge (hr.trans hz')).elim
      rw [hzero, norm_zero] at ht
      exact hu.not_ge ht.le
    have ht₁ : 1/J ≤ J/z := by
      rw [div_le_div_iff₀ hJ hp]
      nlinarith [hupper.trans ha]
    have ht₂ := reachable q hk hb hi hlo hhi hj ha hc hp t ht
    have hE : δ*m*J ≤ δ*(J/z)*H := by
      rw [← q.length]
      field_simp
      nlinarith only [hupper]
    have hv := h a b z (δ*m*J) (101*K*exp i) β hp hupper
      (by rw [hj]; exact ht₁) (by rw [hj]; exact ht₂) (by rw [hj]; exact hw)
      hlt (by positivity) (by rw [hj]; exact hE) (by positivity)
      (fun p hh hl _ => q.coeff hk hb hh (hlo.trans_lt hl))
    dsimp only at hv
    rw [hj, show C * (101*K*exp i)^2 = (C*(101*K)^2)*exp (2*i) by
      rw [two_mul (i:ℝ), exp_add]; ring] at hv
    exact Hit.single (Piece.integral (by unfold strip wave; fun_prop) hv) hu
      (fun _ h' => h') (long_markov q (by positivity : 0 < C*(101*K)^2) hd hd' hi hz hhi)
  · exact Hit.impossible (exp_pos _).le (not_exists.mp he)

theorem split50 {a b z u : ℝ} (hl : b ≤ z) (β : ℕ → ℂ) (t : ℝ)
    (h : u < ‖strip a b z β t‖) :
    ∃ j < 50, u / 50 < ‖strip a (cut b z (j+1)) (cut b z j) β t‖ := by
  have hsplit := strip_split a β t (cut b z) 50 (cut_anti hl)
  rw [cut_start, cut_end] at hsplit
  rw [hsplit] at h
  by_contra! hn
  have hle := (norm_sum_le _ _).trans (Finset.sum_le_sum
    (s := Finset.range 50) (fun j hj => hn j (Finset.mem_range.mp hj)))
  apply h.not_ge
  refine hle.trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  norm_num
  linarith

theorem long_top (q : Params H m J V a) (hk : 0 < K) (hb : PrimeCoeffBound K (log m) a β)
    (hj : log H = J) (ha : a ≤ J^2) (hc : log (200*(101*K)*massConst) ≤ V)
    (hd : 0 < δ) (hd' : δ ≤ 1/2) (hC : 0 < C) (h : AtHeight δ C H) :
    Hit A (exp H) (exp (-m*(log m+(V+cappedGain (δ/3) H J m)-(stripError C K + 2))))
      (fun t => m/2 < ‖strip a (a*(1-100*V/J)) a β t‖) := by
  let f (i : ℕ) := strip a (edge a J V (i+1)) (edge a J V i) β
  let g := cappedGain (δ/3) H J m
  let d := stripError C K
  refine Hit.family ⌈V⌉₊ (fun i t => threshold m i < ‖f i t‖)
    (fun _ => exp (-m*(log m+(V+g)-(d+1)))) ?_ ?_ ?_
  · intro i hi
    let b₀ := edge a J V (i+1)
    let z₀ := edge a J V i
    refine Hit.family 50 (fun j t => threshold m i/50 <
      ‖strip a (cut b₀ z₀ (j+1)) (cut b₀ z₀ j) β t‖)
      (fun _ => exp (-m*(log m+(V+g)-d))) ?_
      (fun t h' => split50 (q.anti (Nat.le_succ i)) β t h') ?_
    · intro j hj'
      obtain ⟨hl,hu,hz,hw⟩ := cut_props q hi hj'
      exact one_piece q hk hb hi hl hu hw hz hj ha hc hd hd' hC h
    · have hm : (50:ℝ) ≤ exp m := by linarith [q.thin,q.hV,q.hm,add_one_le_exp m]
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_ofNat]
      refine (mul_le_mul_of_nonneg_right hm (exp_pos _).le).trans_eq ?_
      rw [← exp_add]
      congr 1
      ring
  · intro t ht
    have hs := strip_split a β t (edge a J V) ⌈V⌉₊ q.anti
    rw [q.initial, q.terminal] at hs
    rw [hs] at ht
    by_contra! hn
    exact ht.not_ge ((norm_sum_le _ _).trans ((Finset.sum_le_sum
      (fun i hi => hn i (Finset.mem_range.mp hi))).trans (threshold_sum m q.posm _)))
  · have he := q.sum_budget (d + 1 - g)
    rw [show log m + V - (d+1-g) = log m + (V+g) - (d+1) by ring,
        show log m + V - (d+1-g+1) = log m + (V+g) - (d+2) by ring] at he
    exact he

end ShellAnalysis.V07

namespace ShellAnalysis.V07
open Real Filter Ordinary

/-- Every level gets the gain min(2 log J, c m J²/H), including levels
which use only the already formalized ordinary moments. -/
theorem all_levels_two (h : LongMoments) (A K : ℝ) (ha : 0 < A) (hk : 0 < K) :
    ∃ c D : ℝ, 0 < c ∧ ∀ᶠ H : ℝ in atTop, ∀ m : ℝ,
      H^(1/3:ℝ) ≤ m → m ≤ 2*H/log H →
      ∀ β : ℕ → ℂ, PrimeCoeffBound K (log m) (H/m) β →
        Hit A (exp H) (exp (-cappedRate c D H m)) (fun t => m < ‖primePoly (H/m) β t‖) := by
  obtain ⟨δ, C, hd, hd', hC, hlong⟩ := h
  obtain ⟨d, hshort⟩ := ordinary_top A K ha hk
  let D := max (d+1) (stripError C K + 2)
  have d₀ : 0 ≤ D := le_trans (by unfold stripError; positivity) (le_max_right _ _)
  have ht : Tendsto (fun H : ℝ => log (log H)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_log_atTop
  refine ⟨δ/3,D+1,by positivity,?_⟩
  filter_upwards [Ordinary.eventual_params, lower_strip_three A K ha hk, hshort, hlong,
    ht.eventually_ge_atTop (log (200*(101*K)*massConst))] with H hq hb ho hu hsize
  intro m hl hm β hβ
  let J := log H
  let V := log J
  let a := H/m
  have q : Params H m J V a := hq m hl hm
  have hv : cappedGain (δ/3) H J m ≤ 2*V := min_le_left _ _
  have hmp := q.posm
  unfold cappedRate
  refine join_strips_bound (R := 3*V) q (by linarith) d₀ ?_ (hb m hl hm β hβ)
  by_cases hx : a ≤ J^2
  · apply (long_top q hk hβ rfl hx hsize hd hd' hC hu).weaken (fun _ he => he)
    exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left
      (by linarith [show stripError C K + 2 ≤ D from le_max_right _ _]) (by linarith))
  · have hp : 0 < H := q.length ▸ mul_pos q.posa hmp
    have hξ : m * J^2 / H ≤ 1 := by
      rw [div_le_one hp]
      nlinarith only [q.length, mul_le_mul_of_nonneg_right (le_of_not_ge hx) hmp.le]
    have hg : cappedGain (δ/3) H J m ≤ 1 :=
      (min_le_right _ _).trans ((mul_le_mul_of_nonneg_left hξ
        (by positivity : 0 ≤ δ/3)).trans (by linarith))
    apply (ho m hl hm β hβ).weaken (fun _ he => he)
    apply exp_le_exp.mpr
    apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr hmp.le)
    change log m + (V + cappedGain (δ/3) H J m) - D ≤ log m + V - d
    linarith [show d+1 ≤ D from le_max_left _ _]

/-- The original order estimate follows by weakening the new cover. -/
theorem all_levels (h : LongMoments) (A K : ℝ) (ha : 0 < A) (hk : 0 < K) :
    ∃ c D : ℝ, 0 < c ∧ ∀ᶠ H : ℝ in atTop, ∀ m : ℝ,
      H^(1/3:ℝ) ≤ m → m ≤ 2*H/log H →
      ∀ β : ℕ → ℂ, PrimeCoeffBound K (log m) (H/m) β →
        Hit A (exp H) (exp (-rate c D H m)) (fun t => m < ‖primePoly (H/m) β t‖) := by
  obtain ⟨c,D,hc,hu⟩ := all_levels_two h A K ha hk
  refine ⟨c,D,hc,?_⟩
  filter_upwards [hu, Ordinary.eventual_params] with H hH hq
  intro m hl hm β hβ
  have q := hq m hl hm
  have hv : 0 < log (log H) := q.posV
  have hg : gain c H (log H) m ≤ cappedGain c H (log H) m :=
    min_le_min (by linarith) le_rfl
  refine (hH m hl hm β hβ).weaken (fun _ he => he) (exp_le_exp.mpr (neg_le_neg ?_))
  unfold rate cappedRate
  exact mul_le_mul_of_nonneg_left (by linarith) q.posm.le

end ShellAnalysis.V07
