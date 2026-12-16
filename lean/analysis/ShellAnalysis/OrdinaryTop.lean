import ShellAnalysis.OrdinaryBudget
import ShellAnalysis.ShortStrip
import ShellAnalysis.StripMass

/-!
# Ordinary short moments for the top strips of §4

The top interval is cut into strips of logarithmic width 100a/J,
truncated at the final endpoint. The sum of the squared coefficients
is O(exp(2i)/J) on strip i. The power in the ordinary moment rises
with i, enough to pay for both coefficient growth and thresholds.
-/

noncomputable section
namespace ShellAnalysis
open Real Filter Ordinary

namespace Ordinary.Params

variable {H m J V a K A : ℝ} {β : ℕ → ℂ}
variable (q : Params H m J V a)
include q

theorem coeff (hk : 0 < K) (hb : PrimeCoeffBound K (log m) a β)
    {p i : ℕ} (hp : p ∈ primeCutoff a) (hlo : edge a J V (i+1) < log (p:ℝ)) :
    ‖β p‖ ≤ 101 * K * exp i := by
  have ha := q.posa
  have hj := q.posJ
  have hpos : 0 < (p:ℝ) := Nat.cast_pos.mpr (mem_primeCutoff.mp hp).1.pos
  let y := log p / a
  have hy : y ≤ 1 := (div_le_iff₀ ha).mpr (by
    rw [one_mul]; exact (log_le_iff_le_exp hpos).mpr (mem_primeCutoff.mp hp).2)
  have hh : 1 - 100 * ((i:ℝ)+1) / J ≤ y := by
    apply (le_div_iff₀ ha).mpr
    rw [mul_comm, ← Nat.cast_succ]
    exact (le_max_right _ _).trans hlo.le
  have hU : 0 ≤ log m := by linarith [q.lo]
  have hu : log m * y ≤ J := (mul_le_of_le_one_right hU hy).trans q.hi
  have hm : log m * y * (1-y) ≤ 100 * ((i:ℝ)+1) := by
    have h := mul_le_mul hu (show 1-y ≤ 100 * ((i:ℝ)+1) / J by linarith) (sub_nonneg.mpr hy) hj.le
    rwa [mul_div_cancel₀ _ hj.ne'] at h
  refine (hb p hp).trans ?_
  change K * (1 + log m * y * (1-y)) ≤ _
  rw [show 101 * K * exp i = K * (101 * exp i) by ring]
  apply mul_le_mul_of_nonneg_left _ hk.le
  linarith [Real.add_one_le_exp i, Nat.cast_nonneg (α := ℝ) i]

theorem mass {i : ℕ} (hi : i < ⌈V⌉₊) {s : Finset ℕ}
    (hs : ∀ p ∈ s, p.Prime ∧ edge a J V (i+1) ≤ log (p:ℝ) ∧ log (p:ℝ) ≤ edge a J V i) :
    ∑ p ∈ s, 1 / (p:ℝ) ≤ 204 * (2 * exp 1 * log 4) / J := by
  let c := edge a J V i
  let b := edge a J V (i+1)
  have hc : 10 ≤ c := by unfold c; linarith [q.edge_lower i, q.width, q.hJ]
  have hc' : 0 < c := by linarith
  have hb : c / 2 ≤ b := by
    have hu := q.anti (Nat.zero_le i)
    rw [q.initial] at hu
    unfold b c
    linarith [q.edge_lower (i+1)]
  refine (strip_mass_bound c b hc hb (q.anti (Nat.le_succ i)) s hs).trans ?_
  have h := mul_le_mul_of_nonneg_right (q.edge_width hi) q.posJ.le
  rw [div_mul_cancel₀ _ q.posJ.ne'] at h
  have hw : (1 + (c-b))*J ≤ 204*c := by
    unfold b c
    linarith only [h, q.width, q.edge_lower i]
  rw [div_le_div_iff₀ hc' q.posJ]
  have h4 := log_pos (show (1:ℝ) < 4 by norm_num)
  linarith only [mul_le_mul_of_nonneg_left hw (show 0 ≤ 2 * exp 1 * log 4 by positivity)]

def constant (K : ℝ) := (101 * K)^2 * (204 * (2 * exp 1 * log 4))

theorem squares (hk : 0 < K) (hb : PrimeCoeffBound K (log m) a β)
    {i : ℕ} (hi : i < ⌈V⌉₊) :
    (∑ p ∈ (primeCutoff a).filter (fun p : ℕ => edge a J V (i+1) < log (p:ℝ) ∧
      log (p:ℝ) ≤ edge a J V i), ‖scaled β p‖^2) ≤ constant K * exp (2*i) / J := by
  let s := (primeCutoff a).filter (fun p : ℕ => edge a J V (i+1) < log (p:ℝ) ∧
      log (p:ℝ) ≤ edge a J V i)
  calc
    _ ≤ ∑ p ∈ s, (101 * K * exp i)^2 * (1 / (p:ℝ)) := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hp, hl, _⟩ := Finset.mem_filter.mp hp
      rw [scaled_square, mul_one_div]
      exact div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (q.coeff hk hb hp hl) _) (Nat.cast_nonneg _)
    _ ≤ (101 * K * exp i)^2 * (204 * (2 * exp 1 * log 4) / J) := by
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      apply q.mass hi
      intro p hp
      obtain ⟨hp, hl, hu⟩ := Finset.mem_filter.mp hp
      exact ⟨(mem_primeCutoff.mp hp).1, hl.le, hu⟩
    _ = _ := by rw [two_mul (i : ℝ), exp_add, constant]; ring

end Ordinary.Params

theorem ordinary_top (A K : ℝ) (ha : 0 < A) (hk : 0 < K) :
    ∃ D : ℝ, ∀ᶠ H : ℝ in atTop, ∀ m : ℝ,
      let J := log H
      let V := log J
      let a := H/m
      H^(1/3:ℝ) ≤ m → m ≤ 2*H/J → ∀ β : ℕ → ℂ, PrimeCoeffBound K (log m) a β →
        Hit A (exp H) (exp (-m * (log m + V - D)))
          (fun t => m/2 < ‖strip a (a*(1-100*V/J)) a β t‖) := by
  let C := Params.constant K
  have hc : 0 < C := by
    have h4 := log_pos (show (1:ℝ) < 4 by norm_num)
    unfold C Params.constant
    positivity
  let D := 2 + 2 * |log (32*C)| + |log A|
  refine ⟨D+1, ?_⟩
  filter_upwards [eventual_params] with H h
  intro m J V a hl hu β hb
  have q : Params H m J V a := h m hl hu
  let f (i : ℕ) := strip a (edge a J V (i+1)) (edge a J V i) β
  refine Hit.family ⌈V⌉₊ (fun i t => threshold m i < ‖f i t‖)
    (fun _ => exp (-m * (log m + V - D))) ?_ ?_ (q.sum_budget D)
  · intro i hi
    have hm := q.posm
    refine Hit.single (short_strip β (b := edge a J V (i+1)) (q.order_length hi))
      (u := threshold m i) (by unfold threshold; positivity) (fun _ h => h) ?_
    exact q.markov hi ha hc (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (q.squares hk hb hi)
  · intro t ht
    have hsplit := strip_split a β t (edge a J V) ⌈V⌉₊ q.anti
    rw [q.initial, q.terminal] at hsplit
    rw [hsplit] at ht
    by_contra! hn
    exact ht.not_ge ((norm_sum_le _ _).trans ((Finset.sum_le_sum
      (fun i hi => hn i (Finset.mem_range.mp hi))).trans (threshold_sum m q.posm _)))

end ShellAnalysis
