import ShellAnalysis.PrimeIntervals08

/-! # Paper 1, §6. Partition of the shorter prime polynomial

Use unit steps in the edge coordinate up to U/2, then one last
interval containing all the smaller primes. The last interval starts
at an edge coordinate at least U/4, so the same fourth-power envelope
and the same threshold formula can be used throughout. -/
noncomputable section
namespace ShellAnalysis.V08.PrimeWindow
open Real Filter Set

variable {l u : ℝ}

structure ShortScale (i : PrimeWindow l u) (K : ℝ) : Prop where
  start : 1 ≤ K
  ten : 10 ≤ i.U
  room : 2*K ≤ i.U
  height : 1 < i.H
  pos : 0 < i.m
  size : 2*i.U ≤ i.m

def steps (i : PrimeWindow l u) (K : ℝ) := ⌊i.U/2-K⌋₊+1

def boundary (i : PrimeWindow l u) (K : ℝ) (k : ℕ) :=
  if k < i.steps K then i.cutoff (K+k) else 0

def order (i : PrimeWindow l u) (K : ℝ) (k : ℕ) :=
  ⌊i.m*(1+(K+k)/i.U)⌋₊

def threshold (i : PrimeWindow l u) (K ρ : ℝ) (k : ℕ) :=
  ρ*i.m/(4*(K+k+1)^2)

theorem short_scale (hl : 0 < l) {K : ℝ} (hk : 1 ≤ K) :
    ∀ᶠ i in heights l u, i.ShortScale K := by
  have hH : Tendsto (H : PrimeWindow l u → ℝ) (heights l u) atTop := tendsto_comap
  filter_upwards [window_range (u := u) hl zero_lt_one (2*K),
    hH.eventually_gt_atTop 1] with i hi hh
  have hm := (rpow_pos_of_pos (zero_lt_one.trans hh) (1/3:ℝ)).trans_le i.lower
  refine ⟨hk,hi.ten,hi.large,hh,hm,?_⟩
  have h := add_one_le_exp (i.U/2)
  have h' := pow_le_pow_left₀ (show 0 ≤ i.U/2+1 by linarith only [hi.ten]) h 2
  rw [sq, sq, ← exp_add, show i.U/2+i.U/2 = i.U by ring] at h'
  have he : exp i.U = i.m := exp_log hm
  rw [he] at h'
  linarith only [h',sq_nonneg (i.U/2-1)]

namespace ShortScale
variable {i : PrimeWindow l u} {K : ℝ} (h : i.ShortScale K)

theorem first (i : PrimeWindow l u) (K : ℝ) : i.boundary K 0 = i.cutoff K := by
  simp [boundary,steps]

theorem last (i : PrimeWindow l u) (K : ℝ) : i.boundary K (i.steps K) = 0 := by
  simp [boundary]

include h

theorem count : (i.steps K:ℝ) ≤ exp i.m := by
  unfold steps
  rw [Nat.cast_add,Nat.cast_one]
  linarith only [Nat.floor_le (show 0 ≤ i.U/2-K by linarith only [h.room]),
    h.start,h.size,h.ten,add_one_le_exp i.m]

theorem index {k : ℕ} (hk : k < i.steps K) : 1 ≤ K+k ∧ 2*(K+k) ≤ i.U := by
  have hf := Nat.floor_le (show 0 ≤ i.U/2-K by linarith only [h.room])
  have hle := (Nat.cast_le (α := ℝ)).mpr (Nat.le_of_lt_succ hk)
  constructor
  · exact h.start.trans (le_add_of_nonneg_right (Nat.cast_nonneg k))
  · linarith only [hf,hle]

theorem next_boundary {k : ℕ} (hk : k < i.steps K) :
    (i.boundary K (k+1) = i.cutoff (K+k+1) ∧ 2*(K+k+1) ≤ i.U) ∨
    (i.boundary K (k+1) = 0 ∧ i.U ≤ 4*(K+k)) := by
  by_cases hx : k+1 < i.steps K
  · left
    have hu := (h.index hx).2
    rw [Nat.cast_add,Nat.cast_one,← add_assoc] at hu
    exact ⟨by rw [boundary,ite_eq_left hx,Nat.cast_add,Nat.cast_one,← add_assoc],hu⟩
  · right
    have he : k = ⌊i.U/2-K⌋₊ := by unfold steps at hk hx; omega
    have hl := Nat.lt_floor_add_one (i.U/2-K)
    rw [← he] at hl
    exact ⟨ite_eq_right hx,by linarith only [hl,h.ten]⟩

theorem decreasing : Antitone (i.boundary K) := by
  have hu : 0 < i.U := by linarith only [h.ten]
  have ha : 0 < i.a := div_pos (zero_lt_one.trans h.height) h.pos
  intro k j hkj
  unfold boundary
  by_cases hj : j < i.steps K
  · rw [ite_eq_left hj, ite_eq_left (hkj.trans_lt hj)]
    exact mul_le_mul_of_nonneg_left
      (sub_le_sub_left (div_le_div_of_nonneg_right
        (add_le_add le_rfl (Nat.cast_le.mpr hkj)) hu.le) _) ha.le
  rw [ite_eq_right hj]
  split
  · rename_i hk
    exact mul_nonneg ha.le (sub_nonneg.mpr
      ((div_le_one hu).mpr (by linarith only [(h.index hk).2,hu])))
  · exact le_rfl

theorem length {k : ℕ} (hk : k < i.steps K) :
    (i.order K k:ℝ)*i.boundary K k ≤ i.H := by
  have hu : 0 < i.U := by linarith only [h.ten]
  have ha : 0 < i.a := div_pos (zero_lt_one.trans h.height) h.pos
  have hm := h.pos
  have hj := zero_lt_one.trans_le (h.index hk).1
  have hb : 0 ≤ i.boundary K k := (last i K).ge.trans (h.decreasing hk.le)
  refine (mul_le_mul_of_nonneg_right (Nat.floor_le
    (show 0 ≤ i.m*(1+(K+k)/i.U) by positivity)) hb).trans ?_
  rw [boundary,ite_eq_left hk,cutoff]
  have hid : i.m*i.a = i.H := mul_div_cancel₀ _ hm.ne'
  linarith only [hid,mul_nonneg (mul_pos hm ha).le (sq_nonneg ((K+k)/i.U))]

end ShortScale
end ShellAnalysis.V08.PrimeWindow
