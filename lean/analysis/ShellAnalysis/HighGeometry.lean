import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# A dyadic subdivision of the high strip (§4.4)

The last interval can be shorter than a full dyadic interval. Integer
prime cutoffs use the floor of the exponential at the upper endpoint.
-/

noncomputable section
namespace ShellAnalysis
open Real Filter

namespace HighGeometry

private theorem growth :
    ∀ᶠ H : ℝ in atTop, 0 < H ∧ 100 ≤ log H ∧ 1 ≤ log (log H) ∧
      (log H)^3 ≤ H ∧ 1000 * log (log H) ≤ log H := by
  have ht : Tendsto (fun H : ℝ => log (log H)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_log_atTop
  filter_upwards [eventually_gt_atTop (0:ℝ), tendsto_log_atTop.eventually_ge_atTop 100,
    ht.eventually_ge_atTop 1, (isLittleO_pow_log_id_atTop (n := 3)).eventuallyLE,
    tendsto_log_atTop.eventually (isLittleO_log_id_atTop.bound
      (show (0:ℝ) < 1/1000 by norm_num))] with H hh hj hv hp ht'
  have hj' : 0 < log H := by linarith
  have hv' := zero_lt_one.trans_le hv
  simp only [id_eq, Real.norm_of_nonneg hh.le, Real.norm_of_nonneg hj'.le,
    Real.norm_of_nonneg hv'.le, Real.norm_of_nonneg (pow_nonneg hj'.le 3)] at hp ht'
  exact ⟨hh, hj, hv, hp, by linarith⟩

private theorem log_two : (1:ℝ)/2 ≤ log 2 ∧ log 2 ≤ 1 := by
  have h := Real.log_le_sub_one_of_pos (show 0 < (2:ℝ)⁻¹ by norm_num)
  rw [Real.log_inv] at h
  constructor
  · norm_num at h
    linarith
  · linarith [Real.log_le_sub_one_of_pos (show 0 < (2:ℝ) by norm_num)]

private theorem order_bounds {H J m : ℝ} (hj : 0 < J)
    (hp : J^3 ≤ H) (hm : H/J^(3/2:ℝ) ≤ m) (hm' : m ≤ 2*H/J) :
    J/2 ≤ H/m ∧ H/m ≤ m := by
  have hp' := Real.rpow_pos_of_pos hj (3/2)
  have hm₁ : J^(3/2:ℝ) ≤ m := by
    refine le_trans ?_ hm
    rw [le_div_iff₀ hp', ← Real.rpow_add hj, show (3/2:ℝ)+3/2 = (↑(3:ℕ):ℝ) by norm_num,
      Real.rpow_natCast]
    exact hp
  have hm₀ := hp'.trans_le hm₁
  constructor
  · rw [le_div_iff₀ hm₀]
    linarith [(le_div_iff₀ hj).mp hm']
  · rw [div_le_iff₀ hm₀]
    exact ((div_le_iff₀ hp').mp hm).trans (mul_le_mul_of_nonneg_left hm₁ hm₀.le)

private theorem floor_log {a y : ℝ} (ha : 50 ≤ a) (hy : 9/10 * a ≤ y) (hy' : y ≤ a) :
    let P := ⌊exp y⌋₊
    16 ≤ P ∧ a/4 ≤ log P ∧ log P ≤ a := by
  let P := ⌊exp y⌋₊
  have he : 2 ≤ exp y := by linarith [Real.add_one_le_exp y]
  have hf : exp y < (P:ℝ)+1 := Nat.lt_floor_add_one _
  have hp : exp y / 2 ≤ P := by linarith
  have hp' : 0 < (P:ℝ) := (show 0 < exp y/2 by positivity).trans_le hp
  refine ⟨Nat.le_floor (by norm_num; linarith [Real.add_one_le_exp y]), ?_, ?_⟩
  · have hl := Real.log_le_log (show 0 < exp y / 2 by positivity) hp
    rw [Real.log_div (Real.exp_pos _).ne' (by norm_num), Real.log_exp] at hl
    change a/4 ≤ log P
    linarith [log_two.2]
  · have hl := Real.log_le_log hp' (Nat.floor_le (Real.exp_pos y).le)
    rw [Real.log_exp] at hl
    exact hl.trans hy'

private theorem mesh {a b : ℝ} (hb : b ≤ a) :
    let n := ⌈(a-b)/log 2⌉₊
    let u := fun i : ℕ => max b (a - i*log 2)
    Antitone u ∧ u 0 = a ∧ u n = b ∧
    ∀ i : ℕ, u i - log 2 ≤ u (i+1) := by
  have hl : 0 < log 2 := by linarith [log_two.1]
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j hij
    exact max_le_max le_rfl
      (sub_le_sub_left (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) hl.le) _)
  · simp only [Nat.cast_zero, zero_mul, sub_zero, max_eq_right hb]
  · apply max_eq_left
    linarith [(div_le_iff₀ hl).mp (Nat.le_ceil ((a-b)/log 2))]
  · intro i
    rw [sub_le_iff_le_add]
    apply max_le
    · exact (le_max_left _ _).trans (le_add_of_nonneg_right hl.le)
    rw [Nat.cast_succ]
    linarith [le_max_right b (a - ((i:ℝ)+1)*log 2)]

private theorem mesh_size {a b J V m : ℝ} (hj : 0 < J) (hv : 1 ≤ V)
    (hthin : 1000*V ≤ J) (ha : J/2 ≤ a) (ha' : a ≤ m)
    (hb : b = a*(1-100*V/J)) :
    let n := ⌈(a-b)/log 2⌉₊
    b ≤ a ∧ 9/10*a ≤ b ∧ (n:ℝ) ≤ exp m ∧ (n:ℝ)*J ≤ 400*V*a := by
  have hl : 0 < log 2 := by linarith [log_two.1]
  have ha₀ : 0 < a := by linarith
  have hw₁ : 100*V/J ≤ 1/10 := (div_le_iff₀ hj).mpr (by linarith)
  have hw₀ : 0 ≤ 100*V/J := div_nonneg (by linarith) hj.le
  have hb₁ : 9/10*a ≤ b := by
    rw [hb]
    linarith [mul_le_mul_of_nonneg_left hw₁ ha₀.le]
  have hb₀ : b ≤ a := by
    rw [hb]
    linarith [mul_nonneg ha₀.le hw₀]
  let n := ⌈(a-b)/log 2⌉₊
  have hn : (n:ℝ) ≤ 2*(a-b)+1 := by
    have hd := sub_nonneg.mpr hb₀
    have hq : (a-b)/log 2 ≤ 2*(a-b) := by
      rw [div_le_iff₀ hl]
      linarith [mul_le_mul_of_nonneg_left log_two.1 hd]
    exact (Nat.ceil_lt_add_one (div_nonneg hd hl.le)).le.trans
      (add_le_add hq le_rfl)
  refine ⟨hb₀, hb₁, hn.trans (by linarith [Real.add_one_le_exp m]), ?_⟩
  have hs : (a-b)*J = 100*V*a := by rw [hb]; field_simp; ring
  have ht := mul_le_mul_of_nonneg_right hn hj.le
  change (n:ℝ)*J ≤ 400*V*a
  linarith [mul_le_mul_of_nonneg_right hv ha₀.le]

end HighGeometry

/-- An exact dyadic mesh for the top strip, with endpoint rounding and
a count uniform for each integer cutoff P. -/
theorem eventual_dyadic :
    ∀ᶠ H : ℝ in atTop, ∀ m : ℝ,
      let J := log H
      let V := log J
      let a := H/m
      let b := a*(1-100*V/J)
      H / J^(3/2:ℝ) ≤ m → m ≤ 2*H/J →
      ∃ (n : ℕ) (u : ℕ → ℝ), Antitone u ∧ u 0 = a ∧ u n = b ∧ (n:ℝ) ≤ exp m ∧
      ∀ i < n, let P := ⌊exp (u i)⌋₊
               16 ≤ P ∧ u i - log 2 ≤ u (i+1) ∧ a/4 ≤ log P ∧ log P ≤ a ∧
                 (n:ℝ) ≤ 1600*V*(log P/J) := by
  filter_upwards [HighGeometry.growth] with H hh
  obtain ⟨_, hj, hv, hp, ht⟩ := hh
  intro m
  dsimp only
  intro hm hm'
  let J := log H
  let V := log J
  let a := H/m
  let b := a*(1-100*V/J)
  let n := ⌈(a-b)/log 2⌉₊
  let u := fun i : ℕ => max b (a - i*log 2)
  have hj' : 0 < log H := by linarith
  obtain ⟨ha, ha'⟩ := HighGeometry.order_bounds hj' hp hm hm'
  obtain ⟨hb₀, hb₁, hn, hs⟩ := HighGeometry.mesh_size (b := b) hj' hv ht ha ha' rfl
  obtain ⟨hanti, hzero, hend, hstep⟩ := HighGeometry.mesh hb₀
  refine ⟨n, u, hanti, hzero, hend, hn, ?_⟩
  intro i hi
  have hu : u i ≤ a := (hanti (Nat.zero_le i)).trans_eq hzero
  have hu' : 9/10*a ≤ u i := hb₁.trans (le_max_left _ _)
  obtain ⟨hp₀, hp₁, hp₂⟩ := HighGeometry.floor_log (by unfold a; linarith) hu' hu
  refine ⟨hp₀, hstep i, hp₁, hp₂, ?_⟩
  let P := ⌊exp (u i)⌋₊
  change (n:ℝ) ≤ 1600*V*(log P/J)
  rw [← mul_div_assoc, le_div_iff₀ hj']
  apply hs.trans
  have hv' : 0 < V := zero_lt_one.trans_le hv
  change 400*V*a ≤ 1600*V*log P
  change a/4 ≤ log P at hp₁
  linarith [mul_le_mul_of_nonneg_left hp₁ hv'.le]

end ShellAnalysis
