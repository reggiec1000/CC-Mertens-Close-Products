import ShellAnalysis.PasData08

/-! # Paper 1, §6.1. Counting bins and controlling their endpoints -/
noncomputable section
namespace ShellAnalysis.V08
open Finset Real

def PasRange (S : Finset ℕ) (s r H : ℝ) : Prop :=
  ∀ n ∈ S, 2 ≤ n ∧ |log (n:ℝ)/H - s| ≤ 5*r

private theorem pas_index_bounds {n : ℕ} (hn : 2 ≤ n) :
    (2:ℝ)^pasIndex n < n ∧ (n:ℝ) ≤ 2*2^pasIndex n := by
  have hlo : 2^pasIndex n ≤ n-1 := Nat.pow_log_le_self 2 (by omega)
  have hhi : n-1 < 2*2^pasIndex n := by
    rw [← pow_succ']
    exact Nat.lt_pow_succ_log_self (by decide) _
  exact_mod_cast (show 2^pasIndex n < n ∧ n ≤ 2*2^pasIndex n by omega)

variable {S : Finset ℕ} {s r H : ℝ}

theorem pas_part (h : PasRange S s r H) (i : ℕ) :
    PasInterval (pasPart S i) (2^i) ∧ pasPart S i ⊆ S := by
  refine ⟨?_,filter_subset _ _⟩
  intro n hn
  obtain ⟨hm,rfl⟩ := mem_filter.mp hn
  exact pas_index_bounds (h n hm).1

theorem pas_endpoint (h : PasRange S s r H) (hh : 0 < H) (hr : 1 ≤ r*H)
    {i : ℕ} (hi : i ∈ pasBins S) :
    |log ((2:ℝ)^i)/H - s| ≤ 6*r := by
  obtain ⟨n,hn,rfl⟩ := mem_image.mp hi
  obtain ⟨hn',hc⟩ := h n hn
  obtain ⟨hl,hu⟩ := pas_index_bounds hn'
  have hs := log_le_log (by positivity) hl.le
  have ht := log_le_log (show (0:ℝ) < n from lt_trans (by positivity) hl) hu
  rw [log_mul (by norm_num) (by positivity)] at ht
  have hlog : log 2 ≤ 1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  obtain ⟨h₁,h₂⟩ := abs_le.mp hc
  rw [abs_le,le_sub_iff_add_le,le_div_iff₀ hh,sub_le_iff_le_add,div_le_iff₀ hh]
  rw [le_sub_iff_add_le,le_div_iff₀ hh] at h₁
  rw [sub_le_iff_le_add,div_le_iff₀ hh] at h₂
  constructor <;> linarith only [h₁,h₂,hr,hs,ht,hlog]

theorem pas_count (h : PasRange S s r H) (hh : 1 ≤ H) (hs : s ≤ 1) (hr : r ≤ 1/10) :
    ((pasBins S).card:ℝ) ≤ 10*H := by
  have hH := zero_lt_one.trans_le hh
  have sub : pasBins S ⊆ range (⌊4*H⌋₊+1) := by
    intro i hi
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hi
    obtain ⟨hn',hc⟩ := h n hn
    have hu := log_le_log (by positivity) (pas_index_bounds hn').1.le
    rw [log_pow] at hu
    have ht : 1/2 ≤ log 2 := by
      linarith only [one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]
    have hb : log (n:ℝ)/H ≤ 2 := by linarith only [(abs_le.mp hc).2,hs,hr]
    apply mem_range.mpr
    apply Nat.lt_succ_of_le
    apply Nat.le_floor
    linarith only [hu,(div_le_iff₀ hH).mp hb,
      mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (pasIndex n))]
  refine (Nat.cast_le.mpr ((card_le_card sub).trans_eq (card_range _))).trans ?_
  rw [Nat.cast_add,Nat.cast_one]
  linarith only [Nat.floor_le (show 0 ≤ 4*H by positivity),hh]

end ShellAnalysis.V08
