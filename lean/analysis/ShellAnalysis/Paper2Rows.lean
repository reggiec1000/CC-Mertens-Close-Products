import ShellAnalysis.Paper2Data
import Mathlib.NumberTheory.Divisors

/-! # Paper 2, §3.2. A dense gcd class and many common neighbours

The edges from b go to D b. Restricting their endpoints to one gcd
class leaves a large edge count. A second-moment estimate then finds
one endpoint with a large common neighbourhood with many others.
-/
noncomputable section
namespace ShellAnalysis.Paper2
open Finset

/-- One common divisor class works for the full sum over the left vertices. -/
theorem heavy_class {B C : Finset ℕ} (D : ℕ → Finset ℕ) {q₀ : ℕ} {R : ℝ}
    (hq : 0 < q₀) (htau : (q₀.divisors.card:ℝ) ≤ R) (hD : ∀ b ∈ B, D b ⊆ C) :
    ∃ g ∈ q₀.divisors, (∑ b ∈ B, ((D b).card:ℝ)) ≤
      R * ∑ b ∈ B, ((D b ∩ (C.filter fun c => Nat.gcd c q₀ = g)).card:ℝ) := by
  let edges (g : ℕ) := ∑ b ∈ B, ((D b ∩ (C.filter fun c => Nat.gcd c q₀ = g)).card:ℝ)
  have hsum : (∑ g ∈ q₀.divisors, edges g) = ∑ b ∈ B, ((D b).card:ℝ) := by
    unfold edges
    rw [sum_comm]
    refine sum_congr rfl fun b hb => ?_
    have hi (g : ℕ) : D b ∩ (C.filter fun c => Nat.gcd c q₀ = g) =
        (D b).filter fun c => Nat.gcd c q₀ = g := by
      ext c
      simp only [mem_inter, mem_filter]
      exact ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1,hD b hb h.1,h.2⟩⟩
    have hm : ∀ c ∈ D b, Nat.gcd c q₀ ∈ q₀.divisors :=
      fun c _ => Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right c q₀,hq.ne'⟩
    simp_rw [hi]
    simpa only [sum_const, nsmul_eq_mul, mul_one] using
      sum_fiberwise_of_maps_to (g := fun c => Nat.gcd c q₀) hm (fun _ => (1:ℝ))
  have hne : q₀.divisors.Nonempty :=
    ⟨q₀,Nat.mem_divisors.mpr ⟨dvd_refl q₀,hq.ne'⟩⟩
  obtain ⟨g,hg,hmax⟩ := q₀.divisors.exists_max_image edges hne
  refine ⟨g,hg,?_⟩
  have h := sum_le_sum hmax
  rw [hsum, sum_const, nsmul_eq_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_right htau
    (show 0 ≤ edges g from sum_nonneg fun _ _ => Nat.cast_nonneg _))

private def shared (B : Finset ℕ) (D : ℕ → Finset ℕ) (x y : ℕ) : ℝ :=
  ((B.filter fun b => x ∈ D b ∧ y ∈ D b).card:ℝ)

/-- Count triples (b,x,y) with x and y both adjacent to b, allowing x = y. -/
private theorem shared_count (B C : Finset ℕ) (D : ℕ → Finset ℕ) :
    (∑ x ∈ C, ∑ y ∈ C, shared B D x y) = ∑ b ∈ B, ((D b ∩ C).card:ℝ)^2 := by
  let e (b x : ℕ) : ℝ := if x ∈ D b then 1 else 0
  have hdeg (b : ℕ) : ∑ x ∈ C, e b x = ((D b ∩ C).card:ℝ) := by
    have hi : C.filter (fun x => x ∈ D b) = D b ∩ C := by
      ext x
      simp only [mem_filter, mem_inter, and_comm]
    unfold e
    rw [← sum_filter, hi, sum_const, nsmul_eq_mul, mul_one]
  have hpair (x y : ℕ) : shared B D x y = ∑ b ∈ B, e b x * e b y := by
    have he (b : ℕ) : e b x * e b y = if x ∈ D b ∧ y ∈ D b then (1:ℝ) else 0 := by
      by_cases hx : x ∈ D b <;> simp [e,hx]
    simp_rw [he]
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    rfl
  have hrow (x : ℕ) :
      (∑ y ∈ C, shared B D x y) = ∑ b ∈ B, e b x * ((D b ∩ C).card:ℝ) := by
    simp_rw [hpair]
    rw [sum_comm]
    exact sum_congr rfl fun b _ => by rw [← mul_sum, hdeg]
  simp_rw [hrow]
  rw [sum_comm]
  exact sum_congr rfl fun b _ => by rw [← sum_mul, hdeg, sq]

/-- Here H is an upper bound on the size of the restricted right class C.
The same vertex c₀ works for every selected partner in J. -/
theorem dense_rows {B C : Finset ℕ} (D : ℕ → Finset ℕ) {N H R : ℝ}
    (hb : (B.card:ℝ) = N) (hn : 0 < N) (hh : 0 < H) (hr : 1 ≤ R)
    (hc : (C.card:ℝ) ≤ H) (he : N*H ≤ R * ∑ b ∈ B, ((D b ∩ C).card:ℝ)) :
    ∃ c₀ ∈ C, ∃ J ⊆ C, H ≤ (2*R^2)*J.card ∧
      ∀ c ∈ J, N ≤ (2*R^2)*((B.filter fun b => c₀ ∈ D b ∧ c ∈ D b).card:ℝ) := by
  have hne : C.Nonempty := by
    by_contra hempty
    have hem := not_nonempty_iff_eq_empty.mp hempty
    rw [hem] at he
    simp at he
    exact (mul_pos hn hh).not_ge he
  have hsum : N*H^2 ≤ R^2 * ∑ x ∈ C, ∑ y ∈ C, shared B D x y := by
    rw [shared_count]
    have hcs := sum_mul_sq_le_sq_mul_sq B (fun _ => (1:ℝ)) (fun b => ((D b ∩ C).card:ℝ))
    simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, hb] at hcs
    apply le_of_mul_le_mul_left _ hn
    have hsq := pow_le_pow_left₀ (mul_pos hn hh).le he 2
    rw [mul_pow, mul_pow] at hsq
    linarith only [hsq,mul_le_mul_of_nonneg_left hcs (sq_nonneg R)]
  obtain ⟨x,hx,hmax⟩ := C.exists_max_image (fun x => ∑ y ∈ C, shared B D x y) hne
  have hrow : N*H ≤ R^2 * ∑ y ∈ C, shared B D x y := by
    have hm := sum_le_sum hmax
    rw [sum_const, nsmul_eq_mul] at hm
    have ht := hm.trans (mul_le_mul_of_nonneg_right hc
      (show 0 ≤ ∑ y ∈ C, shared B D x y from sum_nonneg fun _ _ => Nat.cast_nonneg _))
    apply le_of_mul_le_mul_left _ hh
    linarith only [hsum, mul_le_mul_of_nonneg_left ht (sq_nonneg R)]
  let J := C.filter fun y => N ≤ 2*R^2 * shared B D x y
  refine ⟨x,hx,J,filter_subset _ _,?_,fun _ h => (mem_filter.mp h).2⟩
  have heach (y : ℕ) (_hy : y ∈ C) :
      2*R^2 * shared B D x y ≤ N + if N ≤ 2*R^2 * shared B D x y then 2*R^2*N else 0 := by
    split
    · have h : shared B D x y ≤ N :=
        (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans hb.le
      exact le_add_of_nonneg_of_le hn.le (mul_le_mul_of_nonneg_left h (by positivity))
    · linarith
  have ht := sum_le_sum heach
  rw [← mul_sum, sum_add_distrib, ← sum_filter, sum_const, sum_const,
    nsmul_eq_mul, nsmul_eq_mul] at ht
  change 2*R^2 * (∑ y ∈ C, shared B D x y) ≤ (C.card:ℝ)*N + J.card*(2*R^2*N) at ht
  apply le_of_mul_le_mul_left _ hn
  linarith only [hrow,ht,mul_le_mul_of_nonneg_right hc hn.le]

end ShellAnalysis.Paper2
