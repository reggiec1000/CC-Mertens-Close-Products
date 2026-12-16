import ShellAnalysis.Paper2Data

/-! # A dense graph of popular sums, Paper 2 §3.1

The badness of a pair is measured by the number of common neighbours.
Averaging over one vertex finds a large neighbourhood with few bad
pairs. All pairs in a pruned subset will admit many paths of length four.
-/
noncomputable section
namespace ShellAnalysis.Paper2
open Finset

def nbr (S P : Finset ℕ) (u : ℕ) := S.filter fun x => u+x ∈ P

def common (S P : Finset ℕ) (x z : ℕ) : ℝ :=
  ((S.filter fun a => x+a ∈ P ∧ z+a ∈ P).card:ℝ)

def poor (V : Finset ℕ) (f : ℕ → ℕ → ℝ) (t : ℝ) (x : ℕ) : ℝ :=
  ∑ z ∈ V, if f x z < t then (1:ℝ) else 0

def poorTotal (V : Finset ℕ) (f : ℕ → ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑ x ∈ V, poor V f t x

theorem poor_nonneg (V : Finset ℕ) (f : ℕ → ℕ → ℝ) (t : ℝ) (x : ℕ) :
    0 ≤ poor V f t x := sum_nonneg (fun _ _ => by split <;> norm_num)

theorem poor_average (S P : Finset ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ∑ u ∈ S, poorTotal (nbr S P u) (common S P) t ≤ (S.card:ℝ)^2*t := by
  have expand (u : ℕ) :
      poorTotal (nbr S P u) (common S P) t =
        ∑ x ∈ S, ∑ z ∈ S, if x+u ∈ P ∧ z+u ∈ P ∧ common S P x z < t then (1:ℝ) else 0 := by
    unfold poorTotal poor nbr
    rw [sum_filter]
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : x+u ∈ P
    · rw [ite_eq_left (show u+x ∈ P by rwa [add_comm]), sum_filter]
      refine sum_congr rfl fun z _ => ?_
      rw [add_comm u z]
      by_cases hz : z+u ∈ P <;> simp [hx,hz]
    · rw [ite_eq_right (show u+x ∉ P by rwa [add_comm])]
      simp [hx]
  simp_rw [expand]
  rw [sum_comm]
  calc
    _ ≤ ∑ _x ∈ S, ∑ _z ∈ S, t := by
      refine sum_le_sum fun x _ => ?_
      rw [sum_comm]
      refine sum_le_sum fun z _ => ?_
      by_cases hb : common S P x z < t
      · simp only [hb, and_true, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
        exact hb.le
      · simpa [hb] using ht
    _ = _ := by simp only [sum_const, nsmul_eq_mul]; ring

/-- A linear degree penalty avoids a second averaging argument. -/
theorem dense_neighbourhood {S P : Finset ℕ} {M : ℝ} (hn : 0 < (S.card:ℝ))
    (hm : 0 < M) (hedges : (S.card:ℝ)^2 ≤ M * ∑ u ∈ S, ((nbr S P u).card:ℝ)) :
    ∃ V ⊆ S, (S.card:ℝ) ≤ 2*M*V.card ∧
      16*poorTotal V (common S P) ((S.card:ℝ)/(64*M^2)) ≤ (V.card:ℝ)^2 := by
  let n := (S.card:ℝ)
  let t := n/(64*M^2)
  let bad (u : ℕ) := poorTotal (nbr S P u) (common S P) t
  have hs := card_pos.mp (Nat.cast_pos.mp hn)
  have hn' : 0 < n := hn
  have ha : 64*M^2 * (∑ u ∈ S, bad u) ≤ n^3 := by
    refine (mul_le_mul_of_nonneg_left
      (poor_average S P (show 0 ≤ t by unfold t; positivity)) (by positivity)).trans_eq ?_
    change 64*M^2 * (n^2 * (n/(64*M^2))) = n^3
    field_simp
  have hex : ∃ u ∈ S, n^2 + 64*M^2 * bad u ≤ 2*n*M*((nbr S P u).card:ℝ) := by
    by_contra! h
    have he := sum_lt_sum_of_nonempty hs h
    rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum] at he
    unfold n at *
    linarith only [he, ha, mul_le_mul_of_nonneg_left hedges hn.le]
  obtain ⟨u,hu,h⟩ := hex
  let v := ((nbr S P u).card:ℝ)
  have hv : 0 ≤ v := Nat.cast_nonneg _
  have hp : 0 ≤ bad u := sum_nonneg fun _ _ => poor_nonneg _ _ _ _
  have hd : n ≤ 2*M*v := by
    apply (mul_le_mul_iff_right₀ hn').mp
    change n^2 + 64*M^2 * bad u ≤ 2*n*M*v at h
    linarith only [h,show 0 ≤ 64*M^2*bad u by positivity]
  refine ⟨nbr S P u,filter_subset _ _,hd,?_⟩
  change 16 * bad u ≤ v^2
  apply (mul_le_mul_iff_right₀ (show 0 < 4*M^2 by positivity)).mp
  change n^2 + 64*M^2 * bad u ≤ 2*n*M*v at h
  linarith only [h,sq_nonneg n,mul_le_mul_of_nonneg_right hd (show 0 ≤ 2*M*v by positivity)]

/-- Discard vertices having more than |V|/4 poor partners. A surviving
pair has at least |V|/2 partners that are good for both members. -/
theorem prune_neighbourhood {S V : Finset ℕ} {f : ℕ → ℕ → ℝ} {t : ℝ}
    (hsub : V ⊆ S) (hv : 0 < (V.card:ℝ))
    (hb : 16*poorTotal V f t ≤ (V.card:ℝ)^2) :
    ∃ A ⊆ S, (V.card:ℝ) ≤ 2*A.card ∧ ∀ x ∈ A, ∀ y ∈ A,
      (V.card:ℝ) ≤ 2 * ((S.filter fun z => t ≤ f x z ∧ t ≤ f y z).card:ℝ) := by
  let v := (V.card:ℝ)
  have each (x : ℕ) (_hx : x ∈ V) : v ≤
      (if 4*poor V f t x ≤ v then v else 0) + 4*poor V f t x := by
    split
    · exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (poor_nonneg V f t x))
    · linarith
  let A := V.filter fun x => 4*poor V f t x ≤ v
  refine ⟨A,(filter_subset _ _).trans hsub,?_,?_⟩
  · have h := sum_le_sum each
    rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul,
      nsmul_eq_mul, ← mul_sum] at h
    change v*v ≤ (A.card:ℝ)*v + 4*poorTotal V f t at h
    change 16*poorTotal V f t ≤ v^2 at hb
    change v ≤ 2*A.card
    apply (mul_le_mul_iff_right₀ hv).mp
    change v*v ≤ v*(2*A.card)
    linarith only [hb,h, sq_nonneg v]
  · intro x hx y hy
    have h (z : ℕ) (_hz : z ∈ V) : (1:ℝ) ≤
        (if t ≤ f x z ∧ t ≤ f y z then (1:ℝ) else 0) +
        (if f x z < t then (1:ℝ) else 0) + (if f y z < t then (1:ℝ) else 0) := by
      split_ifs <;> grind
    have hp := sum_le_sum h
    rw [sum_add_distrib,sum_add_distrib, ← sum_filter, sum_const,
      sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one] at hp
    let g (z : ℕ) := t ≤ f x z ∧ t ≤ f y z
    let _ : DecidablePred g := fun z => inferInstanceAs (Decidable (t ≤ f x z ∧ t ≤ f y z))
    change v ≤ ((V.filter g).card:ℝ) + poor V f t x + poor V f t y at hp
    have hi : ((V.filter g).card:ℝ) ≤ (S.filter g).card :=
      Nat.cast_le.mpr (card_le_card (filter_subset_filter g hsub))
    change v ≤ 2*((S.filter g).card:ℝ)
    have hx' : 4*poor V f t x ≤ v := (mem_filter.mp hx).2
    have hy' : 4*poor V f t y ≤ v := (mem_filter.mp hy).2
    linarith only [hp,hi,hx',hy']

end ShellAnalysis.Paper2
