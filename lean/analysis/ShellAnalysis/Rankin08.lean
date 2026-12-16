import ShellAnalysis.EnergyBands07
import ShellAnalysis.CloseProducts
import Mathlib.Algebra.BigOperators.Fin

/-! The finite Rankin estimate for distinct products in a real band.
The Euler product costs at most exp(2H times the harmonic mass).
The order of a tuple is lost exactly once, upon passing to bandProducts. -/
noncomputable section
namespace ShellAnalysis.V08
open Real Finset ShellAnalysis.V07 ShellAnalysis.CloseProducts

variable {a J k : ℝ} {ps : Finset ℕ}

private theorem local_factor {p : ℕ} (ha : 0 < a) (hJ : 20 ≤ J)
    (hk : J/a ≤ 3/5) (hp : exp (a*(1-4/J)) ≤ (p:ℝ) ∧ (p:ℝ) ≤ exp a) :
    rank (1-J/a) p ≤ exp J / p ∧ exp J / p ≤ 1/2 := by
  have hJ₀ : 0 < J := by linarith
  have hp₀ := (exp_pos _).trans_le hp.1
  constructor
  · rw [rank, neg_sub, rpow_sub_one hp₀.ne']
    apply div_le_div_of_nonneg_right _ hp₀.le
    exact (Real.rpow_le_rpow hp₀.le hp.2 (by positivity : 0 ≤ J/a)).trans_eq
      (by rw [← Real.exp_mul, mul_div_cancel₀ _ ha.ne'])
  · have hk' := (div_le_iff₀ ha).mp hk
    have hw : 4/J ≤ 1/5 := (div_le_iff₀ hJ₀).mpr (by linarith)
    rw [div_le_div_iff₀ hp₀ (by norm_num : (0:ℝ) < 2), one_mul]
    calc
      _ ≤ exp J * exp 1 := mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp 1])
        (exp_pos _).le
      _ ≤ _ := by
        rw [← exp_add]
        exact (exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hw ha.le])).trans hp.1

theorem band_euler_bound (ha : 0 < a) (hJ : 20 ≤ J) (hk : J/a ≤ 3/5)
    (hp : ∀ p ∈ ps, exp (a*(1-4/J)) ≤ (p:ℝ) ∧ (p:ℝ) ≤ exp a) :
    Shell.Rankin.euler ps.toList (rank (1-J/a)) ≤
      exp (2 * exp J * ∑ p ∈ ps, 1 / (p:ℝ)) := by
  rw [Shell.Rankin.euler, prod_map_toList, Finset.mul_sum, Real.exp_sum]
  apply prod_le_prod₀
  · intro p h
    obtain ⟨hx,hu⟩ := local_factor ha hJ hk (hp p h)
    exact inv_nonneg.mpr (by linarith)
  · intro p h
    obtain ⟨hx,hu⟩ := local_factor ha hJ hk (hp p h)
    let x := rank (1-J/a) p
    have hx₀ : 0 ≤ x := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hx₁ : x ≤ 1/2 := hx.trans hu
    calc
      _ ≤ 1 + 2*x := by
        rw [← one_div, div_le_iff₀ (by linarith : 0 < 1 - rank (1-J/a) p)]
        change 1 ≤ (1+2*x)*(1-x)
        nlinarith [mul_nonneg hx₀ (sub_nonneg.mpr hx₁)]
      _ ≤ 2 * exp J * (1 / (p:ℝ)) + 1 := by
        rw [mul_one_div, mul_div_assoc]
        change x ≤ _ at hx
        linarith
      _ ≤ _ := add_one_le_exp _

theorem band_count {v : ℕ} {θ ε : ℝ} (ha : 0 < a) (hJ : 20 ≤ J)
    (hk : J/a ≤ 3/5) (ht : θ ≤ 1)
    (hp : ∀ p ∈ ps, exp (a*(1-4/J)) ≤ (p:ℝ) ∧ (p:ℝ) ≤ exp a)
    (hcost : 2 * exp J * (∑ p ∈ ps, 1 / (p:ℝ)) ≤ (v:ℝ)*a*ε/4) :
    let D := bandProducts ps ⌊(1-θ)*(v:ℝ)⌋₊
    (D.card:ℝ) ≤ ((exp a)^v) ^ ((1-θ)*(1-J/a)+ε/4) := by
  let ℓ := ⌊(1-θ)*(v:ℝ)⌋₊
  let β := 1-J/a
  let U := ((exp a)^ℓ)^β
  intro D
  have hu : 0 < U := Real.rpow_pos_of_pos (by positivity) _
  have hb : 0 < β := by unfold β; linarith
  have hc : (D.toList.length:ℝ) ≤ U * Shell.Rankin.euler ps.toList (rank β) := by
    apply Shell.Rankin.count_le _ _ ℓ _ _ D.nodup_toList
    · intro d hd
      obtain ⟨g,hg,rfl⟩ := mem_image.mp (mem_toList.mp hd)
      refine ⟨List.ofFn g, by simp [ℓ], ?_, Fin.prod_ofFn g⟩
      intro p h
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
      exact mem_toList.mpr (Fintype.mem_piFinset.mp hg i)
    · simp [rank]
    · intro m n
      rw [rank, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)]
      rfl
    · intro p h
      obtain ⟨h₁,h₂⟩ := local_factor ha hJ hk (hp p (mem_toList.mp h))
      exact ⟨Real.rpow_nonneg (Nat.cast_nonneg _) _,
        (h₁.trans h₂).trans_lt (by norm_num)⟩
    · exact hu.le
    · intro d hd
      obtain ⟨g,hg,rfl⟩ := mem_image.mp (mem_toList.mp hd)
      have hg' (i : Fin ℓ) := hp (g i) (Fintype.mem_piFinset.mp hg i)
      have hd₀ : 0 < ((∏ i, g i : ℕ):ℝ) := by
        rw [Nat.cast_prod]
        exact prod_pos (fun i _ => (exp_pos _).trans_le (hg' i).1)
      rw [rank, Real.rpow_neg hd₀.le, ← div_eq_mul_inv,
        le_div_iff₀ (Real.rpow_pos_of_pos hd₀ _), one_mul]
      apply Real.rpow_le_rpow hd₀.le _ hb.le
      rw [Nat.cast_prod]
      simpa using prod_le_prod₀ (s := univ) (f := fun i => (g i:ℝ))
        (fun _ _ => Nat.cast_nonneg _) (fun i _ => (hg' i).2)
  rw [length_toList] at hc
  refine hc.trans ((mul_le_mul_of_nonneg_left (band_euler_bound ha hJ hk hp) hu.le).trans ?_)
  unfold U
  rw [rpow_def_of_pos (by positivity), log_pow, log_exp, ← exp_add,
    rpow_def_of_pos (by positivity), log_pow, log_exp, exp_le_exp]
  have hℓ : (ℓ:ℝ) ≤ (1-θ)*(v:ℝ) :=
    Nat.floor_le (mul_nonneg (sub_nonneg.mpr ht) (Nat.cast_nonneg _))
  have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hℓ ha.le) hb.le
  unfold β at *
  linarith only [h,hcost]

end ShellAnalysis.V08
