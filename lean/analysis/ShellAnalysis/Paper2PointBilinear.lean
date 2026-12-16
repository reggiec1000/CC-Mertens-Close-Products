import ShellAnalysis.Paper2PointData

/-! # Paper 2, §6. Bilinear groups with a moving cutoff

Extending the outer square to all d ≤ Q leaves the condition dm ≤ X
inside the sum. After expansion each pair has its own initial interval
of d, so the geometric sum bound must be uniform in its upper limit. -/
noncomputable section
namespace ShellAnalysis.Paper2
open Finset V08

private theorem point_expand (D M : Finset ℕ) (z : ℕ → ℕ → ℂ) :
    (∑ d ∈ D, ‖∑ m ∈ M, z d m‖^2) ≤
      ∑ m ∈ M, ∑ n ∈ M, ‖∑ d ∈ D, z d m * star (z d n)‖ := by
  let F (p : ℕ × ℕ) (d : ℕ) := z d p.1 * star (z d p.2)
  have h (d : ℕ) : (↑(‖∑ m ∈ M, z d m‖^2) : ℂ) = ∑ p ∈ M ×ˢ M, F p d := by
    rw [Complex.sq_norm,← Complex.mul_conj,map_sum,Finset.sum_mul,sum_product]
    refine sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]
    exact sum_congr rfl fun n _ => by simp only [F,Complex.star_def]
  have hsum : (↑(∑ d ∈ D, ‖∑ m ∈ M, z d m‖^2 : ℝ) : ℂ) =
      ∑ p ∈ M ×ˢ M, ∑ d ∈ D, F p d := by
    rw [Complex.ofReal_sum]
    simp_rw [h]
    rw [sum_comm]
  have ht := norm_sum_le (M ×ˢ M) (fun p => ∑ d ∈ D, F p d)
  rw [← hsum,Complex.norm_real,Real.norm_of_nonneg (sum_nonneg (fun _ _ => sq_nonneg _)),
    sum_product] at ht
  exact ht

private def pointTerm (X θ : ℝ) (b : ℕ → ℂ) (d m : ℕ) : ℂ :=
  if (d:ℝ)*m ≤ X then b m * pointWave θ d m else 0

private def pointEnd (X Q : ℝ) (m n : ℕ) : ℕ :=
  min ⌊Q⌋₊ (min ⌊X/(m:ℝ)⌋₊ ⌊X/(n:ℝ)⌋₊)

private theorem point_pair {X : ℝ} (hx : 0 < X) (Q θ : ℝ) {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) {b : ℕ → ℂ} (hb : ∀ t, ‖b t‖ ≤ 1) :
    ‖∑ d ∈ Icc 1 ⌊Q⌋₊, pointTerm X θ b d m * star (pointTerm X θ b d n)‖ ≤
      ‖∑ d ∈ Icc 1 (pointEnd X Q m n), pointWave θ d m * star (pointWave θ d n)‖ := by
  have hm₀ := (Nat.cast_pos.mpr hm : (0:ℝ) < m)
  have hn₀ := (Nat.cast_pos.mpr hn : (0:ℝ) < n)
  have he : Icc 1 (pointEnd X Q m n) =
      (Icc 1 ⌊Q⌋₊).filter fun d : ℕ => (d:ℝ)*m ≤ X ∧ (d:ℝ)*n ≤ X := by
    ext d
    simp only [mem_Icc,mem_filter,pointEnd,le_min_iff,
      Nat.le_floor_iff (div_nonneg hx.le hm₀.le),Nat.le_floor_iff (div_nonneg hx.le hn₀.le),
      le_div_iff₀ hm₀,le_div_iff₀ hn₀,and_assoc]
  have ht : (∑ d ∈ Icc 1 ⌊Q⌋₊, pointTerm X θ b d m * star (pointTerm X θ b d n)) =
      b m * star (b n) * ∑ d ∈ Icc 1 (pointEnd X Q m n),
        pointWave θ d m * star (pointWave θ d n) := by
    rw [he,sum_filter,mul_sum]
    refine sum_congr rfl fun d _ => ?_
    by_cases hm' : (d:ℝ)*m ≤ X <;> by_cases hn' : (d:ℝ)*n ≤ X <;>
      simp [pointTerm,hm',hn']
    ring
  rw [ht,norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (by
    rw [norm_mul,norm_star]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hb m)).trans (hb n))

theorem point_bilinear_sq {X Q θ V : ℝ} (hx : 0 < X) (hq : 1 ≤ Q)
    (D M : Finset ℕ) (hd : ∀ d ∈ D, 1 ≤ d ∧ (d:ℝ) ≤ Q)
    (hm : ∀ m ∈ M, 0 < m) {f b : ℕ → ℂ}
    (hf : ∀ n, ‖f n‖ ≤ 1) (hb : ∀ n, ‖b n‖ ≤ 1)
    (hk : ∀ (m : ℕ) (N : ℕ → ℕ), (∀ n, (N n:ℝ) ≤ Q) →
      (∑ n ∈ M, ‖∑ d ∈ Icc 1 (N n), pointWave θ d m * star (pointWave θ d n)‖) ≤ V) :
    ‖pointBilinear X θ D M f b‖^2 ≤ D.card * ((M.card:ℝ)*V) := by
  let z := pointTerm X θ b
  let w (d : ℕ) := ∑ m ∈ M, z d m
  have h₁ : ‖pointBilinear X θ D M f b‖ ≤ ∑ d ∈ D, ‖w d‖ := by
    refine (norm_sum_le D (fun d => f d * w d)).trans (sum_le_sum fun d _ => ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hf d)
  have h₂ := sum_mul_sq_le_sq_mul_sq D (fun _ => (1:ℝ)) (fun d => ‖w d‖)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at h₂
  refine ((pow_le_pow_left₀ (norm_nonneg _) h₁ 2).trans h₂).trans ?_
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have hs : D ⊆ Icc 1 ⌊Q⌋₊ := fun d hd' =>
    mem_Icc.mpr ⟨(hd d hd').1,Nat.le_floor (hd d hd').2⟩
  refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)).trans ?_
  refine (point_expand _ M z).trans ?_
  calc
    _ ≤ ∑ _m ∈ M, V := by
      refine sum_le_sum fun m h => ?_
      refine le_trans (sum_le_sum fun n h' =>
        point_pair hx Q θ (hm m h) (hm n h') hb) ?_
      exact hk m (pointEnd X Q m) (fun n =>
        (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le (zero_le_one.trans hq)))
    _ = _ := by rw [sum_const,nsmul_eq_mul]

end ShellAnalysis.Paper2
