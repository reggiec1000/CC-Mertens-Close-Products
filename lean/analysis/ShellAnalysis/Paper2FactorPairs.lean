import ShellAnalysis.Paper2FactorRange

/-! # Paper 2, §6. Exact reindexing by the first crossing

For a given group the sets of possible left and right factors are
independent. Their only joint restriction is the original cutoff dm ≤ X.
Uniqueness is inherited from the stopping rule with q=1. -/
noncomputable section
namespace ShellAnalysis.Paper2
open Finset V08
open scoped Classical

variable {X P Q : ℝ}

def factorBig (X P Q : ℝ) :=
  (smoothNumbers X P).filter (fun n : ℕ => Q/P ≤ (n:ℝ))

theorem factor_rows_iff (hp : 1 ≤ P) (hpq : P < Q) (z : ℕ × ℕ) (d m : ℕ) :
    z ∈ factorGroups X P ∧ (d,m) ∈ factorRows X P Q z ↔
      d*m ∈ factorBig X P Q ∧ localPrefix (d*m) d ∧
        stopped (Q/P) 1 d ∧ factorLabel d = z := by
  have hp₀ := zero_lt_one.trans_le hp
  have hq₀ := hp₀.trans hpq
  constructor
  · intro hz
    obtain ⟨hpair,hX⟩ := mem_filter.mp hz.2
    obtain ⟨hd,hm⟩ := mem_product.mp hpair
    obtain ⟨hd',hd₁,hstop,he⟩ := mem_filter.mp hd
    obtain ⟨hm',ht⟩ := mem_filter.mp hm
    subst z
    have hds := mem_smoothNumbers.mp hd'
    have hms := mem_smoothNumbers.mp hm'
    have hn : SmoothTo X P (d*m) := by
      refine ⟨Nat.mul_pos hds.1 hms.1,by rwa [Nat.cast_mul],?_⟩
      intro p hprime hdiv
      exact (hprime.dvd_mul.mp hdiv).elim (hds.2.2 p hprime) (hms.2.2 p hprime)
    have hBd : Q/P ≤ (d:ℝ) := by simpa using hstop.1
    have hdle : d ≤ d*m := Nat.le_mul_of_pos_right d hms.1
    exact ⟨mem_filter.mpr ⟨mem_smoothNumbers.mpr hn,hBd.trans (Nat.cast_le.mpr hdle)⟩,
      (factor_prefix hd₁ hms.1).mpr ht,hstop,rfl⟩
  · rintro ⟨hbig,hpre,hstop,rfl⟩
    have hn := mem_smoothNumbers.mp (mem_filter.mp hbig).1
    have hd := smooth_closed hn (dvd_mul_right d m)
    have hm := smooth_closed hn (dvd_mul_left m d)
    obtain ⟨hd₁,hBd,hdQ⟩ := factor_crossing hd ((one_lt_div hp₀).mpr hpq) hstop
    rw [div_mul_cancel₀ _ hp₀.ne'] at hdQ
    have hX := hn.2.1
    rw [Nat.cast_mul] at hX
    have hM : (m:ℝ) ≤ X*P/Q := by
      apply (le_div_iff₀ hq₀).mpr
      linarith only [mul_le_mul_of_nonneg_left ((div_le_iff₀ hp₀).mp hBd)
        (Nat.cast_nonneg (α := ℝ) m),mul_le_mul_of_nonneg_right hX hp₀.le]
    refine ⟨factor_group_mem hd₁ hd,mem_filter.mpr ⟨mem_product.mpr ⟨?_,?_⟩,hX⟩⟩
    · exact mem_filter.mpr ⟨mem_smoothNumbers.mpr ⟨hd.1,hdQ,hd.2.2⟩,hd₁,hstop,rfl⟩
    · exact mem_filter.mpr ⟨mem_smoothNumbers.mpr ⟨hm.1,hM,hm.2.2⟩,
        (factor_prefix hd₁ hm.1).mp hpre⟩

theorem factor_reindex (hp : 1 ≤ P) (hpq : P < Q) (X : ℝ) (f : ℕ → ℂ) :
    (∑ z ∈ factorGroups X P, ∑ t ∈ factorRows X P Q z, f (t.1*t.2)) =
      ∑ n ∈ factorBig X P Q, f n := by
  refine (sum_sigma (σ := fun _ : ℕ × ℕ => ℕ × ℕ) (factorGroups X P) (factorRows X P Q)
    (fun z => f (z.2.1*z.2.2))).symm.trans ?_
  refine sum_bij (fun z _ => z.2.1*z.2.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨z,d,m⟩ h
    exact ((factor_rows_iff hp hpq z d m).mp (mem_sigma.mp h)).1
  · rintro ⟨z,d,m⟩ h ⟨w,e,l⟩ h' he
    change d*m = e*l at he
    obtain ⟨hn,hd,hs,rfl⟩ := (factor_rows_iff hp hpq z d m).mp (mem_sigma.mp h)
    obtain ⟨_,he',ht,rfl⟩ := (factor_rows_iff hp hpq w e l).mp (mem_sigma.mp h')
    rw [← he] at he'
    have hpos := (mem_smoothNumbers.mp (mem_filter.mp hn).1).1
    have hde := local_stop_unique hpos hd hs he' ht
    subst e
    have hml := Nat.eq_of_mul_eq_mul_left hd.2 he
    subst l
    rfl
  · intro n hn
    obtain ⟨hs,hB⟩ := mem_filter.mp hn
    have hn₀ := (mem_smoothNumbers.mp hs).1
    obtain ⟨d,hd,ht⟩ := local_stop_exists (B := Q/P) hn₀ (Nat.zero_lt_one)
      (by simpa using hB)
    obtain ⟨m,rfl⟩ := localPrefix_dvd hn₀ hd
    exact ⟨⟨factorLabel d,d,m⟩,mem_sigma.mpr
      ((factor_rows_iff hp hpq _ _ _).mpr ⟨hn,hd,ht,rfl⟩),rfl⟩

theorem factor_row_sum (X P Q θ : ℝ) (z : ℕ × ℕ) {c : ℕ → ℂ} (hm : PointMult c) :
    (∑ t ∈ factorRows X P Q z, c (t.1*t.2)*pointWave θ t.1 t.2) =
      pointBilinear X θ (factorLeft P Q z) (factorRight X P Q z)
        (fun d => c (d/z.1^z.2)) (fun m => c (z.1^z.2*m)) := by
  rw [factorRows,sum_filter,sum_product,pointBilinear]
  refine sum_congr rfl ?_
  intro d hd
  obtain ⟨_,hd₁,_,he⟩ := mem_filter.mp hd
  subst z
  rw [mul_sum]
  refine sum_congr rfl ?_
  intro m h
  obtain ⟨hs,ht⟩ := mem_filter.mp h
  have hm₀ := (mem_smoothNumbers.mp hs).1
  by_cases hx : (d:ℝ)*m ≤ X
  · simp only [hx,ite_true]
    rw [factor_multiplicative hm hd₁ hm₀ ht]
    exact mul_assoc _ _ _
  · simp [hx]

theorem point_split {X P Q : ℝ} (hx : 64 ≤ X) (hp : 1 ≤ P) (hpq : P < Q)
    (_hmax : Q ≤ 3*Real.sqrt X) (θ : ℝ) {c : ℕ → ℂ}
    (hc : ∀ n, ‖c n‖ ≤ 1) (hm : PointMult c) {K : ℝ} (hk : 0 ≤ K)
    (hbil : ∀ D M : Finset ℕ, D ⊆ smoothNumbers Q P → M ⊆ smoothNumbers (X*P/Q) P →
      ∀ f b : ℕ → ℂ, (∀ n, ‖f n‖ ≤ 1) → (∀ n, ‖b n‖ ≤ 1) →
        ‖pointBilinear X θ D M f b‖ ≤ K) :
    ‖trigPoly (smoothNumbers X P) c θ‖ ≤
      (psi Q P:ℝ) + (P+1)*(2*Real.log X+2)*K := by
  let small := (smoothNumbers X P).filter (fun n : ℕ => ¬ Q/P ≤ (n:ℝ))
  have hsub : small ⊆ smoothNumbers Q P := by
    intro n hn
    obtain ⟨hs,hlt⟩ := mem_filter.mp hn
    have h := mem_smoothNumbers.mp hs
    exact mem_smoothNumbers.mpr ⟨h.1,(lt_of_not_ge hlt).le.trans
      (div_le_self (zero_le_one.trans (hp.trans hpq.le)) hp),h.2.2⟩
  have hsmall := (trigPoly_norm small hc θ).trans (Nat.cast_le.mpr (card_le_card hsub))
  have he : trigPoly (smoothNumbers X P) c θ =
      trigPoly (factorBig X P Q) c θ + trigPoly small c θ := by
    unfold trigPoly factorBig small
    exact (sum_filter_add_sum_filter_not _ (fun n : ℕ => Q/P ≤ (n:ℝ)) _).symm
  rw [he,add_comm (psi Q P:ℝ)]
  refine (norm_add_le _ _).trans (add_le_add ?_ hsmall)
  unfold trigPoly
  rw [← factor_reindex hp hpq X]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _z ∈ factorGroups X P, K := by
      apply sum_le_sum
      intro z _
      change ‖∑ t ∈ factorRows X P Q z, c (t.1*t.2)*pointWave θ t.1 t.2‖ ≤ K
      rw [factor_row_sum X P Q θ z hm]
      exact hbil (factorLeft P Q z) (factorRight X P Q z) (filter_subset _ _)
        (filter_subset _ _) (fun d => c (d/z.1^z.2)) (fun m => c (z.1^z.2*m))
        (fun _ => hc _) (fun _ => hc _)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (factor_groups_card hx hp) hk

end ShellAnalysis.Paper2
