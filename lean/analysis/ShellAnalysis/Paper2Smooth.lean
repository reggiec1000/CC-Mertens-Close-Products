import ShellAnalysis.Paper2Data
import ShellAnalysis.Proposition08

/-!
# Paper 2, Corollary 3 on the interval used by Paper 1

Theorem 2 takes care of divisor-closed sets. Here we prove that the actual
set of smooth integers is divisor-closed, construct a divisor near √X, and
convert a saving relative to X into a saving relative to the cube of Ψ.
-/
noncomputable section
namespace ShellAnalysis.Paper2
open Real Filter Finset V08

/-- The part of the smooth-number count in Lemma 2.4 used here.
The error is uniform on the compact interval [3/2,3]. -/
def SmoothCount : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop, ∀ P : ℝ, 1 < P →
    3/2 ≤ log P / log (log X) → log P / log (log X) ≤ 3 →
    let α := 1 - log (log X) / log P
    X ^ (α-ε) ≤ (psi X P:ℝ) ∧
    ∀ U : ℝ, 1 ≤ U → U ≤ X → (psi U P:ℝ) ≤ U^α * X^ε

theorem smooth_closed {X P : ℝ} {n d : ℕ} (hn : SmoothTo X P n) (hd : d ∣ n) :
    SmoothTo X P d :=
  ⟨Nat.pos_of_dvd_of_pos hd hn.1, (Nat.cast_le.mpr (Nat.le_of_dvd hn.1 hd)).trans hn.2.1,
    fun p hp h => hn.2.2 p hp (h.trans hd)⟩

theorem smooth_filter {X U : ℝ} (h : U ≤ X) (P : ℝ) :
    ((smoothNumbers X P).filter fun n : ℕ => (n:ℝ) ≤ U) = smoothNumbers U P := by
  ext n
  simp only [mem_filter, mem_smoothNumbers, SmoothTo]
  exact ⟨fun ⟨⟨h₁,_,h₃⟩,hu⟩ => ⟨h₁,hu,h₃⟩,
    fun ⟨h₁,hu,h₃⟩ => ⟨⟨h₁,hu.trans h,h₃⟩,hu⟩⟩

/-- Take the largest divisor up to the cutoff. Multiplying by any
prime in the remaining quotient crosses the cutoff. -/
theorem smooth_divisor {X P Y : ℝ} {n : ℕ} (hn : SmoothTo X P n)
    (hY : 1 ≤ Y) (hlt : Y < (n:ℝ)) :
    ∃ d : ℕ, d ∣ n ∧ Y < (d:ℝ)*P ∧ (d:ℝ) ≤ Y := by
  let s := (range (n+1)).filter (fun d : ℕ => d ∣ n ∧ (d:ℝ) ≤ Y)
  have hmem (d : ℕ) (hd : d ∣ n) (h : (d:ℝ) ≤ Y) : d ∈ s :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd hn.1 hd)), hd, h⟩
  have hs : s.Nonempty := ⟨1,hmem 1 (one_dvd _) (by simpa using hY)⟩
  let d := s.max' hs
  obtain ⟨_,hd,hdY⟩ := mem_filter.mp (s.max'_mem hs)
  change d ∣ n at hd
  change (d:ℝ) ≤ Y at hdY
  refine ⟨d,hd,?_,hdY⟩
  obtain ⟨q,hq⟩ := hd
  have hne : q ≠ 1 := by
    intro h
    rw [h,mul_one] at hq
    exact hlt.not_ge (hq ▸ hdY)
  obtain ⟨p,hprime,hdiv⟩ := Nat.exists_prime_and_dvd hne
  have hdp : d*p ∣ n := by rw [hq]; exact Nat.mul_dvd_mul_left d hdiv
  have hpP := hn.2.2 p hprime (dvd_trans (dvd_mul_left _ _) hdp)
  by_contra! h
  have hd' : d*p ∈ s := hmem _ hdp (by
    rw [Nat.cast_mul]
    exact (mul_le_mul_of_nonneg_left hpP (Nat.cast_nonneg _)).trans h)
  have hle : d*p ≤ d := s.le_max' _ hd'
  have hd₀ : 0 < d := Nat.pos_of_dvd_of_pos (Dvd.intro q hq.symm) hn.1
  exact (show d < d*p by simpa using Nat.mul_lt_mul_of_pos_left hprime.one_lt hd₀).not_ge hle

theorem smooth_divisor_near_sqrt {X P η : ℝ} {n : ℕ} (hX : 1 ≤ X) (hP : P ≤ X^η)
    (hn : SmoothTo X P n) (hlt : X^(1/2:ℝ) < (n:ℝ)) :
    ∃ d : ℕ, d ∣ n ∧ X^((1:ℝ)/2-η) < (d:ℝ) ∧ (d:ℝ) ≤ X^(1/2:ℝ) := by
  have h₀ := zero_lt_one.trans_le hX
  obtain ⟨d,hd,hl,hu⟩ := smooth_divisor hn (Real.one_le_rpow hX (by norm_num)) hlt
  refine ⟨d,hd,?_,hu⟩
  rw [Real.rpow_sub h₀, div_lt_iff₀ (Real.rpow_pos_of_pos h₀ _)]
  exact hl.trans_le (mul_le_mul_of_nonneg_left hP (Nat.cast_nonneg _))

theorem eventual_small_prime_cutoff {η : ℝ} (he : 0 < η) :
    ∀ᶠ X : ℝ in atTop, ∀ P : ℝ, 1 < P → log P / log (log X) ≤ 3 → P ≤ X^η := by
  filter_upwards [tendsto_log_atTop.eventually_gt_atTop 1, eventually_gt_atTop (0:ℝ),
    tendsto_log_atTop.eventually (isLittleO_log_id_atTop.bound (show 0 < η/3 by positivity))]
    with X hL hX hsmall
  have hll := log_pos hL
  have hl := zero_lt_one.trans hL
  simp only [id_eq, Real.norm_of_nonneg hl.le, Real.norm_of_nonneg hll.le] at hsmall
  intro P hp hu
  rw [Real.rpow_def_of_pos hX, ← Real.log_le_iff_le_exp (zero_lt_one.trans hp)]
  linarith only [(div_le_iff₀ hll).mp hu,hsmall]

theorem smooth_input (hd : DivisorClosed) (hc : SmoothCount) : SmoothInput := by
  obtain ⟨η,ρ,hη,hρ,hDiv⟩ := hd
  refine ⟨ρ/2,by positivity,?_⟩
  intro ε he
  let δ := min η (min (ρ/6) (ε/6))
  have hδ : 0 < δ := by unfold δ; positivity
  have hdη : δ ≤ η := min_le_left _ _
  have hdρ : δ ≤ ρ/6 := (min_le_right _ _).trans (min_le_left _ _)
  have hdε : δ ≤ ε/6 := (min_le_right _ _).trans (min_le_right _ _)
  filter_upwards [hDiv,hc δ hδ,eventual_small_prime_cutoff hη, eventually_ge_atTop (1:ℝ),
    tendsto_log_atTop.eventually_gt_atTop 1] with X hD hC hsmall hX hL
  intro P hp hl hu
  have hX₀ := zero_lt_one.trans_le hX
  have hp₀ := log_pos hp
  have hll := log_pos hL
  let α := 1-log (log X)/log P
  have ha : 1/3 ≤ α := by
    unfold α
    have h : log (log X)/log P ≤ 2/3 := (div_le_iff₀ hp₀).mpr
      (by linarith only [(le_div_iff₀ hll).mp hl])
    linarith only [h]
  have ha' : α ≤ 2/3 := by
    unfold α
    have h : 1/3 ≤ log (log X)/log P := (le_div_iff₀ hp₀).mpr
      (by linarith only [(div_le_iff₀ hll).mp hu])
    linarith only [h]
  obtain ⟨hlo,hup⟩ := hC P hp hl hu
  constructor
  · intro A hA
    have hE : V07.energy A ≤ X ^ (3*α-ρ) := by
      apply hD α ha ha' (smoothNumbers X P) A
      · intro n hn
        exact ⟨(mem_smoothNumbers.mp hn).1,(mem_smoothNumbers.mp hn).2.1⟩
      · intro n hn d hd
        exact mem_smoothNumbers.mpr (smooth_closed (mem_smoothNumbers.mp hn) hd)
      · intro U h₁ h₂
        rw [smooth_filter h₂]
        exact (hup U h₁ h₂).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hX hdη) (by positivity))
      · exact fun n hn => mem_smoothNumbers.mpr (hA n hn)
      · exact fun n hn ht => smooth_divisor_near_sqrt hX (hsmall P hp hu) (hA n hn) ht
    refine hE.trans (le_trans ?_ (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Real.rpow_nonneg hX₀.le _) hlo 3) (Real.rpow_nonneg hX₀.le _)))
    rw [← Real.rpow_mul_natCast hX₀.le, ← Real.rpow_add hX₀]
    apply Real.rpow_le_rpow_of_exponent_le hX
    change 3*α-ρ ≤ (α-δ)*(↑(3:ℕ):ℝ) + -(ρ/2)
    push_cast
    linarith only [hdρ]
  · refine (hup X hX le_rfl).trans ?_
    rw [← Real.rpow_add hX₀]
    exact Real.rpow_le_rpow_of_exponent_le hX (add_le_add le_rfl hdε)

/-- Corollary 3 for the interval required by Paper 1, including all subsets. -/
theorem corollary3 (hd : DivisorClosed) (hc : SmoothCount) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ X : ℝ in atTop, ∀ P : ℝ, 1 < P →
      3/2 ≤ log P / log (log X) → log P / log (log X) ≤ 3 →
      ∀ A : Finset ℕ, (∀ n ∈ A, SmoothTo X P n) →
        V07.energy A ≤ (psi X P:ℝ)^3 * X^(-ρ) := by
  obtain ⟨ρ,hr,h⟩ := smooth_input hd hc
  refine ⟨ρ,hr,?_⟩
  filter_upwards [h 1 zero_lt_one] with X hx
  exact fun P hp hl hu => (hx P hp hl hu).1

end ShellAnalysis.Paper2
