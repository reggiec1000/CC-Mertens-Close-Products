import ShellAnalysis.EnergyBands07

/-! # Total incidence of short products with signed differences (§3–§4)

Count each modulus separately. A nonzero signed multiple in [-X,X] is
specified by a sign and a positive integer at most X/d. The lower bound
on every modulus comes from the lower endpoint of the prime band.
-/

noncomputable section
namespace ShellAnalysis.V08
open Real Finset ShellAnalysis.V07

theorem bandProduct_size {ps : Finset ℕ} {n v : ℕ} {a J : ℝ}
    (hp : ∀ p ∈ ps, exp (a*(1-4/J)) ≤ (p:ℝ) ∧ (p:ℝ) ≤ exp a)
    (hn : n ∈ bandProducts ps v) :
    exp (a*(1-4/J)) ^ v ≤ (n:ℝ) ∧ (n:ℝ) ≤ exp a ^ v := by
  obtain ⟨p,h,rfl⟩ := mem_image.mp hn
  have hi (i : Fin v) := hp (p i) (Fintype.mem_piFinset.mp h i)
  rw [Nat.cast_prod]
  constructor
  · simpa using prod_le_prod₀ (s := univ)
      (fun _ _ => (exp_pos (a*(1-4/J))).le) (fun i _ => (hi i).1)
  · simpa using prod_le_prod₀ (s := univ)
      (fun i _ => Nat.cast_nonneg (p i)) (fun i _ => (hi i).2)

private theorem gap_abs {A : Finset ℕ} {t : ℤ} {X : ℝ}
    (hA : ∀ n ∈ A, (n:ℝ) ≤ X) (ht : t ∈ gaps A) : t ≠ 0 ∧ |(t:ℝ)| ≤ X := by
  obtain ⟨ht₀,h⟩ := mem_erase.mp ht
  refine ⟨ht₀, ?_⟩
  obtain ⟨⟨m,n⟩,hmn,rfl⟩ := mem_image.mp h
  obtain ⟨hm,hn⟩ := mem_product.mp hmn
  simp only [gap, Int.cast_sub, Int.cast_natCast]
  exact abs_le.mpr ⟨by linarith [hA m hm, Nat.cast_nonneg (α := ℝ) n],
    by linarith [hA n hn, Nat.cast_nonneg (α := ℝ) m]⟩

theorem multiple_count {A : Finset ℕ} {X : ℝ} {d : ℕ}
    (hX : 0 ≤ X) (hA : ∀ n ∈ A, (n:ℝ) ≤ X) (hd : 0 < (d:ℝ)) :
    (((gaps A).filter fun t => (d:ℤ) ∣ t).card:ℝ) ≤ 2*(X/d) := by
  let B := Icc 1 ⌊X / d⌋₊
  let f : ℕ → ℤ := fun j => (d:ℤ)*j
  have hsub : ((gaps A).filter fun t => (d:ℤ) ∣ t) ⊆
      B.image f ∪ B.image (fun j => -f j) := by
    intro t ht
    obtain ⟨hg, z, rfl⟩ := mem_filter.mp ht
    obtain ⟨hne,hbound⟩ := gap_abs hA hg
    have hz : z ≠ 0 := right_ne_zero_of_mul hne
    have hzB : z.natAbs ∈ B := by
      apply mem_Icc.mpr
      refine ⟨Int.natAbs_pos.mpr hz, Nat.le_floor ((le_div_iff₀ hd).mpr ?_)⟩
      rw [Int.cast_mul, Int.cast_natCast, abs_mul, abs_of_pos hd] at hbound
      rwa [Nat.cast_natAbs, Int.cast_abs, mul_comm]
    rcases le_total 0 z with hz'|hz'
    · exact mem_union.mpr (.inl (mem_image.mpr ⟨_, hzB, by simp [f, abs_of_nonneg hz']⟩))
    · exact mem_union.mpr (.inr (mem_image.mpr ⟨_, hzB, by simp [f, abs_of_nonpos hz']⟩))
  have hc : (((gaps A).filter fun t => (d:ℤ) ∣ t).card) ≤ B.card+B.card :=
    (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))
  have hb : (B.card:ℝ) ≤ X/d := by
    simpa [B] using (Nat.floor_le (show 0 ≤ X/d by positivity))
  have hc' : ((((gaps A).filter fun t => (d:ℤ) ∣ t).card):ℝ) ≤ (B.card:ℝ)+B.card := by
    exact_mod_cast hc
  linarith

/-- Reorder the count to place the moduli outside the sum. -/
theorem incidence_swap (D A : Finset ℕ) :
    (∑ t ∈ gaps A, incidence D t) =
    ∑ d ∈ D, (((gaps A).filter fun t => (d:ℤ) ∣ t).card:ℝ) := by
  have count {α : Type} (s : Finset α) (p : α → Prop) [DecidablePred p] :
      ((s.filter p).card:ℝ) = ∑ x ∈ s, if p x then (1:ℝ) else 0 := by
    rw [← sum_filter]
    simp
  simp only [incidence, count]
  rw [sum_comm]

theorem total_incidence {ps : Finset ℕ} {v : ℕ} {J a θ ε k : ℝ}
    (ha : 0 < a) (hJ : 20 ≤ J) (ht : 0 < θ) (ht' : θ ≤ 1) (_he : 0 ≤ ε)
    (h1 : 4/J ≤ ε/4) (h2 : 1 ≤ (v:ℝ)*ε/4) (h3 : log 2 ≤ (v:ℝ)*a*ε/4)
    (hp : ∀ p ∈ ps, exp (a*(1-4/J)) ≤ (p:ℝ) ∧ (p:ℝ) ≤ exp a) :
    let D := bandProducts ps ⌊(1-θ)*(v:ℝ)⌋₊
    let X := (exp a)^v
    (D.card:ℝ) ≤ X ^ ((1-θ)*(1-k)+ε/4) →
    (∑ t ∈ gaps (bandProducts ps v), incidence D t) ≤ X ^ (1-k*(1-θ)+ε) := by
  intro D X hcard
  let ℓ := ⌊(1-θ)*(v:ℝ)⌋₊
  have hX : 0 < X := by unfold X; positivity
  have hv : 0 ≤ (v:ℝ) := Nat.cast_nonneg _
  have hℓ : (ℓ:ℝ) ≤ v :=
    (Nat.floor_le (mul_nonneg (sub_nonneg.mpr ht') hv)).trans
      (mul_le_of_le_one_left hv (by linarith))
  have hlo : (v:ℝ)*(1-θ-ε/2) ≤ (ℓ:ℝ)*(1-4/J) := by
    have hJ₀ : 0 < J := by linarith
    have hmul : (ℓ:ℝ)*(4/J) ≤ (v:ℝ)*(ε/4) :=
      mul_le_mul hℓ h1 (by positivity) hv
    have hfloor : (1-θ)*(v:ℝ) < (ℓ:ℝ)+1 := Nat.lt_floor_add_one _
    linarith
  have hdmin (d : ℕ) (hd : d ∈ D) : X ^ (1-θ-ε/2) ≤ (d:ℝ) := by
    refine le_trans ?_ (bandProduct_size hp hd).1
    rw [Real.rpow_def_of_pos hX]
    unfold X
    rw [Real.log_pow, Real.log_exp, ← Real.exp_natCast_mul, Real.exp_le_exp]
    change (v:ℝ)*a*(1-θ-ε/2) ≤ (ℓ:ℝ)*(a*(1-4/J))
    linarith [mul_le_mul_of_nonneg_left hlo ha.le]
  have htwo : 2 ≤ X ^ (ε/4) := by
    rw [Real.rpow_def_of_pos hX, ← Real.log_le_iff_le_exp (by norm_num : (0:ℝ)<2)]
    unfold X
    rw [Real.log_pow, Real.log_exp]
    linarith
  have hA (n : ℕ) (hn : n ∈ bandProducts ps v) : (n:ℝ) ≤ X := (bandProduct_size hp hn).2
  have hterm (d : ℕ) (hd : d ∈ D) :
      (((gaps (bandProducts ps v)).filter fun t => (d:ℤ) ∣ t).card:ℝ) ≤
          X ^ (ε/4)*(X^ (1:ℝ) / X ^ (1-θ-ε/2)) := by
    have hlb := hdmin d hd
    have hd₀ : 0 < (d:ℝ) := lt_of_lt_of_le (by positivity) hlb
    rw [Real.rpow_one]
    refine (multiple_count hX.le hA hd₀).trans ?_
    exact mul_le_mul htwo (div_le_div_of_nonneg_left hX.le (by positivity) hlb)
      (by positivity) (by positivity)
  rw [incidence_swap]
  refine (sum_le_sum hterm).trans ?_
  rw [sum_const, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans ?_
  rw [← Real.rpow_sub hX, ← Real.rpow_add hX, ← Real.rpow_add hX]
  exact le_of_eq (congrArg (fun y : ℝ => X ^ y) (by ring))

end ShellAnalysis.V08
