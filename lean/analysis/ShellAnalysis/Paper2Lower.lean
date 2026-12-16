import ShellAnalysis.Paper2Smooth
import Mathlib.NumberTheory.Chebyshev

/-!
# Paper 2, Lemma 2.4, lower bound for the smooth count

Ordered tuples of primes are easier to count than subsets. Bounding their
multiplicity by v^v suffices because v log P ≤ log X. We use Chebyshev's
lower bound for the prime count and do not assume the prime number theorem.
-/
noncomputable section
namespace ShellAnalysis.Paper2
open Real Filter Finset V07 V08

/-- The upper estimate alone from Lemma 2.4 on the required interval. -/
def SmoothUpper : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop, ∀ P : ℝ, 1 < P →
    3/2 ≤ log P / log (log X) → log P / log (log X) ≤ 3 →
    ∀ U : ℝ, 1 ≤ U → U ≤ X → (psi U P:ℝ) ≤ U^(1-log (log X)/log P)*X^ε

private theorem tuple_count {ps : Finset ℕ} {v : ℕ} {X P : ℝ}
    (hp : ∀ p ∈ ps, Nat.Prime p ∧ (p:ℝ) ≤ P) (hv : P^v ≤ X) :
    ps.card^v ≤ psi X P * v^v := by
  let A := bandProducts ps v
  have hsub : A ⊆ smoothNumbers X P := by
    intro n hn
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hn
    have h (i : Fin v) := hp (g i) (Fintype.mem_piFinset.mp hg i)
    apply mem_smoothNumbers.mpr
    refine ⟨prod_pos (fun i _ => (h i).1.pos), ?_, ?_⟩
    · rw [Nat.cast_prod]
      refine le_trans ?_ hv
      simpa using prod_le_prod₀ (s := univ) (f := fun i => (g i:ℝ))
        (fun _ _ => Nat.cast_nonneg _) (fun i _ => (h i).2)
    · intro p hprime hd
      obtain ⟨i, _, hi⟩ := (hprime.prime.dvd_finsetProd_iff g).mp hd
      exact (Nat.cast_le.mpr (Nat.le_of_dvd (h i).1.pos hi)).trans (h i).2
  calc
    _ = ∑ _g ∈ bandTuples ps v, (1 : ℕ) := by
      rw [sum_const, smul_eq_mul, mul_one, bandTuples, Fintype.card_piFinset_const]
    _ = ∑ n ∈ A, ∑ _g ∈ (bandTuples ps v).filter (fun g => (∏ i, g i) = n), (1:ℕ) :=
      (sum_fiberwise_of_maps_to (fun _ h => mem_image_of_mem _ h) _).symm
    _ ≤ ∑ _n ∈ A, v^v := by
      apply sum_le_sum
      intro n hn
      rw [sum_const, smul_eq_mul, mul_one]
      exact ordered_count (fun p h => (hp p h).1) hn
    _ ≤ _ := by
      rw [sum_const, smul_eq_mul]
      exact Nat.mul_le_mul_right _ (card_le_card hsub)

private theorem primes_supply {P H : ℝ} {v : ℕ} (hp : 8 ≤ P) (hh : 0 < H)
    (hv : (v:ℝ)*log P ≤ H) :
    (v:ℝ)*exp (log P - log H + log (log 2/2)) ≤ ((Nat.primesLE ⌊P⌋₊).card:ℝ) := by
  have hp₀ : 1 < P := by linarith
  have h₂ := log_pos (show (1:ℝ) < 2 by norm_num)
  have hfloor : P/2 ≤ (⌊P⌋₊:ℝ) := by linarith [Nat.lt_floor_add_one P]
  have hf : 4 ≤ ⌊P⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hf₀ : 1 < (⌊P⌋₊:ℝ) := Nat.one_lt_cast.mpr (by omega)
  have hπ := Chebyshev.pi_ge_of_four_le hf
  have hπ' := (div_le_iff₀ (log_pos hf₀)).mp hπ
  have hlog := Real.log_le_log (zero_lt_one.trans hf₀) (Nat.floor_le (by linarith : 0 ≤ P))
  rw [Nat.primesLE_card_eq_primeCounting, exp_add, exp_sub, exp_log (zero_lt_one.trans hp₀),
    exp_log hh, exp_log (by positivity : 0 < log 2/2)]
  apply le_of_mul_le_mul_right _ (log_pos hp₀)
  calc
    _ = ((v:ℝ)*log P/H) * (P/2*log 2) := by ring
    _ ≤ P/2 * log 2 := mul_le_of_le_one_left (by positivity) ((div_le_one hh).mpr hv)
    _ ≤ _ := (mul_le_mul_of_nonneg_right hfloor h₂.le).trans
      (hπ'.trans (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _)))

private theorem lower_exponent {a H ε : ℝ} {v : ℕ} (ha : 0 < a) (hH : 1 ≤ H)
    (he : 0 < ε) (hl : -log (log 2/2) ≤ a*(ε/2)) (hu : a ≤ H*(ε/2))
    (hlo : (v:ℝ)*a ≤ H) (hhi : H < ((v:ℝ)+1)*a) :
    H * (1-log H/a-ε) ≤ (v:ℝ) * (a-log H+log (log 2/2)) := by
  have hsmall : (v:ℝ)*log H ≤ H*(log H/a) := by
    rw [← mul_div_assoc, le_div_iff₀ ha]
    linarith only [mul_le_mul_of_nonneg_right hlo (log_nonneg hH)]
  have hcost := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) v)
  linarith only [hsmall,hcost,hu,hhi,mul_le_mul_of_nonneg_right hlo (half_pos he).le]

theorem smooth_lower {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ P : ℝ, 1 < P →
      3/2 ≤ log P / log (log X) → log P / log (log X) ≤ 3 →
      X^(1-log (log X)/log P-ε) ≤ (psi X P:ℝ) := by
  have hlim := tendsto_log_atTop.comp tendsto_log_atTop
  filter_upwards [eventually_gt_atTop (0:ℝ), tendsto_log_atTop.eventually_gt_atTop 1,
    hlim.eventually_ge_atTop (log 8),hlim.eventually_ge_atTop (-log (log 2/2)/(ε/2)),
    tendsto_log_atTop.eventually (isLittleO_log_id_atTop.bound (show 0 < ε/6 by positivity))]
    with X hX hH h8 hl hsmall
  intro P hp hlo hhi
  have hll := log_pos hH
  have hH₀ := zero_lt_one.trans hH
  have hP := log_pos hp
  have hlp : log (log X) ≤ log P := by linarith [(le_div_iff₀ hll).mp hlo]
  have h8' : 8 ≤ P := (Real.log_le_log_iff (by norm_num : (0:ℝ) < 8)
    (zero_lt_one.trans hp)).mp (h8.trans hlp)
  have hlow := (div_le_iff₀ (half_pos he)).mp (hl.trans hlp)
  simp only [id_eq, Real.norm_of_nonneg hH₀.le, Real.norm_of_nonneg hll.le] at hsmall
  have hu : log P ≤ log X*(ε/2) := by linarith only [hsmall,(div_le_iff₀ hll).mp hhi]
  let v := ⌊log X/log P⌋₊
  have hv : (v:ℝ)*log P ≤ log X := (le_div_iff₀ hP).mp (Nat.floor_le (by positivity))
  have hv' : log X < ((v:ℝ)+1)*log P := (div_lt_iff₀ hP).mp (Nat.lt_floor_add_one _)
  let ps := Nat.primesLE ⌊P⌋₊
  have hps : ∀ p ∈ ps, Nat.Prime p ∧ (p:ℝ) ≤ P := by
    intro p h
    obtain ⟨hm,hpr⟩ := Nat.mem_primesLE.mp h
    exact ⟨hpr,(Nat.cast_le.mpr hm).trans (Nat.floor_le (by linarith))⟩
  have hpow : P^v ≤ X := by
    rw [← Real.log_le_log_iff (by positivity) hX, Real.log_pow]
    exact hv
  have ht : (ps.card:ℝ)^v ≤ (psi X P:ℝ)*(v:ℝ)^v := by exact_mod_cast tuple_count hps hpow
  have hv₀ : 0 < (v:ℝ)^v := by cases v <;> simp; positivity
  apply le_of_mul_le_mul_right _ hv₀
  refine le_trans ?_ ht
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) (primes_supply h8' hH₀ hv) v)
  rw [mul_pow, mul_comm ((v:ℝ)^v), ← Real.exp_natCast_mul, Real.rpow_def_of_pos hX]
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr
    (lower_exponent hP hH.le he hlow hu hv hv')) hv₀.le

theorem smoothCount_of_upper (hc : SmoothUpper) : SmoothCount := by
  intro ε he
  filter_upwards [smooth_lower he,hc ε he] with X h₁ h₂
  exact fun P hp hl hu => ⟨h₁ P hp hl hu,h₂ P hp hl hu⟩

end ShellAnalysis.Paper2
