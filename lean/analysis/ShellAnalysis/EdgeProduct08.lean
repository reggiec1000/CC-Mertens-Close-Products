import ShellAnalysis.EdgeFactorial08
import ShellAnalysis.SharpTail08

/-! # Product Markov inequality for the edge profiles in §6

The mixed moment controls the event that every component reaches its
assigned threshold. A zero threshold forces order zero and contributes
a factor of one to the product used in Markov's inequality.
-/

noncomputable section
namespace ShellAnalysis.V08
open Real MeasureTheory Set

theorem profile_markov {n : ℕ} {T m U Q R ρ q : ℝ} {c a D w : Fin n → ℝ}
    (P : Fin n → ℝ → ℂ) (r : Fin n → ℕ) (ht : 0 < T) (hm : 0 < m) (hU : 0 < U)
    (hD : ∀ i, 0 < D i) (hQ : 0 < Q) (hR : 0 < R) (hc : ∀ i, 0 ≤ c i)
    (ha : ∀ i, a i = exp (w i)*c i^2/(D i*Q))
    (hr : ∀ i, (r i:ℝ) ≤ a i*m*R) (hr' : ∀ i, (r i:ℝ) ≤ 2*m)
    (hq : q ≤ log Q) (hcont : ∀ i, Continuous (P i))
    (hmom : (∫ t in Icc T (2*T), ∏ i, ‖P i t‖^(2*r i))/T ≤
      exp (ρ*m)*(∏ i, ((r i).factorial:ℝ)*(D i/U)^(r i))) :
    (volume.restrict (Icc T (2*T))).real {t | ∀ i, c i*m ≤ ‖P i t‖} ≤
      T * exp (ρ*m + n*(1+log (2*m+1)) -
        ∑ i, (r i:ℝ)*(log m+log U+1+q-log R-w i)) := by
  let μ := volume.restrict (Icc T (2*T))
  let G := fun t : ℝ => ∏ i, ‖P i t‖^(2*r i)
  let B := ∏ i, (c i * m)^(2*r i)
  let L := fun i => (r i:ℝ)*(log m+log U+1+q-log R-w i)
  have hb : 0 < B := by
    refine Finset.prod_pos fun i _ => ?_
    rcases (hc i).eq_or_lt with hz|hp
    · have h := hr i
      rw [ha i, ← hz] at h
      have hzero : r i = 0 := by simpa using h
      simp [hzero]
    · exact pow_pos (mul_pos hp hm) _
  have hset : μ.real {t | ∀ i, c i*m ≤ ‖P i t‖} ≤ μ.real {t | B ≤ G t} := by
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro t h
    exact Finset.prod_le_prod₀ (fun i _ => pow_nonneg (mul_nonneg (hc i) hm.le) _)
      (fun i _ => pow_le_pow_left₀ (mul_nonneg (hc i) hm.le) (h i) _)
  have hG : Continuous G :=
    continuous_finsetProd _ fun i _ => (hcont i).norm.pow _
  have hmark := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all μ (fun t => (Finset.prod_nonneg
      fun i _ => pow_nonneg (norm_nonneg (P i t)) (2*r i) : 0 ≤ G t)))
    (show Integrable G μ from hG.integrableOn_Icc) B
  have hprod : (∏ i, ((r i).factorial:ℝ)*(D i/U)^(r i)) ≤
      B * exp (n*(1+log (2*m+1)) - ∑ i, L i) := by
    calc
      _ ≤ ∏ i, (c i*m)^(2*r i) * exp (1+log (2*m+1) - L i) := by
        refine Finset.prod_le_prod₀ (fun i _ => mul_nonneg (Nat.cast_nonneg _)
          (pow_nonneg (div_pos (hD i) hU).le _)) ?_
        intro i _
        refine (factorial_tangent (r i) hm hU (hD i) hQ hR (hc i) (ha i)
          (hr i) (hr' i)).trans ?_
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg (mul_nonneg (hc i) hm.le) _)
        exact exp_le_exp.mpr (sub_le_sub_left
          (mul_le_mul_of_nonneg_left (by linarith only [hq]) (Nat.cast_nonneg (r i))) _)
      _ = _ := by
        rw [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.sum_sub_distrib,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  apply le_of_mul_le_mul_left _ hb
  refine (mul_le_mul_of_nonneg_left hset hb.le).trans (hmark.trans ?_)
  refine ((div_le_iff₀ ht).mp hmom).trans
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod (exp_pos _).le) ht.le).trans_eq ?_)
  change _ = B * (T * exp (ρ*m + n*(1+log (2*m+1)) - ∑ i, L i))
  rw [add_sub_assoc, exp_add]
  ring

end ShellAnalysis.V08
