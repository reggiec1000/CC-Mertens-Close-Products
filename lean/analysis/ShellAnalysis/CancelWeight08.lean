import ShellAnalysis.SplitGap08
import ShellAnalysis.SplitOrder08
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! # Paper 1, §4.1. The weighted cancellation inequality

Cover each original pair by its gcd, a reduced first product and a
coprime second product. Only the first product carries ordering costs.
-/
noncomputable section
namespace ShellAnalysis.V08
open Finset Real ShellAnalysis.V07

theorem split_coefficient {ps : Finset ℕ} {r c g b : ℕ}
    (hp : ∀ p ∈ ps, Nat.Prime p) (hc : c ≤ r)
    (hg : g ∈ bandProducts ps c) (hb : b ∈ bandProducts ps (r-c)) :
    bandCoefficient ps 1 r (g*b) ≤
      (r.choose c:ℝ) * bandCoefficient ps 1 c g * bandCoefficient ps 1 (r-c) b := by
  rw [reciprocal_coefficient, reciprocal_coefficient, reciprocal_coefficient]
  have hu := (Nat.cast_le (α := ℝ)).mpr (split_orders hp hc hg hb)
  refine (mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ 1 / ((g*b:ℕ):ℝ))).trans_eq ?_
  simp only [Nat.cast_mul, one_div, mul_inv_rev]
  ring

private abbrev Row := Σ _ : ℕ, ℕ
private abbrev Entry := Σ _ : ℕ, ℕ × Row

/-- The exact binomial cost of choosing the cancelled positions and
the upper bound on c from the lower endpoint of the prime band. -/
theorem cancel_weight (ps : Finset ℕ) (r : ℕ) {a J E : ℝ}
    (hp : ∀ p ∈ ps, Nat.Prime p ∧ exp (a*(1-4/J)) ≤ (p:ℝ) ∧ (p:ℝ) ≤ exp a) :
    nearbyWeight ps r (exp E) ≤
      ∑ c ∈ cancelLengths r (a*(1-4/J)) E,
        (r.choose c:ℝ) * (∑ p ∈ ps, 1/(p:ℝ))^c * coprimeWeight ps (r-c) (exp E) := by
  let D := exp E
  let I := cancelLengths r (a*(1-4/J)) E
  let S : Finset Row := (bandProducts ps r).sigma (neighbours (bandProducts ps r) D)
  let F (c : ℕ) : Finset Row :=
    (bandProducts ps (r-c)).sigma (coprimeNeighbours ps (r-c) D)
  let U : Finset Entry := I.sigma fun c => bandProducts ps c ×ˢ F c
  let f : Entry → Row := fun p => ⟨p.2.1 * p.2.2.1, p.2.1 * p.2.2.2⟩
  let w : Row → ℝ := fun p => bandCoefficient ps 1 r p.1
  let v : Entry → ℝ := fun p =>
    (r.choose p.1:ℝ) * bandCoefficient ps 1 p.1 p.2.1 * bandCoefficient ps 1 (r-p.1) p.2.2.1
  have hv : ∀ p ∈ U, 0 ≤ v p := fun p _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (bandCoefficient_nonneg _ zero_le_one _ _))
      (bandCoefficient_nonneg _ zero_le_one _ _)
  have hcover : ∀ x ∈ S, ∃ y ∈ U, f y = x ∧ w x ≤ v y := by
    rintro ⟨n,m⟩ hx
    obtain ⟨hn,hm⟩ := mem_sigma.mp hx
    obtain ⟨c,hc,g,hg,b,hb,y,hy,rfl,rfl⟩ := cancel_pair hp hn hm
    have hcr : c ≤ r := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hc).1)
    exact ⟨⟨c,g,b,y⟩,mem_sigma.mpr ⟨hc,mem_product.mpr ⟨hg,mem_sigma.mpr ⟨hb,hy⟩⟩⟩,
      rfl,split_coefficient (fun p h => (hp p h).1) hcr hg hb⟩
  calc
    _ = ∑ x ∈ S, w x := by
      rw [nearbyWeight]
      unfold S w
      rw [sum_sigma]
      refine sum_congr rfl fun n _ => ?_
      change _ = ∑ _ ∈ neighbours (bandProducts ps r) (exp E) n, bandCoefficient ps 1 r n
      rw [sum_const,nsmul_eq_mul,mul_comm]
    _ ≤ ∑ y ∈ U, v y := sum_covered S U f w v hv hcover
    _ = _ := by
      unfold U v
      rw [sum_sigma]
      refine sum_congr rfl fun c _ => ?_
      rw [sum_product, ← bandCoefficient_mass, mul_sum, sum_mul]
      refine sum_congr rfl fun g _ => ?_
      unfold F coprimeWeight
      rw [sum_sigma, mul_sum]
      refine sum_congr rfl fun b _ => ?_
      change (∑ _ ∈ coprimeNeighbours ps (r-c) (exp E) b,
        (r.choose c:ℝ) * bandCoefficient ps 1 c g * bandCoefficient ps 1 (r-c) b) = _
      rw [sum_const,nsmul_eq_mul]
      ring

end ShellAnalysis.V08
