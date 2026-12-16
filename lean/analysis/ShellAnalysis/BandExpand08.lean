import ShellAnalysis.EnergyBands07
import ShellAnalysis.Expansion

/-! # Paper 1, §4. Grouping an arbitrary prime band by integer product

Keep each ordered representation in the complex amplitude, even when
primes repeat. The resulting frequencies are indexed by distinct products.
-/
noncomputable section
namespace ShellAnalysis.V08
open Finset ShellAnalysis.V07

def bandAmplitude (ps : Finset ℕ) (r : ℕ) (b : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ p ∈ (bandTuples ps r).filter (fun p => (∏ i, p i) = n), ∏ i, scaled b (p i)

private theorem wave_product {ι : Type*} (p : ι → ℕ) (t : ℝ)
    (hp : ∀ i, 0 < p i) (s : Finset ι) :
    (∏ i ∈ s, wave (p i) t) = wave (∏ i ∈ s, p i) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [wave]
  | @insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi, ih, wave_mul (hp i) (prod_pos fun j _ => hp j)]

private theorem scaled_wave {p : ℕ} (hp : 0 < p) (b : ℕ → ℂ) (t : ℝ) :
    scaled b p * wave p t = b p / (p:ℂ)^((1:ℂ)/2 + (t:ℂ)*Complex.I) := by
  have hp' : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hhalf : (Real.sqrt (p : ℝ) : ℂ) = (p : ℂ) ^ ((1 : ℂ)/2) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (Nat.cast_nonneg p),
      Complex.ofReal_natCast, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  rw [scaled, hhalf, Complex.cpow_add _ _ hp', Complex.cpow_def_of_ne_zero hp' (t * Complex.I),
    wave, Complex.natCast_log, neg_mul, neg_mul, mul_assoc, Complex.exp_neg,
    div_mul_eq_div_div, div_eq_mul_inv _ (Complex.exp _)]

theorem band_expansion (ps : Finset ℕ) (r : ℕ) (b : ℕ → ℂ) (t : ℝ)
    (hp : ∀ p ∈ ps, Nat.Prime p) :
    (∑ p ∈ ps, b p / (p:ℂ)^((1:ℂ)/2 + (t:ℂ)*Complex.I))^r =
      ∑ n ∈ bandProducts ps r, bandAmplitude ps r b n * wave n t := by
  have hbase : (∑ p ∈ ps, b p / (p:ℂ)^((1:ℂ)/2 + (t:ℂ)*Complex.I)) =
      ∑ p ∈ ps, scaled b p * wave p t :=
    sum_congr rfl fun p h => (scaled_wave (hp p h).pos b t).symm
  rw [hbase, sum_pow']
  change (∑ p ∈ bandTuples ps r, ∏ i, scaled b (p i) * wave (p i) t) = _
  let f (p : Fin r → ℕ) := ∏ i, p i
  have hmem : ∀ p ∈ bandTuples ps r, f p ∈ bandProducts ps r :=
    fun _ h => mem_image_of_mem f h
  rw [← sum_fiberwise_of_maps_to hmem]
  refine sum_congr rfl fun n _ => ?_
  rw [bandAmplitude, sum_mul]
  refine sum_congr rfl fun p h => ?_
  have hpos (i : Fin r) : 0 < p i :=
    (hp (p i) (Fintype.mem_piFinset.mp (mem_filter.mp h).1 i)).pos
  have he : (∏ i, p i) = n := (mem_filter.mp h).2
  rw [prod_mul_distrib, wave_product p t hpos, he]

end ShellAnalysis.V08
