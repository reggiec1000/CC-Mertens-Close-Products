import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Paper 1, §§6–7. Uniform error when squaring the corrected coefficient

S is the positive series, L is the logarithmic size parameter and A
is the taper autocorrelation. We compare the square with 4 y G² because
the reference prime measure already contains the factor y. -/
noncomputable section
namespace ShellAnalysis.V08

def primeLinearError (C s : ℝ) := C + 164 + 8*s
def primeSquareError (C s : ℝ) := primeLinearError C s * (primeLinearError C s + 4*s) + 4*s^2

theorem prime_taper_scalar {U L y s d A G : ℝ} (hU : 10 ≤ U)
    (hd : 0 < d) (hd' : d ≤ 1) (hbig : 2 ≤ d*U) (hl : U ≤ L) (hl' : L ≤ (1+d)*U)
    (hy : 1/2 ≤ y) (hy' : y ≤ 1) (hclose : 1-y ≤ d)
    (hg : 0 ≤ G) (hg' : G ≤ s) (ha : |U*A-G| ≤ 40*d) :
    |(L-2)*y*A-G| ≤ (80+4*s)*d := by
  have hu : 0 < U := by linarith only [hU]
  have hy₀ : 0 ≤ y := by linarith only [hy]
  have hlam : 0 ≤ L-2 := by linarith only [hl,hU]
  have hs := hg.trans hg'
  let q := (L-2)*y/U
  have hq : 0 ≤ q := div_nonneg (mul_nonneg hlam hy₀) hu.le
  have hhi : q ≤ 1+d := by
    unfold q
    rw [div_le_iff₀ hu]
    linarith only [mul_le_of_le_one_right hlam hy',hl']
  have hq' : q ≤ 2 := by linarith only [hhi,hd']
  have hlo : 1-4*d ≤ q := by
    unfold q
    rw [le_div_iff₀ hu]
    linarith only [mul_le_mul_of_nonneg_right hl hy₀,hy',hbig,mul_le_mul_of_nonneg_left hclose hu.le]
  have hdev : |q-1| ≤ 4*d := abs_le.mpr (by constructor <;> linarith only [hlo,hhi,hd])
  have heq : (L-2)*y*A-G = q*(U*A-G)+(q-1)*G := by
    unfold q
    field_simp
    ring
  rw [heq]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg hq,abs_of_nonneg hg]
  exact (add_le_add (mul_le_mul hq' ha (abs_nonneg _) (by norm_num))
    (mul_le_mul hdev hg' hg (by positivity))).trans_eq (by ring)

theorem prime_square_scalar {C U L y s d A G S : ℝ} (hc : 0 < C) (hU : 10 ≤ U)
    (hd : 0 < d) (hd' : d ≤ 1) (hbig : 2 ≤ d*U) (hl : U ≤ L) (hl' : L ≤ (1+d)*U)
    (hy : 1/2 ≤ y) (hy' : y ≤ 1) (hclose : 1-y ≤ d)
    (hg : 0 ≤ G) (hg' : G ≤ s) (ha : |U*A-G| ≤ 40*d)
    (hS : |S-2*y*(1-y)*L| ≤ C*(1-y)) :
    |(-S + (-(2*(L-2)*y))*(A-(1-y)))^2 - y*(4*G^2)| ≤ primeSquareError C s * d := by
  have hs := hg.trans hg'
  let b := -S + (-(2*(L-2)*y))*(A-(1-y))
  let D := primeLinearError C s
  have hD : 0 < D := by unfold D primeLinearError; positivity
  have hA := abs_le.mp (prime_taper_scalar hU hd hd' hbig hl hl' hy hy' hclose hg hg' ha)
  have he := abs_le.mp (hS.trans (mul_le_mul_of_nonneg_left hclose hc.le))
  have h₀ : 0 ≤ y*(1-y) := mul_nonneg (by linarith only [hy]) (sub_nonneg.mpr hy')
  have h₁ : y*(1-y) ≤ d :=
    (mul_le_of_le_one_left (sub_nonneg.mpr hy') hy').trans hclose
  have hb : |b+2*G| ≤ D*d := by
    unfold b D primeLinearError
    rw [abs_le]
    constructor <;> linarith only [hA.1,hA.2,he.1,he.2,h₀,h₁]
  have hb' : |b-2*G| ≤ D+4*s := by
    have h := abs_le.mp (hb.trans (mul_le_of_le_one_right hD.le hd'))
    rw [abs_le]
    constructor <;> linarith only [h.1,h.2,hg,hg']
  change |b^2-y*(4*G^2)| ≤ _
  rw [show b^2-y*(4*G^2) = (b+2*G)*(b-2*G)+(1-y)*(4*G^2) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hy') (by positivity : 0 ≤ 4*G^2))]
  have hgs := pow_le_pow_left₀ hg hg' 2
  refine (add_le_add (mul_le_mul hb hb' (abs_nonneg _) (by positivity))
    (mul_le_mul hclose (mul_le_mul_of_nonneg_left hgs (by norm_num : (0:ℝ) ≤ 4))
      (by positivity) hd.le)).trans_eq ?_
  unfold primeSquareError D
  ring

end ShellAnalysis.V08
