import ShellAnalysis.MajorantInverse08
import ShellAnalysis.MajorantPrimes08
import ShellAnalysis.MajorantOrigin08
import ShellAnalysis.MajorantShape08
import Mathlib.Analysis.Analytic.Order

/-! # Paper 1, Appendix A.1. Comparing the two sums over zeros

The two propositions below remain analytic inputs. The first includes
the completed product and its archimedean comparison. The second is
the explicit formula with a uniform error for a class of even tests.
Neither refers to the specific majorant or its coefficient series.
-/
noncomputable section
namespace ShellAnalysis.V08
open Real

/-- Index each nontrivial zero once. Each summand below includes its order. -/
abbrev ZetaZero := {ρ : ℂ // riemannZeta ρ = 0 ∧ (¬∃ n : ℕ, ρ = -2 * (n+1)) ∧ ρ ≠ 1}

def zeroOrder (ρ : ZetaZero) : ℝ := (analyticOrderNatAt riemannZeta ρ.val : ℝ)

def zeroRatio (α t : ℝ) (ρ : ZetaZero) : ℝ :=
  zeroOrder ρ * log (((5/2 - ρ.val.re)^2 + (t - ρ.val.im)^2) /
    ((1/2 + α - ρ.val.re)^2 + (t - ρ.val.im)^2))

def zeroTest (K : ℝ → ℝ) (a t : ℝ) (ρ : ZetaZero) : ℝ :=
  zeroOrder ρ * evenInverse K a (t - ρ.val.im)

/-- The log-ratio form of the completed product, including the uniform
Stirling error. The two comparison points are on the same horizontal line. -/
def CompletedComparison : Prop :=
  ∃ C t₀ : ℝ, ∀ t α : ℝ, t₀ ≤ t → 0 < α → α ≤ 1 →
    riemannZeta (vertical (1/2+α) t) ≠ 0 → Summable (zeroRatio α t) →
    |zetaLog (1/2+α) t - zetaLog (5/2) t -
      ((∑' ρ, zeroRatio α t ρ)/2 - (2-α)/2 * log (t/(2*π)))| ≤ C

/-- Tests on the positive half of the Fourier support, in logarithmic units.
Their even extension is taken to be zero outside the support. -/
structure EvenTest (K : ℝ → ℝ) (a B : ℝ) : Prop where
  cont : ContinuousOn K (Set.Icc 0 a)
  mono : AntitoneOn K (Set.Icc 0 a)
  edge : K a = 0
  mass : K 0 ≤ B
  pos : ∀ z : ℝ, 0 ≤ evenInverse K a z
  tail : ∀ z : ℝ, 1 ≤ |z| → |evenInverse K a z| ≤ B/z^2

/-- Explicit formula for the half-sum on the critical line. Uniformity
of the gamma and pole errors in the indicated test class is part of the
input. The bound and the threshold may depend on B alone. -/
def WeilEstimate : Prop :=
  (∀ ρ : ZetaZero, ρ.val.re = 1/2) →
  ∀ B : ℝ, 1 ≤ B → ∃ C t₀ : ℝ, ∀ t a : ℝ, t₀ ≤ t →
    2*π ≤ a → a ≤ (log t)^(2/3 : ℝ) → ∀ K : ℝ → ℝ, EvenTest K a B →
    Summable (zeroTest K a t) ∧
      |(∑' ρ, zeroTest K a t ρ)/2 - (K 0/2 * log (t/(2*π)) - (fourierPrimes K a t).re)| ≤ C

theorem on_line (rh : RiemannHypothesis) (ρ : ZetaZero) : ρ.val.re = 1/2 :=
  rh _ ρ.property.1 ρ.property.2.1 ρ.property.2.2

private theorem ratio_pos {α : ℝ} (hα : 0 < α) (hα' : α ≤ 1) (z : ℝ) :
    0 ≤ log ((4+z^2)/(α^2+z^2)) := by
  apply log_nonneg
  exact (one_le_div (by positivity : 0 < α^2+z^2)).mpr (by nlinarith)

theorem majorant_test {α a : ℝ} (hα : 0 < α) (hα' : α ≤ 1) (ha : 1 ≤ a)
    (hl : log (1/α) ≤ 10*a) : EvenTest (majorantKernel α a) a 208 := by
  have ha' := zero_lt_one.trans_le ha
  obtain ⟨hc,hm,he⟩ := majorantKernel_shape hα hα' ha'
  refine ⟨hc,hm,he,(majorantKernel_zero_le hα hα' ha hl).trans (by norm_num),?_,?_⟩
  · intro z
    rw [majorant_inverse hα hα' ha']
    exact (ratio_pos hα hα' z).trans (majorantReal_ge hα hα' ha' z)
  · intro z hz
    rw [majorant_inverse hα hα' ha']
    exact majorantReal_tail hα hα' ha hl hz

theorem majorant_zero_sum (rh : RiemannHypothesis) {α a t : ℝ}
    (hα : 0 < α) (hα' : α ≤ 1) (ha : 0 < a)
    (hs : Summable (zeroTest (majorantKernel α a) a t)) :
    Summable (zeroRatio α t) ∧
      (∑' ρ, zeroRatio α t ρ) ≤ ∑' ρ, zeroTest (majorantKernel α a) a t ρ := by
  have hp (ρ : ZetaZero) : 0 ≤ zeroOrder ρ := Nat.cast_nonneg _
  have he (ρ : ZetaZero) : zeroRatio α t ρ =
      zeroOrder ρ * log ((4+(t-ρ.val.im)^2)/(α^2+(t-ρ.val.im)^2)) := by
    rw [zeroRatio,on_line rh,show (5/2-1/2:ℝ)^2 = 4 by norm_num,
      show 1/2+α-1/2 = α by ring]
  have hn (ρ : ZetaZero) : 0 ≤ zeroRatio α t ρ := by
    rw [he]
    exact mul_nonneg (hp ρ) (ratio_pos hα hα' _)
  have hle (ρ : ZetaZero) : zeroRatio α t ρ ≤ zeroTest (majorantKernel α a) a t ρ := by
    rw [he,zeroTest,majorant_inverse hα hα' ha]
    exact mul_le_mul_of_nonneg_left (majorantReal_ge hα hα' ha _) (hp ρ)
  have hsum := hs.of_nonneg_of_le hn hle
  exact ⟨hsum,hsum.tsum_le_tsum hle hs⟩

end ShellAnalysis.V08
