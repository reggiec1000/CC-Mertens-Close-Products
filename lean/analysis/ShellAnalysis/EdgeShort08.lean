import ShellAnalysis.EdgeAway08
import ShellAnalysis.Pieces

/-! # Short polynomials away from the edge

The finite data specify the polynomial decomposition, lengths, thresholds
and scalar costs. The analytic moment and the exceptional mass are derived
from the common Fourier majorant. -/
noncomputable section
namespace ShellAnalysis.V08
open Real MeasureTheory Set

def ShortRemainder (A T m ρ rate : ℝ) (F : ℝ → ℂ) : Prop :=
  ∃ (n : ℕ) (ps : Fin n → List ℕ) (c : Fin n → ℕ → ℂ) (r : Fin n → ℕ) (a : Fin n → ℝ),
    (∀ i, (ps i).Nodup) ∧
    (∀ i, ∀ p ∈ ps i, Shell.Factors.IsPrime p) ∧
    (∀ i, ∀ xs ∈ Shell.Coefficients.tuples (ps i) (r i), (xs.prod : ℝ) ≤ T) ∧
    F = (fun t => ∑ i, shortPoly (ps i) (c i) t) ∧
    (∀ i, 0 < a i) ∧ (∑ i, a i) ≤ ρ*m/2 ∧ (n:ℝ) ≤ exp m ∧
    ∀ i, A * ((r i).factorial:ℝ) * (∑ p ∈ (ps i).toFinset, ‖c i p‖^2)^(r i) ≤
      (a i)^(2*r i) * exp (-(rate+m))

theorem short_remainder_mass {μ : Measure ℝ} [IsFiniteMeasure μ]
    {A T m ρ rate : ℝ} {F : ℝ → ℂ} (ha : 0 < A) (ht : 0 < T)
    (h : Majorant μ A T) (hr : ShortRemainder A T m ρ rate F) :
    (volume.restrict (Icc T (2*T))).real {t | ρ*m/2 < ‖F t‖} ≤ T * exp (-rate) := by
  obtain ⟨n,ps,c,r,a,nd,hp,hlen,rfl,hpos,hs,hn,hcost⟩ := hr
  refine away_mass ht (fun i => shortPoly (ps i) (c i)) a
    (fun i => A * ((r i).factorial:ℝ) * (∑ p ∈ (ps i).toFinset, ‖c i p‖^2)^(r i))
    r hpos hs ?_ ?_ hcost hn
  · intro i
    unfold shortPoly wave
    fun_prop
  · exact fun i => short_moment (ps i) (r i) (c i) (nd i) (hp i) ha ht (hlen i) h

end ShellAnalysis.V08
