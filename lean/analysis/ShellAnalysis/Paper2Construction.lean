import ShellAnalysis.Paper2Overlap
import ShellAnalysis.Paper2Residues
import ShellAnalysis.Paper2Refinement

/-! # Paper 2 §3.2. One simultaneous residue configuration

The same original modulus q₀, quotient q, unit u and sets E, F, D serve
the initial sumset, all divisor projections and the collision argument.
W is a common loss parameter for the next step.
-/
noncomputable section
namespace ShellAnalysis.Paper2
open Finset Real
open scoped Pointwise

structure InitialSets (B : Finset ℕ) (N l W : ℝ) (q₀ q : ℕ)
    (u : (ZMod q)ˣ) (E F D : Finset (ZMod q)) : Prop where
  base : q₀ ∈ B
  base_pos : 0 < q₀
  modulus_pos : 0 < q
  divides : q ∣ q₀
  scale : (q₀:ℝ) ≤ W*q
  moment : gcdSum B l q₀ ≤ W*N^2
  residues : residueCount B q ≤ W*N
  nonempty : F.Nonempty
  subset : F ⊆ E
  lift : F ⊆ B.image (fun b : ℕ => (b:ZMod q)*u)
  lower : N ≤ W*F.card
  upper : (E.card:ℝ) ≤ W*N
  sums : ((E+E).card:ℝ) ≤ W*N
  growth : ((tripleDifference E).card:ℝ) ≤ W*E.card
  start : D.Nonempty
  units : ∀ d ∈ D, IsUnit d
  shared : ∀ d ∈ D, N ≤ W*(E ∩ E.image (d * ·)).card
  overlap : ∀ d ∈ D, (E ∩ E.image (d * ·)).Nonempty ∧
    ((image₂ (· + ·) E E).card:ℝ) * (image₂ (· - ·) E E).card ≤
      W*E.card*(E ∩ E.image (d * ·)).card
  projections : ∀ z : ℕ, z ∣ q → (z:ℝ)^l ≤ W*(projection z D).card

/-- The initial dilation estimate in the precise form used by grown_dilations. -/
theorem InitialSets.small_dilations {B : Finset ℕ} {N l W : ℝ} {q₀ q : ℕ}
    {u : (ZMod q)ˣ} {E F D : Finset (ZMod q)} (h : InitialSets B N l W q₀ q u E F D) :
    ∀ d ∈ D, dilationSize E d ≤ W*E.card :=
  fun d hd => initial_dilation (h.overlap d hd).1 (h.overlap d hd).2

/-- Input loss R pays for the edges, the three scores and the divisor count.
Moving to the coarser scale X pays for dividing q₀ by the common gcd.
The output loss X^75 bounds even the repeated sum and difference set. -/
theorem finite_construction {A B C : Finset ℕ} {N H R X l : ℝ}
    (hn : 0 < N) (hh : 0 < H) (hb : (B.card:ℝ) = N) (hc : (C.card:ℝ) = H)
    (hr : 2 ≤ R) (hx : R ≤ X) (hl : 0 < l) (hw : R^11 ≤ X^l)
    (hB : ∀ b ∈ B, 0 < b ∧ (b.divisors.card:ℝ) ≤ R)
    (ha : N*H ≤ A.card*R) (ht : (((A+A)+A).card:ℝ) ≤ (N*H)*R)
    (hgood : GoodModulus A B C l R) :
    ∃ (q₀ q : ℕ) (u : (ZMod q)ˣ) (E F D : Finset (ZMod q)),
      InitialSets B N l (X^75) q₀ q u E F D := by
  obtain ⟨edges,hsub,hprod,hsum,_,q₀,hqB,hdeg,hmb,hmc,hrb⟩ := hgood
  obtain ⟨hq₀,htau⟩ := hB q₀ hqB
  rw [hb] at hdeg hmb hrb
  rw [hc] at hmc
  obtain ⟨g,hg,hgX,c₀,hc₀,hgc,J,hjc,hjn,hjs,hjr⟩ :=
    good_rows edges hn hh hb hc hr hx hl hw hq₀ htau hsub (by rw [hsum]; exact ha) hmc
  let q := q₀ / g
  have hq : q₀ = g*q := (Nat.mul_div_cancel' hg).symm
  have hqp : 0 < q := Nat.pos_of_mul_pos_left (hq ▸ hq₀)
  let _ : NeZero q := ⟨hqp.ne'⟩
  obtain ⟨u,E,F,D,he,hfe,hfit,hf,hd,hu,hi,hproj⟩ :=
    residue_sets edges hq₀ hq rfl hn hh hr hx hl hgX hprod hc₀ hgc hjc hjn hjs hjr hmc hrb
  have htrans := translate_bound hq hq₀ (hprod q₀ hqB) he
  have hs := sum_scale hn hh (Nat.cast_nonneg _) hr hx ha hdeg (htrans.trans ht)
  have hx1 : 1 ≤ X := by linarith
  obtain ⟨he',htr,hover⟩ := overlap_growth hn hx1 hfe hf hs hi
  have hfn : F.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero,mul_zero] at hf
    exact hn.not_ge hf
  have hx75 : X ≤ X^75 := le_self_pow₀ hx1 (by decide)
  have h₃ := pow_le_pow_right₀ hx1 (by decide : (3:ℕ) ≤ 75)
  have h₁₂ := pow_le_pow_right₀ hx1 (by decide : (12:ℕ) ≤ 75)
  refine ⟨q₀,q,u,E,F,D,hqB,hq₀,hqp,⟨g,hq.trans (Nat.mul_comm _ _)⟩,?_,?_,?_,
    hfn,hfe,hfit,?_,?_,?_,htr,hd,hu,?_,hover,?_⟩
  · calc
      (q₀:ℝ) = (g:ℝ)*q := by exact_mod_cast hq
      _ ≤ _ := mul_le_mul_of_nonneg_right (hgX.trans hx75) (by positivity)
  · exact hmb.trans (mul_le_mul_of_nonneg_right (hx.trans hx75) (sq_nonneg _))
  · refine (residue_refinement hq hq₀ B).trans ?_
    calc
      _ ≤ X*(R*N) := mul_le_mul hgX hrb (Nat.cast_nonneg _) (zero_le_one.trans hx1)
      _ ≤ X*(X*N) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hx hn.le) (zero_le_one.trans hx1)
      _ ≤ X^75*N := by
        rw [← mul_assoc, ← sq]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hx1 (by decide)) hn.le
  · exact hf.trans (mul_le_mul_of_nonneg_right h₁₂ (Nat.cast_nonneg _))
  · exact he'.trans (mul_le_mul_of_nonneg_right h₃ hn.le)
  · exact hs.trans (mul_le_mul_of_nonneg_right h₃ hn.le)
  · exact fun d h => (hi d h).trans (mul_le_mul_of_nonneg_right h₁₂ (Nat.cast_nonneg _))
  · exact fun z h => (hproj z h).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hx1 (by decide)) (Nat.cast_nonneg _))

end ShellAnalysis.Paper2
