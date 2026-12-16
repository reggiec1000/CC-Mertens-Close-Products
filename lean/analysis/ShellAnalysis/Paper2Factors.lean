import ShellAnalysis.Paper2Data
import Mathlib.Tactic.FieldSimp

/-! # Factoring the large elements in §4

Both factors lie in the parent set. The number of multiples follows
from the counting estimate at a smaller argument by an injection.
-/
noncomputable section
namespace ShellAnalysis.Paper2
open Real Finset

def below (S : Finset ℕ) (U : ℝ) := S.filter fun n : ℕ => (n:ℝ) ≤ U

def band (S : Finset ℕ) (X δ : ℝ) :=
  (below S (X^(1/2:ℝ))).filter (fun n : ℕ => X^((1:ℝ)/2-δ) < (n:ℝ))

def upperPart (A : Finset ℕ) (X : ℝ) :=
  A.filter fun n : ℕ => X^(1/2:ℝ) < (n:ℝ)

def sizes (S : Finset ℕ) (X α δ : ℝ) : Prop :=
  ∀ U : ℝ, 1 ≤ U → U ≤ X → ((below S U).card:ℝ) ≤ U^α * X^δ

variable {S A : Finset ℕ} {X α δ : ℝ}

theorem quotient_factor {d n : ℕ} (hd : d ∣ n) : n/d ∣ n :=
  ⟨d,(Nat.div_mul_cancel hd).symm⟩

theorem product_cover (hx : 1 ≤ X)
    (hpos : ∀ n ∈ S, 1 ≤ n ∧ (n:ℝ) ≤ X)
    (hclosed : ∀ n ∈ S, ∀ d : ℕ, d ∣ n → d ∈ S) (hA : A ⊆ S)
    (hdiv : ∀ n ∈ A, X^(1/2:ℝ) < (n:ℝ) → ∃ d : ℕ, d ∣ n ∧
      X^((1:ℝ)/2-δ) < (d:ℝ) ∧ (d:ℝ) ≤ X^(1/2:ℝ)) :
    upperPart A X ⊆ products (band S X δ) (below S (X^((1:ℝ)/2+δ))) := by
  intro n hn
  obtain ⟨hn,hu⟩ := mem_filter.mp hn
  obtain ⟨d,hd,hl,hh⟩ := hdiv n hn hu
  have hdS := hclosed n (hA hn) d hd
  have hcS := hclosed n (hA hn) (n/d) (quotient_factor hd)
  have he : d * (n/d) = n := Nat.mul_div_cancel' hd
  refine mem_image.mpr ⟨(d,n/d),mem_product.mpr ⟨mem_filter.mpr
    ⟨mem_filter.mpr ⟨hdS,hh⟩,hl⟩,mem_filter.mpr ⟨hcS,?_⟩⟩,he⟩
  have hx' := zero_lt_one.trans_le hx
  apply (mul_le_mul_iff_right₀ (rpow_pos_of_pos hx' ((1:ℝ)/2-δ))).mp
  rw [← rpow_add hx', show ((1:ℝ)/2-δ)+(1/2+δ) = 1 by ring, rpow_one]
  refine (mul_le_mul_of_nonneg_right hl.le (Nat.cast_nonneg _)).trans ?_
  rw [← Nat.cast_mul, he]
  exact (hpos n (hA hn)).2

theorem divisor_count (hx : 1 ≤ X) (hal : 1/3 ≤ α)
    (hclosed : ∀ n ∈ S, ∀ d : ℕ, d ∣ n → d ∈ S)
    (hs : sizes S X α δ) (d : ℕ) (hd : 1 ≤ d) :
    (((band S X δ).filter fun b => d ∣ b).card:ℝ) ≤
      X^(α/2+δ) * (d:ℝ)^(-(1:ℝ)/3) := by
  let L := X^(1/2:ℝ)
  have hx' := zero_lt_one.trans_le hx
  have hd' : 1 ≤ (d:ℝ) := Nat.one_le_cast.mpr hd
  have hp := zero_lt_one.trans_le hd'
  have hL : 0 < L := by unfold L; positivity
  have hLX : L ≤ X := (rpow_le_rpow_of_exponent_le hx (by norm_num :
    (1:ℝ)/2 ≤ 1)).trans_eq (rpow_one _)
  let T := (band S X δ).filter fun b => d ∣ b
  have hb (b : ℕ) (h : b ∈ T) : b ∈ S ∧ (b:ℝ) ≤ L ∧ d ∣ b := by
    obtain ⟨hb,hdb⟩ := mem_filter.mp h
    obtain ⟨hb,_⟩ := mem_filter.mp hb
    exact ⟨(mem_filter.mp hb).1,(mem_filter.mp hb).2,hdb⟩
  by_cases hu : (d:ℝ) ≤ L
  · have hcard : T.card ≤ (below S (L/d)).card := by
      apply card_le_card_of_injOn (fun b => b/d)
      · intro b h
        obtain ⟨hb',hle,hdb⟩ := hb b h
        refine mem_filter.mpr ⟨hclosed b hb' _ (quotient_factor hdb),?_⟩
        rw [le_div_iff₀ hp, ← Nat.cast_mul, Nat.div_mul_cancel hdb]
        exact hle
      · intro b h c hc heq
        exact (Nat.div_mul_cancel (hb b h).2.2).symm.trans
          ((congrArg (fun x => x*d) heq).trans (Nat.div_mul_cancel (hb c hc).2.2))
    refine (Nat.cast_le.mpr hcard).trans ((hs (L/d) ((one_le_div hp).mpr hu)
      ((div_le_self hL.le hd').trans hLX)).trans ?_)
    calc
      _ = X^(α/2+δ) * (d:ℝ)^(-α) := by
        unfold L
        rw [Real.div_rpow (by positivity) hp.le, ← Real.rpow_mul hx'.le,
          Real.rpow_add hx', Real.rpow_neg hp.le, show ((1:ℝ)/2)*α = α/2 by ring]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hd'
        (by linarith)) (by positivity)
  · have hempty : T = ∅ := by
      apply eq_empty_of_forall_notMem
      intro b h
      have hl := (mem_filter.mp (mem_filter.mp h).1).2
      have hp' : 0 < b := Nat.cast_pos.mp ((by positivity :
        0 < X^((1:ℝ)/2-δ)).trans hl)
      exact hu ((Nat.cast_le.mpr (Nat.le_of_dvd hp' (hb b h).2.2)).trans (hb b h).2.1)
    change (T.card:ℝ) ≤ _
    rw [hempty,card_empty,Nat.cast_zero]
    positivity

end ShellAnalysis.Paper2
