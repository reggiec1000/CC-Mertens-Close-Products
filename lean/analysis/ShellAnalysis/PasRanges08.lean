import ShellAnalysis.PasCount08

/-! # Paper 1, §6.1. Sizes of the three product sets and the moduli

Choose both long groups with ⌊μm⌋ positions. The remaining group
inherits the full error in k and the two rounding errors. -/
namespace ShellAnalysis.V08
open Finset Real V07

variable {H a r s : ℝ} {ps : Finset ℕ}

private theorem pas_range_of_bounds {n : ℕ} (hh : 0 < H) (hr : 1 ≤ r*H)
    (hs : 6*r ≤ s) (hl : exp ((s-5*r)*H) ≤ (n:ℝ)) (hu : (n:ℝ) ≤ exp ((s+5*r)*H)) :
    2 ≤ n ∧ |log (n:ℝ)/H - s| ≤ 5*r := by
  have hn := (exp_pos _).trans_le hl
  have hn' : (2:ℝ) ≤ n := by
    linarith only [mul_le_mul_of_nonneg_right hs hh.le,hr,add_one_le_exp ((s-5*r)*H),hl]
  refine ⟨by exact_mod_cast hn',?_⟩
  rw [abs_le,le_sub_iff_add_le,le_div_iff₀ hh,sub_le_iff_le_add,div_le_iff₀ hh]
  constructor
  · linarith only [(le_log_iff_exp_le hn).mpr hl]
  · linarith only [(log_le_iff_le_exp hn).mpr hu]

theorem pas_moduli (hh : 0 < H) (hr : 1 ≤ r*H) (ha : a ≤ r*H) (hs : 6*r ≤ s) :
    PasRange (jointDivisors ps (exp a) (exp (s*H))) s r H := by
  intro n h
  obtain ⟨hn,hl,_⟩ := mem_filter.mp h
  refine pas_range_of_bounds hh hr hs (le_trans ?_ hl.le)
    ((Nat.cast_le.mpr (mem_Icc.mp hn).2).trans (Nat.floor_le (exp_pos _).le) |>.trans ?_)
  · rw [← exp_sub,exp_le_exp]
    linarith only [ha,hr]
  · rw [exp_le_exp]
    linarith only [hr]

theorem pas_products {k : ℕ} (hh : 0 < H) (hr : 1 ≤ r*H) (hr' : r ≤ 1/10)
    (hs : 6*r ≤ s) (hs' : s ≤ 1)
    (hp : ∀ p ∈ ps, Nat.Prime p ∧ exp (a*(1-r)) ≤ (p:ℝ) ∧ (p:ℝ) ≤ exp a)
    (hk : |(k:ℝ)*a-s*H| ≤ 3*(r*H)) :
    PasRange (bandProducts ps k) s r H := by
  have hr₀ : 0 ≤ r := nonneg_of_mul_nonneg_left (by linarith only [hr] : 0 ≤ r*H) hh
  obtain ⟨hk₁,hk₂⟩ := abs_le.mp hk
  have hsize : (k:ℝ)*a ≤ 2*H := by
    linarith only [hk₂,mul_le_mul_of_nonneg_right hs' hh.le,
      mul_le_mul_of_nonneg_right hr' hh.le,hh]
  intro n hn
  obtain ⟨p,hp',rfl⟩ := mem_image.mp hn
  have hi (i : Fin k) := hp _ (Fintype.mem_piFinset.mp hp' i)
  apply pas_range_of_bounds hh hr hs
  · have hl : (s-5*r)*H ≤ (k:ℝ)*(a*(1-r)) := by
      linarith only [hk₁,mul_le_mul_of_nonneg_right hsize hr₀]
    refine (exp_le_exp.mpr hl).trans ?_
    rw [exp_natCast_mul,Nat.cast_prod]
    simpa only [prod_const,card_univ,Fintype.card_fin] using
      prod_le_prod₀ (s := univ) (fun (_ : Fin k) _ => (exp_pos (a*(1-r))).le)
        (fun i _ => (hi i).2.1)
  · have hu : (k:ℝ)*a ≤ (s+5*r)*H := by linarith only [hk₂,hr]
    refine le_trans ?_ (exp_le_exp.mpr hu)
    rw [exp_natCast_mul,Nat.cast_prod]
    simpa only [prod_const,card_univ,Fintype.card_fin] using
      prod_le_prod₀ (s := univ) (f := fun i => (p i:ℝ)) (g := fun _ => exp a)
        (fun _ _ => Nat.cast_nonneg _) (fun i _ => (hi i).2.2)

theorem pas_orders {m μ ν : ℝ} {k : ℕ}
    (hm : 0 < m) (ha : 0 < a) (hH : m*a = H) (hsmall : a ≤ r*H)
    (hμ : 0 < μ) (hν : 6*r ≤ ν) (hs : μ+μ+ν = 1) (hk : |(k:ℝ)*a-H| ≤ r*H) :
    ∃ i l : ℕ, i+i+l = k ∧ |(i:ℝ)*a-μ*H| ≤ 3*(r*H) ∧ |(l:ℝ)*a-ν*H| ≤ 3*(r*H) := by
  let i := ⌊μ*m⌋₊
  have hh := (mul_pos hm ha).trans_eq hH
  have h₁ : (i:ℝ)*a ≤ μ*H := by
    rw [← hH,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) ha.le
  have h₂ : μ*H ≤ ((i:ℝ)+1)*a := by
    rw [← hH,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one _).le ha.le
  obtain ⟨hk₁,hk₂⟩ := abs_le.mp hk
  have hs' := congrArg (fun x : ℝ => x*H) hs
  have hi : (i:ℝ)+i ≤ k := by
    apply le_of_mul_le_mul_right _ ha
    linarith only [hs',mul_le_mul_of_nonneg_right hν hh.le,hk₁,h₁,hsmall,ha]
  have hnat : i+i ≤ k := by exact_mod_cast hi
  refine ⟨i,k-(i+i),Nat.add_sub_of_le hnat,?_,?_⟩
  · rw [abs_le]
    constructor <;> linarith only [h₁,h₂,ha,hsmall]
  · rw [Nat.cast_sub hnat,Nat.cast_add,abs_le]
    constructor <;> linarith only [hs',h₁,h₂,ha,hsmall,hk₁,hk₂]

end ShellAnalysis.V08
