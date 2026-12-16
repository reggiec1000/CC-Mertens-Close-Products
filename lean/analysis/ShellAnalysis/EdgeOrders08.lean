import ShellAnalysis.SharpTail08

/-! # Paper 1, §6.3. Rounding the joint moment orders

The length budget uses the left endpoint of each band. Rounding down
preserves it. The total loss in the logarithmic bound is at most 2nJ. -/
noncomputable section
namespace ShellAnalysis.V08
open Real Finset

def AdmissibleOrders {n : ℕ} (H m η C : ℝ) (w : Fin n → ℝ) (r : Fin n → ℕ) : Prop :=
  let J := log H
  let U := log m
  let ξ := m*J^2/H
  |(∑ i, (r i : ℝ)) - m| ≤ C*m/J ∧
    (∑ i, (r i:ℝ)*(H/m)*(1-w i/U)) ≤ H + η*ξ*H/J

theorem rounded_orders {n : ℕ} {H m K η C B : ℝ} {w a : Fin n → ℝ}
    (hh : 0 < H) (hm : 0 < m) (hj : 0 < log H) (hk : 0 ≤ K)
    (hu : K < log m) (hw : ∀ i, w i ∈ Set.Icc 0 K)
    (ha : ∀ i, 0 ≤ a i) (hs : ∑ i, a i = 1)
    (hC : 0 < C) (hn : (n:ℝ)*log H ≤ m) (hb : B ≤ 2*log H) :
    let J := log H
    let U := log m
    let W := ∑ i, a i*w i
    let R := (1+η*(m*J^2/H)/J)/(1-W/U)
    1 ≤ R → R ≤ 2 → R ≤ 1+C/J →
    ∃ r : Fin n → ℕ, AdmissibleOrders H m η (C+1) w r ∧
      (∀ i, (r i:ℝ) ≤ a i*m*R) ∧ (∀ i, (r i:ℝ) ≤ 2*m) ∧
      m*(R*(B-W)) - n*(2*J) ≤ ∑ i, (r i:ℝ)*(B-w i) := by
  intro J U W R hR hR' hC'
  have hU : 0 < U := hk.trans_lt hu
  have hw' : W ≤ K := by
    exact (sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left
      (hw i).2 (ha i)).trans_eq (by rw [← sum_mul,hs,one_mul])
  have hden : 0 < 1-W/U := sub_pos.mpr ((div_lt_one hU).mpr (hw'.trans_lt hu))
  have hr₀ := zero_lt_one.trans_le hR
  let t (i : Fin n) := a i*m*R
  let r (i : Fin n) := ⌊t i⌋₊
  have ht (i) : 0 ≤ t i := mul_nonneg (mul_nonneg (ha i) hm.le) hr₀.le
  have hr (i) : (r i:ℝ) ≤ t i := Nat.floor_le (ht i)
  have hr' (i) : t i < (r i:ℝ)+1 := Nat.lt_floor_add_one _
  have hsum : ∑ i, t i = m*R := by simp only [t, ← sum_mul, hs, one_mul]
  have hmean : ∑ i, t i*w i = m*R*W := by
    unfold W
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by unfold t; ring
  have hup : ∑ i, (r i:ℝ) ≤ m*R := (sum_le_sum fun i _ => hr i).trans_eq hsum
  have hlo : m*R ≤ (∑ i, (r i:ℝ)) + n := by
    have := sum_le_sum (s := univ) fun i _ => (hr' i).le
    simpa only [hsum,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      mul_one] using this
  refine ⟨r,⟨?_,?_⟩,hr,?_,?_⟩
  · have h₁ : (n:ℝ) ≤ m/J := (le_div_iff₀ hj).mpr hn
    have h₂ : 0 ≤ C*m/J := div_nonneg (by positivity) hj.le
    have h₃ : m*R ≤ m + C*m/J := (mul_le_mul_of_nonneg_left hC' hm.le).trans_eq (by ring)
    change |(∑ i, (r i:ℝ)) - m| ≤ (C+1)*m/J
    rw [abs_le,add_mul,one_mul,add_div]
    constructor <;> linarith only [h₁,h₂,h₃,hlo,hup,le_mul_of_one_le_right hm.le hR,
      div_nonneg hm.le hj.le]
  · have hlen : R*(1-W/U) = 1+η*(m*J^2/H)/J := div_mul_cancel₀ _ hden.ne'
    calc
      _ ≤ ∑ i, t i*(H/m)*(1-w i/U) := sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hr i) (by positivity))
          (sub_nonneg.mpr ((div_le_one hU).mpr ((hw i).2.trans hu.le)))
      _ = (∑ i, t i)*(H/m) - (∑ i, t i*w i)*(H/m)/U := by
        rw [sum_mul, sum_mul, sum_div, ← sum_sub_distrib]
        exact sum_congr rfl fun i _ => by ring
      _ = H * (R*(1-W/U)) := by rw [hsum,hmean]; field_simp
      _ = _ := by rw [hlen]; ring
  · intro i
    have ht' : t i ≤ m*R := (single_le_sum (f := t) (fun j _ => ht j)
      (mem_univ i)).trans_eq hsum
    exact (hr i).trans (ht'.trans ((mul_le_mul_of_nonneg_left hR' hm.le).trans_eq (mul_comm _ _)))
  · have hcost (i : Fin n) : t i*(B-w i) - 2*J ≤ (r i:ℝ)*(B-w i) := by
      have h : B-w i ≤ 2*J := by linarith only [hb,(hw i).1]
      have h₁ := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr (hr i))
      have h₂ := mul_le_mul_of_nonneg_right (hr' i).le (show 0 ≤ 2*J by linarith)
      linarith only [h₁,h₂]
    refine le_trans ?_ (sum_le_sum fun i _ => hcost i)
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hsum' : ∑ i, t i*(B-w i) = m*R*B - m*R*W := by
      simp_rw [mul_sub]
      rw [sum_sub_distrib, ← sum_mul, hsum,hmean]
    rw [hsum']
    exact le_of_eq (by ring)

end ShellAnalysis.V08
