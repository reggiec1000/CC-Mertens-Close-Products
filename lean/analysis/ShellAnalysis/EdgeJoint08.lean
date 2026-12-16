import ShellAnalysis.EdgeOrders08
import ShellAnalysis.EdgeWeights08
import ShellAnalysis.EdgeScale08
import ShellAnalysis.EdgeProduct08
import ShellAnalysis.EdgeLoss08

/-! # Paper 1, §6.3. The cost of a single profile

The input is the integral in §6.2 restricted to the stated length and
total order. No probability bound appears in this input. Select the
order window before the height, the polynomials and the rounded profile. -/
noncomputable section
namespace ShellAnalysis.V08
open Real Filter MeasureTheory Set

def JointMoment {n : ℕ} (T m η C ρ : ℝ) (w D : Fin n → ℝ) (P : Fin n → ℝ → ℂ) : Prop :=
  ∀ r : Fin n → ℕ, AdmissibleOrders (log T) m η C w r →
    (∫ t in Icc T (2*T), ∏ i, ‖P i t‖^(2*r i)) / T ≤
      exp (ρ*m) * ∏ i, ((r i).factorial:ℝ)*(D i/log m)^(r i)

theorem one_profile (n : ℕ) {l u K η v ρ : ℝ} (hl : 0 < l) (hu : 0 < u) (hk : 0 ≤ K)
    (he : 0 < η) (hv : 0 < v) (hp : 0 < ρ) (hp' : ρ ≤ 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ H : ℝ in atTop, ∀ T m : ℝ, 0 < T → log T = H →
      H^(1/3:ℝ) ≤ m → m ≤ 2*H/log H → m*(log H)^2/H ∈ Icc l u →
      ∀ (w D c : Fin n → ℝ) (P : Fin n → ℝ → ℂ),
      (∀ i, w i ∈ Icc 0 K) → (∀ i, 0 < D i) →
      (∑ i, exp (-w i)*D i) ≤ exp ρ*v →
      (∀ i, Continuous (P i)) → JointMoment T m η C ρ w D P →
      (∀ i, 0 ≤ c i) → 2-2*ρ ≤ ∑ i, c i →
      (volume.restrict (Icc T (2*T))).real {t | ∀ i, c i*m ≤ ‖P i t‖} ≤
        T * exp (-edgeRate v η (8*ρ) H m) := by
  let q := log (4/v) - 5*ρ
  obtain ⟨C,hC,hscale⟩ := edge_scale (q := q) hl hu hk he hp
  refine ⟨C+1,by positivity,?_⟩
  filter_upwards [hscale,edge_loss n 0 hp,eventually_gt_atTop (0:ℝ)] with H hsc hsmall hh
  intro T m ht heq hlo hhi hξ w D c P hw hD hvar hcont hmix hc hsum
  have hm := (rpow_pos_of_pos hh _).trans_le hlo
  obtain ⟨hn,hloss,_⟩ := hsmall m hlo hhi
  obtain ⟨Q,a,hQ,hq,ha,ha₀,has,hw₀⟩ := profile_weights hp hp' hv hw hD hsum hvar
  let J := log H
  let U := log m
  let W := ∑ i, a i*w i
  let R := (1+η*(m*J^2/H)/J)/(1-W/U)
  let B := U+log U+1+q-log R
  obtain ⟨hj,hk',hr,hr',hrC,hb,hmain⟩ := hsc m W hm hξ hw₀
  obtain ⟨r,hok,hri,hri',hfloor⟩ := rounded_orders (B := B) hh hm hj hk hk' hw
    ha₀ has hC hn hb hr hr' hrC
  have hmom := hmix r (by rw [heq]; exact hok)
  refine (profile_markov (q := q) P r ht hm (hk.trans_lt hk') hD hQ
    (zero_lt_one.trans_le hr) hc ha hri hri' hq hcont hmom).trans
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) ht.le)
  have hscore : m*(U+log J+1+q+η*(m*J^2/H)-ρ) - n*(2*J) ≤
      ∑ i, (r i:ℝ)*(B-w i) :=
    (sub_le_sub (mul_le_mul_of_nonneg_left hmain hm.le) (le_refl ((n:ℝ)*(2*J)))).trans hfloor
  change ρ*m + n*(1+log (2*m+1)) - (∑ i, (r i:ℝ)*(B-w i)) ≤
    -(m*(U + log J + 1 + log (4/v) + η*(m*J^2/H) - 8*ρ))
  change m*(U+log J+1+(log (4/v)-5*ρ)+η*(m*J^2/H)-ρ) - n*(2*J) ≤
    ∑ i, (r i:ℝ)*(B-w i) at hscore
  change (n:ℝ)*(1+log (2*m+1)) + n*(2*J) ≤ ρ*m at hloss
  linarith only [hscore,hloss]

end ShellAnalysis.V08
