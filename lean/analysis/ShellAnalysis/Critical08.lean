import ShellAnalysis.EnergyBands07
import ShellAnalysis.Conductors07
import Mathlib.Data.Nat.Choose.Sum

/-!
# Paper v0.8, §4.2 — absorbing the extra length in the critical range

Keep the integer floors in r, u and v. The bound for the actual complex
character sum uses the finite inputs of the energy argument in §3.
-/

noncomputable section
namespace ShellAnalysis.V08

open Real Finset ShellAnalysis.V07

/-- λ₀ with κ₀ = 1/10 and δ₁ = θ/5. -/
def criticalLambda (θ : ℝ) := min (1/32 : ℝ) (min ((1/10)/8) ((θ/5)/8))

theorem criticalLambda_pos {θ : ℝ} (ht : 0 < θ) : 0 < criticalLambda θ := by
  unfold criticalLambda
  positivity

variable {H J a E θ : ℝ} {c : ℕ}

/-- The critical interval, with k = J/a. Both bounds on E follow from
the original single length condition of Theorem 2. -/
theorem critical_length (hH : 0 ≤ H) (ht₀ : 0 ≤ θ) (hk : |J/a - 1/2| ≤ 1/10)
    (hE : E ≤ criticalLambda θ * (J/a) * H) :
    E ≤ H/50 ∧ E ≤ 3*(θ/5)*H/40 := by
  have hk₀ : 0 ≤ J/a := by linarith only [(abs_le.mp hk).1]
  have hk₁ : J/a ≤ 3/5 := by linarith only [(abs_le.mp hk).2]
  have ha : criticalLambda θ ≤ 1/32 := min_le_left _ _
  have hb : criticalLambda θ ≤ θ/5/8 :=
    (min_le_right _ _).trans (min_le_right _ _)
  constructor
  · have ht := mul_le_mul_of_nonneg_right (mul_le_mul ha hk₁ hk₀ (by norm_num)) hH
    linarith only [ht, hE, hH]
  · have ht := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb hk₀) hH
    have hh := mul_le_mul_of_nonneg_left hk₁
        (by positivity : 0 ≤ θ/5/8*H)
    linarith only [hh, ht, hE]

/-- Correct range including floor losses after cancellation of c factors.
The modulus length also fits inside the remaining tuple. -/
theorem critical_orders (ha : 0 < a) (hJ : 20 ≤ J) (hH : 20*a ≤ H)
    (ht : 0 < θ) (hk : |J/a - 1/2| ≤ 1/10)
    (hE₀ : 0 ≤ E) (hE : E ≤ criticalLambda θ * (J/a) * H)
    (hc : (c : ℝ) * (a * (1 - 4/J)) ≤ E) :
    let u := ⌊(H+E)/a⌋₊ - c
    let v := ⌊H/(4*a)⌋₊
    2*v ≤ u ∧ u ≤ 6*v ∧ ⌊(1-θ)*(v : ℝ)⌋₊ < u := by
  have hH₀ : 0 ≤ H := by linarith
  have hl := (critical_length hH₀ ht.le hk hE).1
  have hF : log 1 ≤ H/8 := by rw [Real.log_one]; positivity
  obtain ⟨hlow,hhigh,_⟩ := conductor_orders ha hJ hH hE₀ hl hc le_rfl hF
  let v := ⌊H/(4*a)⌋₊
  have hv : 1 ≤ v := Nat.le_floor ((le_div_iff₀ (by positivity : 0 < 4*a)).mpr
    (by norm_num; linarith))
  have hv' : ⌊(1-θ)*(v : ℝ)⌋₊ ≤ v := by
    have hb : (1-θ)*(v : ℝ) ≤ v := by
      linarith only [mul_nonneg ht.le (Nat.cast_nonneg (α := ℝ) v)]
    exact (Nat.floor_mono hb).trans_eq (Nat.floor_natCast _)
  exact ⟨hlow,hhigh,lt_of_le_of_lt hv' (lt_of_lt_of_le (by omega : v < 2*v) hlow)⟩

/-- The residual saving is exp(-δ₁ H/8) even when v is rounded down. -/
theorem critical_absorb {S : ℝ} (ha : 0 < a) (hH : 20*a ≤ H)
    (ht : 0 < θ) (hk : |J/a - 1/2| ≤ 1/10)
    (hE : E ≤ criticalLambda θ * (J/a) * H)
    (hs : S ≤ ((exp a)^⌊H/(4*a)⌋₊) ^ (-θ/5)) :
    exp E * S ≤ exp (-(θ/5)*H/8) := by
  have hH₀ : 0 ≤ H := by linarith
  have he := (critical_length hH₀ ht.le hk hE).2
  let v := ⌊H/(4*a)⌋₊
  have hv : H < ((v : ℝ)+1)*(4*a) :=
    (div_lt_iff₀ (by positivity : 0 < 4*a)).mp (Nat.lt_floor_add_one _)
  have hx : H/5 ≤ (v : ℝ)*a := by linarith only [hv,hH]
  refine (mul_le_mul_of_nonneg_left hs (exp_pos _).le).trans ?_
  change exp E * ((exp a)^v) ^ (-θ/5) ≤ _
  rw [Real.rpow_def_of_pos (by positivity), Real.log_pow, Real.log_exp, ← Real.exp_add,
    Real.exp_le_exp]
  linarith only [he, mul_le_mul_of_nonneg_left hx ht.le]

/-- The same prime-mass bound handles the expansion and all u-2v
excess powers. This is uniform over eligible cancellation counts. -/
theorem critical_prime_power {v w : ℕ} {m ε : ℝ} (ha : 0 < a) (hε : 0 ≤ ε)
    (hm : 0 ≤ m) (hbound : m ≤ exp (a*ε/4)) (hw : w ≤ 4*v) :
    m^w ≤ ((exp a)^v) ^ ε := by
  refine (pow_le_pow_left₀ hm hbound w).trans ?_
  rw [← Real.exp_natCast_mul, Real.rpow_def_of_pos (by positivity), Real.log_pow, Real.log_exp,
    Real.exp_le_exp]
  have hwr : (w : ℝ) ≤ 4 * (v : ℝ) := by exact_mod_cast hw
  linarith only [mul_le_mul_of_nonneg_right hwr (mul_nonneg ha.le hε)]

/-- All entries in the product set are positive, including the empty product. -/
private theorem product_pos {ps : Finset ℕ} {ℓ d : ℕ} (hp : ∀ p ∈ ps, Nat.Prime p)
    (hd : d ∈ bandProducts ps ℓ) : 0 < d := by
  obtain ⟨p, h, rfl⟩ := Finset.mem_image.mp hd
  exact Finset.prod_pos fun i _ => (hp (p i) (Fintype.mem_piFinset.mp h i)).pos

/-- The critical case of §4.2 for the original normalized character moment.
Here X = P^v and D is the set of distinct products of the prescribed length.
The remaining finite inputs are the size, multiplicity, energy, incidence
and prime-mass bounds of §3. No character estimate is assumed. -/
theorem critical_band_saving (ps : Finset ℕ) {ρ ε : ℝ}
    (ha : 0 < a) (hJ : 20 ≤ J) (hH : 20*a ≤ H)
    (ht : 0 < θ) (hk : |J/a - 1/2| ≤ 1/10)
    (hE₀ : 0 ≤ E) (hE : E ≤ criticalLambda θ * (J/a) * H)
    (hc : (c : ℝ) * (a * (1 - 4/J)) ≤ E)
    (hp : ∀ p ∈ ps, Nat.Prime p) (hr : 2*θ ≤ ρ)
    (hε : 0 ≤ ε) (he : ε ≤ θ/50) (hl : 100 * log 2 ≤ θ * H)
    (hmass : (∑ p ∈ ps, J / (p : ℝ)) ≤ exp (a*ε/4)) :
    let u := ⌊(H+E)/a⌋₊ - c
    let v := ⌊H/(4*a)⌋₊
    let D := bandProducts ps ⌊(1-θ)*(v : ℝ)⌋₊
    let X := (exp a)^v
    let k := J/a
    (D.card : ℝ) ≤ X ^ ((1-θ)*(1-k)+ε) →
    (∀ n ∈ bandProducts ps v, bandCoefficient ps J v n ≤ X ^ (k-1+ε)) →
    energy (bandProducts ps v) ≤ X ^ (3*(1-k)-ρ+ε) →
    (∀ t ∈ gaps (bandProducts ps v), incidence D t ≤ X ^ ε) →
    (∑ t ∈ gaps (bandProducts ps v), incidence D t) ≤ X ^ (1-k*(1-θ)+ε) →
    exp E * bandMoment ps D J u ≤ exp (-(θ/5)*H/8) := by
  intro u v D X k hcard hcoeff henergy hN hinc
  have hJ₀ : 0 ≤ J := by linarith
  have h₀ : 0 ≤ ∑ p ∈ ps, J / (p : ℝ) :=
    Finset.sum_nonneg fun _ _ => div_nonneg hJ₀ (Nat.cast_nonneg _)
  have hX : 1 ≤ X := one_le_pow₀ (Real.one_le_exp ha.le)
  have hlarge : 2 ≤ X ^ (θ/20) := by
    have hv : H < ((v : ℝ)+1)*(4*a) :=
      (div_lt_iff₀ (by positivity : 0 < 4*a)).mp (Nat.lt_floor_add_one _)
    have hx : H/5 ≤ (v : ℝ)*a := by linarith only [hv,hH]
    change 2 ≤ ((exp a)^v) ^ (θ/20)
    rw [Real.rpow_def_of_pos (by positivity), Real.log_pow, Real.log_exp,
      ← Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 2)]
    linarith only [hl, mul_le_mul_of_nonneg_left hx ht.le]
  obtain ⟨hlo,hhi,_⟩ := critical_orders ha hJ hH ht hk hE₀ hE hc
  change 2*v ≤ u at hlo
  change u ≤ 6*v at hhi
  have hk₁ : k ≤ 3/5 := by unfold k; linarith only [(abs_le.mp hk).2]
  apply critical_absorb ha hH ht hk hE
  exact bandMoment_saving ps D hJ₀ hlo hX hlarge hk₁ ht hr he
    (fun _ hd => product_pos hp hd) hcard hcoeff
    (critical_prime_power ha hε h₀ hmass (by omega : v ≤ 4*v))
    (critical_prime_power ha hε h₀ hmass (by omega : u-2*v ≤ 4*v))
    henergy hN hinc

/-- Aggregate the estimate over all admissible cancellation counts from
§4.1, keeping the prime reciprocal mass and the exterior factorial. -/
theorem cancellation_sum {r : ℕ} {I : Finset ℕ} {ω : ℝ} {M : ℕ → ℝ}
    (hI : I ⊆ range (r+1)) (hJ : 0 ≤ J) (hω : 0 ≤ ω)
    (hM : ∀ c ∈ I, exp E * M (r-c) ≤ exp (-(θ/5)*H/8)) :
    4 * (r.factorial : ℝ) *
      (∑ c ∈ I, (r.choose c : ℝ) * ω^c * exp E * (1/J)^(r-c) * M (r-c)) ≤
      4 * (r.factorial : ℝ) * ((ω + 1/J)^r * exp (-(θ/5)*H/8)) := by
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [add_pow, Finset.sum_mul]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hI (by intros; positivity))
  apply Finset.sum_le_sum
  intro c hc
  calc
    _ = ω^c * (1/J)^(r-c) * (r.choose c : ℝ) * (exp E * M (r-c)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hM c hc) (by positivity)

/-- The complete right-hand side of the §4.1 unequal-product bound in the critical range. -/
theorem critical_cancellation_sum (ps : Finset ℕ) {ρ ε : ℝ}
    (ha : 0 < a) (hJ : 20 ≤ J) (hH : 20*a ≤ H)
    (ht : 0 < θ) (hk : |J/a - 1/2| ≤ 1/10)
    (hE₀ : 0 ≤ E) (hE : E ≤ criticalLambda θ * (J/a) * H)
    (hp : ∀ p ∈ ps, Nat.Prime p) (hr : 2*θ ≤ ρ)
    (hε : 0 ≤ ε) (he : ε ≤ θ/50) (hl : 100 * log 2 ≤ θ * H)
    (hmass : (∑ p ∈ ps, J / (p : ℝ)) ≤ exp (a*ε/4)) :
    let r := ⌊(H+E)/a⌋₊
    let I := (range (r+1)).filter fun c : ℕ => (c : ℝ) * (a * (1 - 4/J)) ≤ E
    let ω := ∑ p ∈ ps, 1 / (p : ℝ)
    let v := ⌊H/(4*a)⌋₊
    let D := bandProducts ps ⌊(1-θ)*(v : ℝ)⌋₊
    let X := (exp a)^v
    let k := J/a
    (D.card : ℝ) ≤ X ^ ((1-θ)*(1-k)+ε) →
    (∀ n ∈ bandProducts ps v, bandCoefficient ps J v n ≤ X ^ (k-1+ε)) →
    energy (bandProducts ps v) ≤ X ^ (3*(1-k)-ρ+ε) →
    (∀ t ∈ gaps (bandProducts ps v), incidence D t ≤ X ^ ε) →
    (∑ t ∈ gaps (bandProducts ps v), incidence D t) ≤ X ^ (1-k*(1-θ)+ε) →
    4 * (r.factorial : ℝ) *
      (∑ c ∈ I, (r.choose c : ℝ) * ω^c * exp E * (1/J)^(r-c) * bandMoment ps D J (r-c)) ≤
      4 * (r.factorial : ℝ) * ((ω + 1/J)^r * exp (-(θ/5)*H/8)) := by
  intro r I ω v D X k hcard hcoeff henergy hN hinc
  have hw : 0 ≤ ω := Finset.sum_nonneg fun _ _ => by positivity
  apply cancellation_sum (Finset.filter_subset _ _) (by linarith : 0 ≤ J) hw
  intro c hc
  exact critical_band_saving ps ha hJ hH ht hk hE₀ hE (Finset.mem_filter.mp hc).2
    hp hr hε he hl hmass hcard hcoeff henergy hN hinc

end ShellAnalysis.V08
