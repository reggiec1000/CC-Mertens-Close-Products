import ShellAnalysis.Paper2PhaseFiber
import Mathlib.Data.Int.Interval

/-! # Paper 2, §6. Counting smooth numbers in an arbitrary phase arc

We cover by fibers of the lift integer, the gcd with q, and a smooth
divisor. The cover need not be disjoint. Charging for all divisors of q
avoids a separate argument for constancy of the gcd on each residue. -/
noncomputable section
namespace ShellAnalysis.Paper2
open Real Finset V08
open scoped Classical

variable {X P Q E T α θ ξ c : ℝ} {a : ℤ} {q m : ℕ}

private def phaseLifts (q : ℕ) (c P : ℝ) : Finset ℤ :=
  Icc ⌊(q:ℝ)*c-P⌋ ⌊(q:ℝ)*c+1+P⌋

private theorem phase_lifts_card (hp : 1 ≤ P) (q : ℕ) (c : ℝ) :
    ((phaseLifts q c P).card:ℝ) ≤ 5*P := by
  let L := (q:ℝ)*c-P
  let U := (q:ℝ)*c+1+P
  have hle : ⌊L⌋ ≤ ⌊U⌋ := Int.floor_mono (by unfold L U; linarith only [hp])
  have hc := Int.card_Icc_of_le _ _ (show ⌊L⌋ ≤ ⌊U⌋+1 by omega)
  have he : ((phaseLifts q c P).card:ℝ) = (⌊U⌋:ℝ)+1-⌊L⌋ := by
    unfold phaseLifts
    exact_mod_cast hc
  rw [he]
  have h₁ := Int.lt_floor_add_one L
  have h₂ := Int.floor_le U
  unfold L U at *
  linarith only [h₁,h₂,hp]

private theorem phase_lift (hx : 0 < X) (hp : 1 ≤ P) (hq : 0 < q)
    (ht : θ = (a:ℝ)/q + ξ) (hQ : Q = (q:ℝ)*(1+X*|ξ|))
    (hm : (m:ℝ) ≤ X*P/Q) {j : ℤ} (hj : θ*(m:ℝ)-(j:ℝ) ∈ Set.Icc c (c+1/Q)) :
    let r := a*m-(q:ℤ)*j
    r ∈ phaseLifts q c P ∧
      (r:ℝ)+(q:ℝ)*ξ*m ∈ Set.Icc ((q:ℝ)*c) ((q:ℝ)*c+(q:ℝ)/Q) := by
  intro r
  have hq₀ : 0 < (q:ℝ) := Nat.cast_pos.mpr hq
  have hQ₀ : 0 < Q := by rw [hQ]; positivity
  have hqX : (q:ℝ)*|ξ| * X ≤ Q := by rw [hQ]; linarith only [hq₀]
  have hqQ : (q:ℝ)/Q ≤ 1 := (div_le_one hQ₀).mpr
    (by rw [hQ]; exact le_mul_of_one_le_right hq₀.le (le_add_of_nonneg_right (by positivity)))
  have hp₀ := zero_lt_one.trans_le hp
  have hsize : |(q:ℝ)*ξ*m| ≤ P := by
    rw [abs_mul,abs_mul,abs_of_pos hq₀,abs_of_nonneg (Nat.cast_nonneg m : (0:ℝ) ≤ m)]
    refine (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ (q:ℝ)*|ξ|)).trans ?_
    rw [← mul_div_assoc,div_le_iff₀ hQ₀]
    linarith only [mul_le_mul_of_nonneg_right hqX hp₀.le]
  have he : (r:ℝ)+(q:ℝ)*ξ*m = (q:ℝ)*(θ*(m:ℝ)-(j:ℝ)) := by
    unfold r
    push_cast
    rw [ht]
    field_simp
    ring
  have hl := mul_le_mul_of_nonneg_left hj.1 hq₀.le
  have hu := mul_le_mul_of_nonneg_left hj.2 hq₀.le
  rw [← he] at hl hu
  rw [mul_add,mul_one_div] at hu
  refine ⟨mem_Icc.mpr ⟨?_,?_⟩,hl,hu⟩
  · have h : (q:ℝ)*c-P ≤ (r:ℝ) := by linarith only [hl,(abs_le.mp hsize).2]
    simpa only [Int.floor_intCast] using Int.floor_mono h
  · exact Int.le_floor.mpr (by linarith only [hu,hqQ,(abs_le.mp hsize).1])

private theorem phase_factor (hq : 0 < q) (hT : 1 ≤ T) (hm : SmoothTo X P m) :
    ∃ g ∈ q.divisors, ∃ d ∈ smoothNumbers T P, Nat.gcd m q = g ∧ g*d ∣ m ∧
      (m = g*d ∨ T ≤ (d:ℝ)*P) := by
  let g := Nat.gcd m q
  have hd : g ∣ m := Nat.gcd_dvd_left _ _
  have hu := smooth_closed hm (Nat.div_dvd_of_dvd hd)
  refine ⟨g,Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _,hq.ne'⟩,?_⟩
  by_cases h : (↑(m/g):ℝ) ≤ T
  · exact ⟨m/g,mem_smoothNumbers.mpr ⟨hu.1,h,hu.2.2⟩,rfl,
      (Nat.dvd_div_iff_mul_dvd hd).mp dvd_rfl,Or.inl (Nat.mul_div_cancel' hd).symm⟩
  obtain ⟨d,hd',h₁,h₂⟩ := smooth_divisor hu hT (lt_of_not_ge h)
  have hs := smooth_closed hu hd'
  exact ⟨d,mem_smoothNumbers.mpr ⟨hs.1,h₂,hs.2.2⟩,rfl,
    (Nat.dvd_div_iff_mul_dvd hd).mp hd',Or.inr h₁.le⟩

private theorem phase_arc_count (hx : 0 < X) (hp : 1 ≤ P) (hq : 0 < q)
    (ha : Nat.Coprime a.natAbs q) (ht : θ = (a:ℝ)/q + ξ)
    (hQ : Q = (q:ℝ)*(1+X*|ξ|)) (hT : 1 ≤ T) (hT' : X/Q^2 ≤ T) (c : ℝ) :
    ((smoothNumbers (X*P/Q) P).filter (fun m : ℕ => ∃ j : ℤ,
      θ*(m:ℝ)-(j:ℝ) ∈ Set.Icc c (c+1/Q))).card ≤
      (phaseLifts q c P).card * (q.divisors.card * psi T P) * (⌊2*P^2⌋₊+1) := by
  let S := smoothNumbers (X*P/Q) P
  let C := phaseLifts q c P ×ˢ (q.divisors ×ˢ smoothNumbers T P)
  let F := fun z : ℤ × ℕ × ℕ =>
    S.filter (PhaseFiber X P Q T ξ c a q z.2.1 z.2.2 z.1)
  have hcard : C.card = (phaseLifts q c P).card * (q.divisors.card * psi T P) := by
    rw [psi,← card_product,← card_product]
  rw [← hcard]
  refine le_trans (card_le_card ?_) (card_biUnion_le_card_mul C F _ ?_)
  · intro m hm
    obtain ⟨hm',j,hj⟩ := mem_filter.mp hm
    have hsm := mem_smoothNumbers.mp hm'
    obtain ⟨hlift,harc⟩ := phase_lift hx hp hq ht hQ hsm.2.1 hj
    obtain ⟨g,hg,d,hd,hgcd,hdiv,hchoice⟩ := phase_factor hq hT hsm
    exact mem_biUnion.mpr ⟨(a*m-(q:ℤ)*j,g,d),
      mem_product.mpr ⟨hlift,mem_product.mpr ⟨hg,hd⟩⟩,
      mem_filter.mpr ⟨hm',hsm.2.1,⟨j,rfl⟩,harc,hgcd,hdiv,hchoice⟩⟩
  · intro z hz
    have hd := (mem_smoothNumbers.mp (mem_product.mp (mem_product.mp hz).2).2).1
    exact phase_fiber_card (g := z.2.1) (r := z.1) (c := c) hx hp hq ha hQ hT' hd
      (F z) (fun _ hm => (mem_filter.mp hm).2)

/-- The smooth phase-arc estimate for every real lift, including its endpoints. -/
theorem phase_arc {X P Q E α θ ξ : ℝ} {a : ℤ} {q : ℕ}
    (hi : LocalInputs X P α E) (hq : 0 < q) (ha : Nat.Coprime a.natAbs q)
    (ht : θ = (a:ℝ)/q + ξ) (hQ : Q = (q:ℝ)*(1+X*|ξ|)) (hmax : Q ≤ 3*Real.sqrt X)
    (c : ℝ) :
    (((smoothNumbers (X*P/Q) P).filter (fun m : ℕ => ∃ j : ℤ,
      θ*(m:ℝ)-(j:ℝ) ∈ Set.Icc c (c+1/Q))).card:ℝ) ≤
      1000*E^6*(max 1 (X/Q^2))^α := by
  obtain ⟨hx,hp,_,_,he,hpe,_,hdiv,hψ,_⟩ := hi
  have hx₁ : 1 ≤ X := by linarith only [hx]
  have hx₀ := zero_lt_one.trans_le hx₁
  have hp₀ := zero_lt_one.trans_le hp
  have he₀ := zero_lt_one.trans_le he
  have hqQ : (q:ℝ) ≤ Q := by
    rw [hQ]
    exact le_mul_of_one_le_right (Nat.cast_nonneg q) (le_add_of_nonneg_right (by positivity))
  have hQ₁ := (Nat.one_le_cast.mpr hq).trans hqQ
  have hqx : (q:ℝ) ≤ X := by
    refine hqQ.trans (hmax.trans (le_of_sq_le_sq ?_ hx₀.le))
    rw [mul_pow,Real.sq_sqrt hx₀.le]
    linarith only [mul_le_mul_of_nonneg_right (show 9 ≤ X by linarith only [hx]) hx₀.le]
  let T := max 1 (X/Q^2)
  have hT : 1 ≤ T := le_max_left _ _
  have hT₀ := zero_lt_one.trans_le hT
  have hT' : T ≤ X^2 := by
    refine (max_le hx₁ (div_le_self hx₀.le (one_le_pow₀ hQ₁))).trans ?_
    rw [sq]
    exact le_mul_of_one_le_right hx₀.le hx₁
  have hcount := phase_arc_count hx₀ hp hq ha ht hQ hT (le_max_right _ _) c
  refine (Nat.cast_le.mpr hcount).trans ?_
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  have hpE : P ≤ E := by linarith only [hpe]
  have hcard := (phase_lifts_card hp q c).trans
    (mul_le_mul_of_nonneg_left hpE (by norm_num : (0:ℝ) ≤ 5))
  have hD := hdiv q hq hqx
  have hψ' := hψ T hT₀ hT'
  have hf : (⌊2*P^2⌋₊:ℝ)+1 ≤ 3*E^2 := by
    linarith only [Nat.floor_le (by positivity : 0 ≤ 2*P^2),
      pow_le_pow_left₀ hp₀.le hpE 2,one_le_pow₀ he (n := 2)]
  calc
    _ ≤ 5*E * (E * (T^α*E)) * (3*E^2) := by gcongr
    _ = 15 * E^5 * T^α := by ring
    _ ≤ 1000 * E^6 * T^α := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (by norm_num) (pow_le_pow_right₀ he (by decide : 5 ≤ 6))
          (by positivity) (by norm_num)) (by positivity)

end ShellAnalysis.Paper2
