import ShellAnalysis.Paper2LocalData
import Mathlib.Data.Nat.ModEq

/-! # Paper 2, §5. Overlap of the transformed rational centers

Multiplication by gu sends a/q to a reduced residue with denominator
r = q/g. The integer quotient of a by r distinguishes at most g original
fractions above each reduced center. Distinct reduced centers cannot
occupy the same half-open bin of width (g/A)^2. -/
noncomputable section
namespace ShellAnalysis.Paper2
open Finset

private theorem local_cross_le {n r m s : ℕ} {x y b D : ℝ}
    (hr : 0 < r) (hs : 0 < s) (hr' : (r:ℝ) ≤ D) (hs' : (s:ℝ) ≤ D)
    (hx : x = (n:ℝ) / r) (hy : y = (m:ℝ) / s) (hy' : b ≤ y)
    (hb : ⌊(x-b)*D^2⌋₊ = ⌊(y-b)*D^2⌋₊) :
    n * s ≤ m * r := by
  have hbin : (x-b)*D^2 < (y-b)*D^2 + 1 := by
    have h := Nat.lt_floor_add_one ((x-b)*D^2)
    rw [hb] at h
    exact h.trans_le (add_le_add_left (Nat.floor_le
      (mul_nonneg (sub_nonneg.mpr hy') (sq_nonneg D))) _)
  have hr₀ : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  have hs₀ : 0 < (s:ℝ) := Nat.cast_pos.mpr hs
  have hD := hr₀.trans_le hr'
  by_contra! hlt
  have hxy : y < x := by
    rw [hx,hy,div_lt_div_iff₀ hs₀ hr₀]
    exact_mod_cast hlt
  have h₁ : (m:ℝ)*r+1 ≤ (n:ℝ)*s := by exact_mod_cast Nat.succ_le_of_lt hlt
  have he : (x-y)*((r:ℝ)*s) = (n:ℝ)*s-(m:ℝ)*r := by
    rw [hx,hy]
    field_simp
  have hscale : (r:ℝ)*s ≤ D^2 := by rw [sq]; exact mul_le_mul hr' hs' hs₀.le hD.le
  linarith only [he,h₁,hbin,mul_le_mul_of_nonneg_left hscale (sub_nonneg.mpr hxy.le)]

private structure LocalReduced (A : ℝ) (g u : ℕ) (x : ℕ × ℕ) : Prop where
  den_pos : 0 < x.1/g
  den_le : ((x.1/g:ℕ):ℝ) ≤ A/g
  den_eq : g * (x.1/g) = x.1
  color_lt : x.2 / (x.1/g) < g
  unit : Nat.Coprime u (x.1/g)
  reduced : Nat.Coprime ((u*x.2) % (x.1/g)) (x.1/g)
  value : shiftedCenter (g*u) x = (((u*x.2) % (x.1/g) : ℕ):ℝ) / ((x.1/g:ℕ):ℝ)

private theorem local_reduce {A : ℝ} {g u : ℕ} (hg : 0 < g)
    {x : ℕ × ℕ} (hx : x ∈ activeArcs A g u) : LocalReduced A g u x := by
  obtain ⟨hx',hdiv,hunit⟩ := mem_filter.mp hx
  obtain ⟨_,hA,ha,hcop⟩ := mem_arcSet.mp hx'
  have hq := (Nat.zero_le _).trans_lt ha
  have hr := Nat.div_pos (Nat.le_of_dvd hq hdiv) hg
  have hg₀ : 0 < (g:ℝ) := Nat.cast_pos.mpr hg
  have he := Nat.mul_div_cancel' hdiv
  have he' : (g:ℝ)*((x.1/g:ℕ):ℝ) = (x.1:ℝ) := by exact_mod_cast he
  refine ⟨hr,?_,he,?_,hunit,?_,?_⟩
  · rw [le_div_iff₀ hg₀,mul_comm,he']
    exact hA
  · rw [Nat.div_lt_iff_lt_mul hr,he]
    exact ha
  · have hc := Nat.coprime_mul_iff_left.mpr
      ⟨hunit,hcop.of_dvd_right (Nat.div_dvd_of_dvd hdiv)⟩
    rw [Nat.coprime_iff_gcd_eq_one,← Nat.gcd_rec]
    exact hc.symm
  · have hval : ((g*u:ℕ):ℝ)*center x = ((u*x.2:ℕ):ℝ) / ((x.1/g:ℕ):ℝ) := by
      unfold center
      rw [Nat.cast_mul,Nat.cast_mul,← he']
      field_simp
    rw [shiftedCenter,hval,Int.fract_div_natCast_eq_div_natCast_mod]

private theorem local_recover {A : ℝ} {g u : ℕ} {x y : ℕ × ℕ}
    (hx : LocalReduced A g u x) (hy : LocalReduced A g u y)
    (hc : x.2 / (x.1/g) = y.2 / (y.1/g))
    (hm : (u*x.2 % (x.1/g)) * (y.1/g) = (u*y.2 % (y.1/g)) * (x.1/g)) :
    x = y := by
  have hxy : x.1/g ∣ y.1/g := hx.reduced.symm.dvd_mul_left.mp
    (by rw [hm]; exact dvd_mul_left _ _)
  have hyx : y.1/g ∣ x.1/g := hy.reduced.symm.dvd_mul_left.mp
    (by rw [← hm]; exact dvd_mul_left _ _)
  have he := Nat.dvd_antisymm hxy hyx
  refine Prod.ext (hx.den_eq.symm.trans ((congrArg (g * ·) he).trans hy.den_eq)) ?_
  rw [← he] at hc hm
  have hmod : Nat.ModEq (x.1/g) (u*x.2) (u*y.2) := Nat.eq_of_mul_eq_mul_right hx.den_pos hm
  have hrem : x.2 % (x.1/g) = y.2 % (x.1/g) :=
    Nat.ModEq.cancel_left_of_coprime hx.unit.symm hmod
  exact (Nat.mod_add_div x.2 (x.1/g)).symm.trans
    (by rw [hrem,hc,Nat.mod_add_div])

theorem local_overlap {A h : ℝ} {g u : ℕ} (ha : 1 ≤ A) (hg : 0 < g) (_hu : 0 < u)
    (hh : 0 ≤ h) (t : ℝ) :
    (((activeArcs A g u).filter (fun x => t ∈ Set.Icc (shiftedCenter (g*u) x-h)
      (shiftedCenter (g*u) x+h))).card:ℝ) ≤ (g:ℝ)*(1+2*h*(A/g)^2) := by
  let D := A/(g:ℝ)
  let B := 2*h*D^2
  let S := (activeArcs A g u).filter (fun x => t ∈ Set.Icc (shiftedCenter (g*u) x-h)
    (shiftedCenter (g*u) x+h))
  let T := range g ×ˢ range (⌊B⌋₊+1)
  let code (x : ℕ × ℕ) :=
    (x.2/(x.1/g),⌊(shiftedCenter (g*u) x-(t-h))*D^2⌋₊)
  have hA := zero_lt_one.trans_le ha
  have hB : 0 ≤ B := by unfold B D; positivity
  have hmem : Set.MapsTo code S T := by
    intro x hx
    obtain ⟨hx',hl,_⟩ := mem_filter.mp hx
    refine mem_product.mpr ⟨mem_range.mpr (local_reduce hg hx').color_lt,
      mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono ?_))⟩
    exact mul_le_mul_of_nonneg_right (by linarith only [hl]) (sq_nonneg D)
  have hinj : Set.InjOn code S := by
    intro x hx y hy he
    obtain ⟨hx',_,hx₁⟩ := mem_filter.mp hx
    obtain ⟨hy',_,hy₁⟩ := mem_filter.mp hy
    have rx := local_reduce hg hx'
    have ry := local_reduce hg hy'
    have hxy := congrArg Prod.snd he
    apply local_recover rx ry (congrArg Prod.fst he)
    apply le_antisymm
    · exact local_cross_le rx.den_pos ry.den_pos rx.den_le ry.den_le rx.value ry.value
        (show t-h ≤ shiftedCenter (g*u) y by linarith only [hy₁]) hxy
    · exact local_cross_le ry.den_pos rx.den_pos ry.den_le rx.den_le ry.value rx.value
        (show t-h ≤ shiftedCenter (g*u) x by linarith only [hx₁]) hxy.symm
  have hc := card_le_card_of_injOn code hmem hinj
  unfold T at hc
  rw [card_product,card_range,card_range] at hc
  refine (Nat.cast_le.mpr hc : (S.card:ℝ) ≤ _).trans ?_
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg g)
  change (⌊B⌋₊:ℝ)+1 ≤ 1+B
  rw [add_comm]
  exact add_le_add_right (Nat.floor_le hB) _

end ShellAnalysis.Paper2
