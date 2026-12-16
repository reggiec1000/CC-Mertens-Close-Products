import ShellAnalysis.Paper2Data
import ShellAnalysis.Paper2Dilations
import Mathlib.Combinatorics.Additive.PluenneckeRuzsa

/-! # Paper 2, §3.2. Translating sums and controlling differences

Each residue sum has a lift to A+A divisible by g. Adding the multiples
of the original modulus gives disjoint translates in 3A. In the residue
ring the Plünnecke–Ruzsa inequality controls E−E and 3E−2E.
-/
namespace ShellAnalysis.Paper2
open Finset
open scoped Pointwise

theorem translate_bound {A H : Finset ℕ} {q q₀ g : ℕ} [NeZero q] {E : Finset (ZMod q)}
    (hq : q₀ = g*q) (hq₀ : 0 < q₀) (hH : ∀ c ∈ H, q₀*c ∈ A)
    (hE : ∀ e ∈ E, ∃ k : ℕ, g*k ∈ A ∧ (k:ZMod q) = e) :
    ((E+E).card:ℝ) * H.card ≤ (((A+A)+A).card:ℝ) := by
  have hg : 0 < g := Nat.pos_of_mul_pos_right (hq ▸ hq₀ : 0 < g*q)
  have hl : ∀ z : ZMod q, ∃ n : ℕ, z ∈ E+E → g*n ∈ A+A ∧ (n:ZMod q) = z := by
    intro z
    by_cases hz : z ∈ E+E
    · obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hz
      obtain ⟨k,hk,rfl⟩ := hE x hx
      obtain ⟨l,hl,rfl⟩ := hE y hy
      exact ⟨k+l, fun _ => ⟨by rw [Nat.mul_add]; exact add_mem_add hk hl, Nat.cast_add _ _⟩⟩
    · exact ⟨0,fun h => (hz h).elim⟩
  choose n hn using hl
  rw [← Nat.cast_mul, ← card_product, Nat.cast_le]
  apply card_le_card_of_injOn (fun p => g*n p.1 + q₀*p.2)
  · rintro ⟨x,c⟩ h
    obtain ⟨hx,hc⟩ := mem_product.mp h
    exact add_mem_add (hn x hx).1 (hH c hc)
  · rintro ⟨x,c⟩ hx ⟨y,d⟩ hy h
    change g*n x + q₀*c = g*n y + q₀*d at h
    rw [hq, Nat.mul_assoc, Nat.mul_assoc, ← Nat.mul_add, ← Nat.mul_add] at h
    have he : n x + q*c = n y + q*d := Nat.eq_of_mul_eq_mul_left hg h
    have hm := congrArg (fun a : ℕ => (a:ZMod q)) he
    simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero,
      (hn x (mem_product.mp hx).1).2, (hn y (mem_product.mp hy).1).2] at hm
    subst y
    exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left (NeZero.pos q) (Nat.add_left_cancel he))

private theorem sum_diff_bound {q : ℕ} {E : Finset (ZMod q)} {T : ℝ}
    (he : E.Nonempty) (hd : ((E+E).card:ℝ) ≤ (E.card:ℝ)*T) (m n : ℕ) :
    (((m • E) - (n • E)).card:ℝ) ≤ E.card*T^(m+n) := by
  have hp := pluennecke_ruzsa_inequality_nsmul_sub_nsmul_add he E m n
  have hp' := (NNRat.cast_le (K := ℝ)).mpr hp
  push_cast at hp'
  have hpos : 0 < (E.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr he)
  have hr := (div_le_iff₀ hpos).mpr (hd.trans_eq (mul_comm _ _))
  rw [mul_comm (E.card:ℝ)]
  exact hp'.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hr _) hpos.le)

theorem growth_of_doubling {q : ℕ} [NeZero q] {E : Finset (ZMod q)} {T : ℝ}
    (he : E.Nonempty) (hd : ((E+E).card:ℝ) ≤ (E.card:ℝ)*T) :
    ((image₂ (· - ·) E E).card:ℝ) ≤ E.card*T^2 ∧
      ((tripleDifference E).card:ℝ) ≤ E.card*T^5 := by
  constructor
  · simpa only [one_nsmul] using! sum_diff_bound he hd 1 1
  · have hsub : tripleDifference E ⊆ (3:ℕ) • E - (2:ℕ) • E := by
      intro t ht
      obtain ⟨r,hr,s,hs,rfl⟩ := mem_image₂.mp ht
      obtain ⟨x,hx,y,hy,rfl⟩ := mem_image₂.mp hr
      obtain ⟨u,hu,v,hv,rfl⟩ := mem_image₂.mp hy
      obtain ⟨w,hw,z,hz,rfl⟩ := mem_image₂.mp hs
      rw [show (3:ℕ) = 2+1 from rfl, add_nsmul, two_nsmul, one_nsmul]
      exact mem_sub.mpr ⟨x+u+w, add_mem_add (add_mem_add hx hu) hw,
        v+z, add_mem_add hv hz, by abel⟩
    exact (Nat.cast_le.mpr (card_le_card hsub)).trans (sum_diff_bound he hd 3 2)

end ShellAnalysis.Paper2
