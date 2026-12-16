import ShellAnalysis.LowerBlock08
import ShellAnalysis.ConductorDyadic08
import ShellAnalysis.NearbyCharacters08
import ShellAnalysis.LowerSum08

/-! # Paper 1, §4.3. From conductor blocks to all nearby pairs

For each admissible cancellation length every remaining product
contains a divisor with exactly floor(H/(8a)) factors. This lets us
use a single family of moduli uniformly across all the lengths.
-/
noncomputable section
namespace ShellAnalysis.V08
open Finset Real V07

variable {H J a C E : ℝ} {ps : Finset ℕ}

theorem lower_modulus_size (s : LowerScale H J a)
    (hp : ∀ p ∈ ps, Nat.Prime p ∧ exp (a*(1-4/J)) ≤ (p:ℝ) ∧ (p:ℝ) ≤ exp a)
    (d : ℕ) (hd : d ∈ lowerModuli ps H a) : 0 < d ∧ (d:ℝ) ≤ exp (H/8) := by
  refine ⟨band_pos (fun p h => (hp p h).1) hd, ?_⟩
  refine (bandProduct_size (fun p h => (hp p h).2) hd).2.trans ?_
  rw [← exp_natCast_mul, exp_le_exp]
  exact s.modulus_size.1

theorem lower_moment (s : LowerScale H J a) (hc : 0 < C) (hs : LargeSieveAt C)
    (hp : ∀ p ∈ ps, Nat.Prime p ∧ exp (a*(1-4/J)) ≤ (p:ℝ) ∧ (p:ℝ) ≤ exp a)
    (he : E ≤ J/a*H/100) {u : ℕ} (hu : H/(2*a) < (u:ℝ)) :
    exp E * bandMoment ps (lowerModuli ps H a) J u ≤ (200:ℝ)^u*(2*C+2) := by
  have h8 : 8 ≤ H := by linarith only [s.room,s.ja,s.large]
  let B := (200:ℝ)^u*(2*C+2)
  have hb : 0 ≤ B := by unfold B; positivity
  have h := dyadic_conductors (ps := ps) (J := J) (u := u)
    (B := exp (-(J/a)*H/80)*exp a * B) h8 (by positivity)
    (lower_modulus_size s hp) (fun _ hf hf' => lower_block s hc hs hp hf hf' hu)
  refine (mul_le_mul_of_nonneg_left h (exp_pos _).le).trans ?_
  change exp E * (H * (exp (-(J/a)*H/80)*exp a * B)) ≤ B
  rw [← mul_assoc H, ← mul_assoc (exp E)]
  exact mul_le_of_le_one_left hb (s.absorb_blocks he)

theorem lower_orders (s : LowerScale H J a) (hz : 0 ≤ E) (he : E ≤ J/a*H/100)
    {c : ℕ} (hc : c ∈ cancelLengths ⌊(H+E)/a⌋₊ (a*(1-4/J)) E) :
    let u := ⌊(H+E)/a⌋₊-c
    ⌊H/(8*a)⌋₊ ≤ u ∧ H/(2*a) < (u:ℝ) := by
  have hh : 20*a ≤ H := by linarith only [s.pos,s.room]
  have hE : E ≤ H/50 := by
    linarith only [he,s.hpos,mul_le_mul_of_nonneg_right s.upper s.hpos.le]
  have hf : log 1 ≤ H/8 := by rw [log_one]; exact div_nonneg s.hpos.le (by norm_num)
  have ht := (conductor_orders (J := J) s.pos (by linarith only [s.large]) hh hz hE
    (c := c) (mem_filter.mp hc).2 le_rfl hf).2.2.2
  intro u
  have hℓ := s.modulus_size.1
  have ha := s.pos
  have hu : H < (u:ℝ)*(2*a) := (div_lt_iff₀ (by positivity : 0 < 2*a)).mp ht
  have hcast : (⌊H/(8*a)⌋₊:ℝ) ≤ u := le_of_mul_le_mul_right
    (by linarith only [hu,hℓ,s.hpos]) ha
  exact ⟨Nat.cast_le.mp hcast,ht⟩

theorem lower_pairs (s : LowerScale H J a) (hc : 0 < C) (hs : LargeSieveAt C)
    (hp : ∀ p ∈ ps, Nat.Prime p ∧ exp (a*(1-4/J)) ≤ (p:ℝ) ∧ (p:ℝ) ≤ exp a)
    (hz : 0 ≤ E) (he : E ≤ J/a*H/100) :
    nearbyWeight ps ⌊(H+E)/a⌋₊ (exp E) ≤ ((2*(2*C+2)*300)/J)^⌊(H+E)/a⌋₊ := by
  let r := ⌊(H+E)/a⌋₊
  let I := cancelLengths r (a*(1-4/J)) E
  let M := lowerModuli ps H a
  have hr : 1 ≤ r := by
    apply Nat.le_floor
    rw [Nat.cast_one]
    exact (one_le_div s.pos).mpr (by linarith only [hz,s.pos,s.room])
  have hw : 0 ≤ ∑ p ∈ ps, 1/(p:ℝ) := sum_nonneg fun _ _ => by positivity
  have hcover : ∀ c ∈ I, ∀ m ∈ bandProducts ps (r-c), ∃ d ∈ M, d ∣ m :=
    fun _ h _ hm => band_prefix hm (lower_orders s hz he h).1
  refine (nearby_characters ps M r s.jpos hp (fun d h => (lower_modulus_size s hp d h).1)
    hcover).trans ?_
  exact lower_sum (M := bandMoment ps M J) (I := I) hr (filter_subset _ _) hw
    (critical_mass (by linarith only [s.large]) s.ja hp) s.jpos hc
    (fun _ h => lower_moment s hc hs hp he (lower_orders s hz he h).2)

end ShellAnalysis.V08
