import Std

/-!
Integer reduction for §3.2. Orient a pair with the larger product first.
The common factor and the reduced difference are then positive naturals.
The modulus need only divide the smaller reduced product.
-/

namespace Shell.ClosePairs

/-- The congruence used in the count holds in a reduced residue class. -/
theorem divisor_residue {b b' d : Nat} (hp : 0 < b') (hlt : b' < b)
    (hc : Nat.gcd b b' = 1) (hd : d ∣ b') :
    0 < d ∧ Nat.gcd (b - b') d = 1 ∧ b % d = (b - b') % d := by
  have hle := Nat.le_of_lt hlt
  have hcop : Nat.gcd (b - b') b' = 1 :=
    (Nat.gcd_sub_self_left hle).trans hc
  have hdiv := Nat.gcd_dvd_gcd_of_dvd_right (b - b') hd
  rw [hcop] at hdiv
  refine ⟨Nat.pos_of_dvd_of_pos hd hp, Nat.dvd_one.mp hdiv, ?_⟩
  calc
    b % d = ((b - b') + b') % d := by rw [Nat.sub_add_cancel hle]
    _ = (b - b') % d := by
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, Nat.add_zero, Nat.mod_mod]

/-- A certificate for the ordered input pair, its common factor and reduced pair,
and the positive offset between the reduced products. -/
structure Reduction (n n' D g b b' h : Nat) : Prop where
  common : g = Nat.gcd n n'
  left : n = g * b
  right : n' = g * b'
  g_pos : 0 < g
  right_pos : 0 < b'
  lt : b' < b
  coprime : Nat.gcd b b' = 1
  offset : h = b - b'
  gap : n - n' = g * h
  close : g * h ≤ D
  h_pos : 0 < h
  g_le : g ≤ D
  h_le : h ≤ D
  recover : b' = b - h
  residue : ∀ {d : Nat}, d ∣ b' → 0 < d ∧ Nat.gcd h d = 1 ∧ b % d = h % d

/-- Cancel the actual gcd. No assumption about the prime factors of the
products or their multiplicities is needed for this part of the proof. -/
theorem reduce {n n' D : Nat} (hpos : 0 < n') (hlt : n' < n) (hclose : n - n' ≤ D) :
    Reduction n n' D (Nat.gcd n n') (n / Nat.gcd n n') (n' / Nat.gcd n n')
      (n / Nat.gcd n n' - n' / Nat.gcd n n') := by
  let g := Nat.gcd n n'
  let b := n / g
  let b' := n' / g
  let h := b - b'
  have hl : g * b = n := Nat.mul_div_cancel' (Nat.gcd_dvd_left n n')
  have hr : g * b' = n' := Nat.mul_div_cancel' (Nat.gcd_dvd_right n n')
  have hp : 0 < b' := Nat.div_gcd_pos_of_pos_right n hpos
  have hred : b' < b := by
    apply Nat.lt_of_mul_lt_mul_left (a := g)
    rw [hl, hr]
    exact hlt
  have hc : Nat.gcd b b' = 1 := Nat.gcd_div_gcd_div_gcd_of_pos_right hpos
  have heq : g * h = n - n' := by
    show g * (b - b') = n - n'
    rw [Nat.mul_sub, hl, hr]
  have hprod : 0 < g * h := heq.symm ▸ Nat.sub_pos_of_lt hlt
  have hbound := Nat.le_trans (Nat.le_of_eq heq) hclose
  exact {
    common := rfl
    left := hl.symm
    right := hr.symm
    g_pos := Nat.gcd_pos_of_pos_right n hpos
    right_pos := hp
    lt := hred
    coprime := hc
    offset := rfl
    gap := heq.symm
    close := hbound
    h_pos := Nat.sub_pos_of_lt hred
    g_le := Nat.le_trans (Nat.le_of_dvd hprod (Nat.dvd_mul_right g h)) hbound
    h_le := Nat.le_trans (Nat.le_of_dvd hprod (Nat.dvd_mul_left h g)) hbound
    recover := (Nat.sub_sub_self (Nat.le_of_lt hred)).symm
    residue := fun hd => divisor_residue hp hred hc hd
  }

/-- For fixed common factor the shift range can be shortened to `D / g`. -/
theorem Reduction.h_le_div {n n' D g b b' h : Nat} (p : Reduction n n' D g b b' h) :
    h ≤ D / g := by
  apply (Nat.le_div_iff_mul_le p.g_pos).mpr
  rw [Nat.mul_comm]
  exact p.close

/-- Choose any divisor of the smaller reduced product as the modulus. -/
theorem Reduction.congruence {n n' D g b b' h : Nat} (p : Reduction n n' D g b b' h) :
    ∀ d : Nat, d ∣ b' → b % d = h % d ∧ Nat.gcd h d = 1 := by
  intro d hd
  have hr := p.residue hd
  exact ⟨hr.2.2, hr.2.1⟩

/-- The data counted on the congruence side determine the original pair.
There is no multiplicity from a choice of the complementary factor. -/
theorem Reduction.unique {n n' m m' D g b b' c' h : Nat}
    (p : Reduction n n' D g b b' h) (q : Reduction m m' D g b c' h) :
    b' = c' ∧ n = m ∧ n' = m' := by
  have heq := p.recover.trans q.recover.symm
  exact ⟨heq, p.left.trans q.left.symm,
    p.right.trans ((congrArg (g * ·) heq).trans q.right.symm)⟩

end Shell.ClosePairs
