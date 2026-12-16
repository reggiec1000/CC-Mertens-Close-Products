import ShellAnalysis.Total08

/-!
# Passing from smooth numbers to products of primes in §3

The two inputs at a single scale are the companion energy inequality of
Lemma 2.5 and a uniform upper bound for the count of smooth numbers.
The proof below checks set membership and the change of exponents.
-/

noncomputable section
namespace ShellAnalysis.V08
open Real Finset ShellAnalysis.V07

def SmoothTo (X P : ℝ) (n : ℕ) : Prop :=
  1 ≤ n ∧ (n:ℝ) ≤ X ∧ ∀ p : ℕ, Nat.Prime p → p ∣ n → (p:ℝ) ≤ P

def smoothNumbers (X P : ℝ) : Finset ℕ := by
  classical
  exact (Icc 1 ⌊X⌋₊).filter (SmoothTo X P)

theorem mem_smoothNumbers {n : ℕ} {X P : ℝ} :
    n ∈ smoothNumbers X P ↔ SmoothTo X P n := by
  classical
  rw [smoothNumbers, mem_filter]
  exact ⟨And.right, fun h => ⟨mem_Icc.mpr ⟨h.1, Nat.le_floor h.2.1⟩, h⟩⟩

def psi (X P : ℝ) : ℕ := (smoothNumbers X P).card

/-- The analytic inputs are explicit hypotheses, at the indicated scale. -/
def SmoothAt (ρ ε X P : ℝ) : Prop :=
  (∀ A : Finset ℕ, (∀ n ∈ A, SmoothTo X P n) →
    energy A ≤ (psi X P:ℝ)^3 * X^(-ρ)) ∧
  (psi X P:ℝ) ≤ X ^ (1 - log (log X) / log P + ε/6)

theorem bandProduct_smooth {ps : Finset ℕ} {n v : ℕ} {a J : ℝ}
    (hp : ∀ p ∈ ps, Nat.Prime p ∧ exp (a*(1-4/J)) ≤ (p:ℝ) ∧ (p:ℝ) ≤ exp a)
    (hn : n ∈ bandProducts ps v) : SmoothTo ((exp a)^v) (exp a) n := by
  have hupper := (bandProduct_size (fun p h => (hp p h).2) hn).2
  obtain ⟨g,hg,rfl⟩ := mem_image.mp hn
  have h (i : Fin v) := hp (g i) (Fintype.mem_piFinset.mp hg i)
  refine ⟨Finset.prod_pos (fun i _ => (h i).1.pos), hupper, ?_⟩
  intro p hprime hd
  obtain ⟨i, _, hi⟩ := (hprime.prime.dvd_finsetProd_iff g).mp hd
  exact (Nat.cast_le.mpr (Nat.le_of_dvd (h i).1.pos hi)).trans (h i).2.2

/-- The loss from changing log log X to J costs at most ε/6 before
cubing. Together with the error in the smooth count this costs ε. -/
theorem energy_of_smooth {ps : Finset ℕ} {v : ℕ} {a H J ρ ε : ℝ}
    (ha : 0 < a) (_hJ : 20 ≤ J) (hlog : J = log H) (hH : 0 < H)
    (hHv : H/5 ≤ (v:ℝ)*a) (hlarge : 6*log 5 ≤ a*ε)
    (hp : ∀ p ∈ ps, Nat.Prime p ∧ exp (a*(1-4/J)) ≤ (p:ℝ) ∧ (p:ℝ) ≤ exp a)
    (h : SmoothAt ρ ε ((exp a)^v) (exp a)) :
    energy (bandProducts ps v) ≤ ((exp a)^v)^(3*(1-J/a)-ρ+ε) := by
  let X := (exp a)^v
  have hX : 1 ≤ X := one_le_pow₀ (Real.one_le_exp ha.le)
  have hX₀ : 0 < X := lt_of_lt_of_le zero_lt_one hX
  have hlow : J - log 5 ≤ log (log X) := by
    rw [hlog, ← Real.log_div hH.ne' (by norm_num : (5:ℝ) ≠ 0)]
    apply Real.log_le_log (by positivity)
    unfold X
    rw [Real.log_pow, Real.log_exp]
    exact hHv
  have hdiff : (J-log (log X))/a ≤ ε/6 :=
    (div_le_iff₀ ha).mpr (by linarith only [hlow, hlarge])
  rw [sub_div] at hdiff
  have hpsi : (psi X (exp a):ℝ) ≤ X ^ (1-J/a+ε/3) := by
    refine h.2.trans (Real.rpow_le_rpow_of_exponent_le hX ?_)
    rw [Real.log_exp]
    change 1 - log (log X)/a + ε/6 ≤ 1-J/a+ε/3
    linarith only [hdiff]
  refine (h.1 _ (fun _ hn => bandProduct_smooth hp hn)).trans ?_
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hpsi 3)
    (Real.rpow_nonneg hX₀.le (-ρ))).trans ?_
  rw [← Real.rpow_mul_natCast hX₀.le, ← Real.rpow_add hX₀]
  exact le_of_eq (congrArg (fun y : ℝ => X ^ y) (by push_cast; ring))

end ShellAnalysis.V08
