import ShellAnalysis.Paper2FactorOrder

/-! # Paper 2, §6. The first crossing and the number of coefficient groups

We use the first product at least Q/P. Every proper prefix has product
strictly below Q/P, so even after adjoining the last prime we stay below Q.
The exponent of that prime is at most 2 log X. -/
noncomputable section
namespace ShellAnalysis.Paper2
open Real Finset V08
open scoped Classical

def factorLabel (d : ℕ) : ℕ × ℕ := (factorPrime d,d.factorization (factorPrime d))

def factorGroups (X P : ℝ) : Finset (ℕ × ℕ) :=
  range (⌊P⌋₊+1) ×ˢ range (⌊2*log X⌋₊+1)

def factorLeft (P Q : ℝ) (z : ℕ × ℕ) :=
  (smoothNumbers Q P).filter (fun d => 1 < d ∧ stopped (Q/P) 1 d ∧ factorLabel d = z)

def factorRight (X P Q : ℝ) (z : ℕ × ℕ) :=
  (smoothNumbers (X*P/Q) P).filter (factorTail z.1)

def factorRows (X P Q : ℝ) (z : ℕ × ℕ) :=
  (factorLeft P Q z ×ˢ factorRight X P Q z).filter (fun t => (t.1:ℝ)*t.2 ≤ X)

variable {X P Q B : ℝ} {d : ℕ}

theorem factor_groups_card (hx : 64 ≤ X) (hp : 1 ≤ P) :
    ((factorGroups X P).card : ℝ) ≤ (P+1)*(2*log X+2) := by
  have hl := log_nonneg (show 1 ≤ X by linarith only [hx])
  rw [factorGroups,card_product,card_range,card_range]
  push_cast
  exact mul_le_mul (by linarith only [Nat.floor_le (zero_le_one.trans hp)])
    (by linarith only [Nat.floor_le (by positivity : 0 ≤ 2*log X)]) (by positivity) (by positivity)

theorem factor_group_mem (hd : 1 < d) (h : SmoothTo X P d) :
    factorLabel d ∈ factorGroups X P := by
  let p := factorPrime d
  obtain ⟨hpr,hpd,hd₀⟩ := Nat.mem_primeFactorsList'.mp (factor_prime_mem hd)
  have hp : (2:ℝ) ≤ p := by exact_mod_cast hpr.two_le
  have hlog : 1/2 ≤ log p := by
    refine le_trans ?_ (log_le_log (by norm_num : (0:ℝ) < 2) hp)
    linarith only [one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]
  have hpow : (p:ℝ)^(d.factorization p) ≤ X := by
    rw [← Nat.cast_pow]
    exact (Nat.cast_le.mpr (Nat.ordProj_le p hd₀)).trans h.2.1
  have hp₀ : 0 < (p:ℝ) := by linarith only [hp]
  have hle := log_le_log (by positivity) hpow
  rw [log_pow] at hle
  have he : (d.factorization p:ℝ) ≤ 2*log X := by
    linarith only [hle,mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) (d.factorization p))]
  exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (h.2.2 _ hpr hpd))),
    mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor he))⟩

theorem factor_crossing (hd : SmoothTo X P d) (hb : 1 < B) (hs : stopped B 1 d) :
    1 < d ∧ B ≤ (d:ℝ) ∧ (d:ℝ) ≤ B*P := by
  have hdB : B ≤ (d:ℝ) := by simpa using hs.1
  have hd₁ : 1 < d := Nat.one_lt_cast.mp (hb.trans_le hdB)
  refine ⟨hd₁,hdB,?_⟩
  rcases List.eq_nil_or_concat' d.primeFactorsList with h|⟨L,p,h⟩
  · exact (by have hmem := factor_prime_mem hd₁; rw [h] at hmem; simp at hmem)
  have hL : L <+: d.primeFactorsList := ⟨[p],h.symm⟩
  have hp : Nat.Prime p := Nat.prime_of_mem_primeFactorsList (n := d) (by rw [h]; simp)
  have he : d = L.prod*p := by
    have hv := Nat.prod_primeFactorsList (zero_lt_one.trans hd₁).ne'
    rw [h,List.prod_append,List.prod_singleton] at hv
    exact hv.symm
  have hl : 0 < L.prod := Nat.pos_of_dvd_of_pos ⟨p,he⟩ hd.1
  have hperm := Nat.primeFactorsList_unique (n := L.prod) (l := L) rfl
    (fun _ hmem => Nat.prime_of_mem_primeFactorsList (hL.subset hmem))
  have hid : L = L.prod.primeFactorsList :=
    hperm.eq_of_pairwise' ((Nat.primeFactorsList_sorted _).pairwise.sublist hL.sublist)
      (Nat.primeFactorsList_sorted _).pairwise
  have hlt : L.prod < d := by rw [he]; simpa using Nat.mul_lt_mul_of_pos_left hp.one_lt hl
  have hpre : (L.prod:ℝ) < B := by
    simpa using hs.2 L.prod ⟨by rw [← hid]; exact hL,hl⟩ hlt.ne
  have hpp := hd.2.2 p hp (he.symm ▸ dvd_mul_left p L.prod)
  rw [he,Nat.cast_mul]
  exact mul_le_mul hpre.le hpp (Nat.cast_nonneg _) (zero_le_one.trans hb.le)

end ShellAnalysis.Paper2
