import ShellAnalysis.Paper2PointData

/-! # Paper 2, §6. Recovering a prefix and separating the coefficients

The first crossing is taken at equality as well. Grouping by the last
prime p and its exponent in d suffices. The right coefficient absorbs
every remaining power of p, even when p also divides m. -/
namespace ShellAnalysis.Paper2
open V08

def factorTail (p m : ℕ) : Prop := ∀ r ∈ m.primeFactorsList, p ≤ r

variable {d m : ℕ}

def factorPrime (d : ℕ) := d.primeFactorsList.getLastD 1

theorem factor_prime_mem (hd : 1 < d) : factorPrime d ∈ d.primeFactorsList := by
  rcases List.eq_nil_or_concat' d.primeFactorsList with h|⟨L,p,h⟩
  · have he := Nat.prod_primeFactorsList (zero_lt_one.trans hd).ne'
    rw [h,List.prod_nil] at he
    exact (hd.ne he).elim
  · simp [factorPrime,h]

theorem factor_prime_le (hd : 1 < d) {r : ℕ} (hr : r.Prime) (hrd : r ∣ d) :
    r ≤ factorPrime d := by
  have h := Nat.mem_primeFactorsList'.mpr ⟨hr,hrd,(zero_lt_one.trans hd).ne'⟩
  simpa [factorPrime,List.getLast?_eq_getLast_of_ne_nil (List.ne_nil_of_mem h)] using
    (Nat.primeFactorsList_sorted d).pairwise.rel_getLast h

theorem factor_prefix (hd : 1 < d) (hm : 0 < m) :
    localPrefix (d*m) d ↔ factorTail (factorPrime d) m := by
  have hd₀ := zero_lt_one.trans hd
  have hdm := Nat.mul_pos hd₀ hm
  have hp := factor_prime_mem hd
  constructor
  · rintro ⟨⟨L,hL⟩,_⟩
    have hs := (Nat.primeFactorsList_sorted (d*m)).pairwise
    rw [← hL,List.pairwise_append] at hs
    have hmul : L.prod = m := by
      apply Nat.eq_of_mul_eq_mul_left hd₀
      have h := congrArg List.prod hL
      rwa [List.prod_append,Nat.prod_primeFactorsList hd₀.ne',
        Nat.prod_primeFactorsList hdm.ne'] at h
    have hperm := Nat.primeFactorsList_unique hmul (fun r h =>
      Nat.prime_of_mem_primeFactorsList (n := d*m)
        (by rw [← hL]; exact List.mem_append_right _ h))
    have he := hperm.eq_of_pairwise' hs.2.1 (Nat.primeFactorsList_sorted m).pairwise
    intro r hr
    exact hs.2.2 _ hp r (he.symm ▸ hr)
  · intro h
    have hs : (d.primeFactorsList ++ m.primeFactorsList).Pairwise (· ≤ ·) := by
      refine List.pairwise_append.mpr ⟨(Nat.primeFactorsList_sorted d).pairwise,
        (Nat.primeFactorsList_sorted m).pairwise,?_⟩
      intro p hp' r hr
      obtain ⟨hpr,hpd,_⟩ := Nat.mem_primeFactorsList'.mp hp'
      exact (factor_prime_le hd hpr hpd).trans (h r hr)
    have he := (Nat.perm_primeFactorsList_mul hd₀.ne' hm.ne').symm.eq_of_pairwise'
      hs (Nat.primeFactorsList_sorted _).pairwise
    exact ⟨⟨m.primeFactorsList,he⟩,hd₀⟩

theorem factor_multiplicative {c : ℕ → ℂ} (hc : PointMult c)
    (hd : 1 < d) (hm : 0 < m) (ht : factorTail (factorPrime d) m) :
    c (d*m) = c (d/(factorPrime d)^(d.factorization (factorPrime d))) *
      c ((factorPrime d)^(d.factorization (factorPrime d))*m) := by
  let p := (factorPrime d)
  have hp : p.Prime := Nat.prime_of_mem_primeFactorsList (factor_prime_mem hd)
  have hd₀ := (zero_lt_one.trans hd).ne'
  have hcop : Nat.Coprime (d / p^(d.factorization p)) m := by
    apply Nat.coprime_of_dvd
    intro r hr hrd hrm
    have hle := factor_prime_le hd hr (hrd.trans (Nat.ordCompl_dvd d p))
    have hge := ht r (Nat.mem_primeFactorsList'.mpr ⟨hr,hrm,hm.ne'⟩)
    have he : r = p := le_antisymm hle hge
    rw [he] at hrd
    exact Nat.not_dvd_ordCompl hp hd₀ hrd
  have hpow : Nat.Coprime (d / p^(d.factorization p)) (p^(d.factorization p)) :=
    hp.coprime_pow_of_not_dvd (Nat.not_dvd_ordCompl hp hd₀)
  have h := hc _ _ (Nat.ordCompl_pos p hd₀) (Nat.mul_pos (Nat.ordProj_pos d p) hm)
    (hpow.mul_right hcop)
  rw [← mul_assoc,Nat.div_mul_cancel (Nat.ordProj_dvd d p)] at h
  exact h

end ShellAnalysis.Paper2
