import ShellAnalysis.Paper2Wide

/-! # Paper 2, Theorem 4. Stopping in the ordered prime factor list

A prefix includes repeated prime factors in their canonical order. Stop
at the first product m with m/gcd(m,q) ≥ B. Deleting the last factor
bounds the overshoot by P for a nonempty prefix. The empty prefix
costs at most 64 times the threshold when B ≥ 1/64. -/
namespace ShellAnalysis.Paper2
open V08

def localPrefix (n m : ℕ) : Prop :=
  m.primeFactorsList <+: n.primeFactorsList ∧ 0 < m

def stopped (B : ℝ) (q m : ℕ) : Prop :=
  B ≤ ((m / m.gcd q : ℕ) : ℝ) ∧
  ∀ l : ℕ, localPrefix m l → l ≠ m → ((l / l.gcd q : ℕ) : ℝ) < B

theorem localPrefix_dvd {n m : ℕ} (hn : 0 < n) (h : localPrefix n m) : m ∣ n := by
  obtain ⟨⟨L,hL⟩,hm⟩ := h
  have hp := congrArg List.prod hL
  rw [List.prod_append,Nat.prod_primeFactorsList hm.ne',Nat.prod_primeFactorsList hn.ne'] at hp
  exact ⟨L.prod,hp.symm⟩

theorem local_stop_exists {n q : ℕ} {B : ℝ} (hn : 0 < n) (_hq : 0 < q)
    (h : B ≤ ((n / n.gcd q : ℕ) : ℝ)) : ∃ m, localPrefix n m ∧ stopped B q m := by
  classical
  have hex : ∃ m : ℕ, localPrefix n m ∧ B ≤ ((m / m.gcd q : ℕ) : ℝ) :=
    ⟨n,⟨by simp,hn⟩,h⟩
  obtain ⟨hm,hB⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex,hm,hB,?_⟩
  intro l hl hne
  apply lt_of_not_ge
  intro hge
  have hln : localPrefix n l := ⟨hl.1.trans hm.1,hl.2⟩
  exact hne (le_antisymm (Nat.le_of_dvd hm.2 (localPrefix_dvd hm.2 hl))
    (Nat.find_min' hex ⟨hln,hge⟩))

theorem local_stop_unique {n q m l : ℕ} {B : ℝ} (_hn : 0 < n)
    (hm : localPrefix n m) (hs : stopped B q m)
    (hl : localPrefix n l) (ht : stopped B q l) : m = l := by
  by_contra hne
  rcases List.prefix_or_prefix_of_prefix hm.1 hl.1 with h|h
  · exact hs.1.not_gt (ht.2 m ⟨h,hm.2⟩ hne)
  · exact ht.1.not_gt (hs.2 l ⟨h,hl.2⟩ (Ne.symm hne))

private theorem local_last {m : ℕ} (hm : 0 < m) (hne : m ≠ 1) :
    ∃ l p : ℕ, localPrefix m l ∧ l ≠ m ∧ Nat.Prime p ∧ m = l*p := by
  rcases List.eq_nil_or_concat' m.primeFactorsList with h|⟨L,p,h⟩
  · have hp := Nat.prod_primeFactorsList hm.ne'
    rw [h,List.prod_nil] at hp
    exact (hne hp.symm).elim
  have hL : L <+: m.primeFactorsList := ⟨[p],h.symm⟩
  have hp : Nat.Prime p := Nat.prime_of_mem_primeFactorsList (n := m) (by rw [h]; simp)
  have hmul : m = L.prod*p := by
    have hv := Nat.prod_primeFactorsList hm.ne'
    rw [h,List.prod_append,List.prod_singleton] at hv
    exact hv.symm
  have hl : 0 < L.prod := Nat.pos_of_dvd_of_pos ⟨p,hmul⟩ hm
  have hperm := Nat.primeFactorsList_unique (n := L.prod) (l := L) rfl
    (fun _ hmem => Nat.prime_of_mem_primeFactorsList (hL.subset hmem))
  have hid : L = L.prod.primeFactorsList :=
    hperm.eq_of_pairwise' ((Nat.primeFactorsList_sorted _).pairwise.sublist hL.sublist)
      (Nat.primeFactorsList_sorted _).pairwise
  refine ⟨L.prod,p,⟨by rw [← hid]; exact hL,hl⟩,?_,hp,hmul⟩
  exact (show L.prod < m by
    rw [hmul]
    simpa using Nat.mul_lt_mul_of_pos_left hp.one_lt hl).ne

private theorem local_step {m l p : ℕ} (q : ℕ)
    (hm : 0 < m) (hl : 0 < l) (he : m = l*p) :
    m / m.gcd q ≤ (l / l.gcd q)*p := by
  have hd : l.gcd q ≤ m.gcd q := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left q hm)
    (Nat.gcd_dvd_gcd_of_dvd_left q ⟨p,he⟩)
  apply Nat.le_of_mul_le_mul_right _ (Nat.gcd_pos_of_pos_left q hl)
  calc
    _ ≤ (m / m.gcd q)*m.gcd q := Nat.mul_le_mul_left _ hd
    _ = m := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
    _ = (l / l.gcd q)*p*l.gcd q := by
      rw [mul_right_comm,Nat.div_mul_cancel (Nat.gcd_dvd_left _ _),he]

theorem local_stop_bounds {n q m : ℕ} {B X P : ℝ} (hn : SmoothTo X P n)
    (_hq : 0 < q) (hp : 1 ≤ P) (hb : 1/64 ≤ B)
    (hm : localPrefix n m) (hs : stopped B q m) :
    B ≤ ((m / m.gcd q : ℕ) : ℝ) ∧ ((m / m.gcd q : ℕ) : ℝ) ≤ (P+64)*B := by
  have hb₀ : 0 ≤ B := by linarith only [hb]
  refine ⟨hs.1,?_⟩
  by_cases h : m = 1
  · subst m
    simp only [Nat.gcd_one_left,Nat.div_one,Nat.cast_one]
    linarith only [hb,mul_le_mul_of_nonneg_right hp hb₀]
  obtain ⟨l,p,hpre,hne,hprime,he⟩ := local_last hm.2 h
  have hpP := hn.2.2 p hprime ((show p ∣ m from he.symm ▸ dvd_mul_left p l).trans
    (localPrefix_dvd hn.1 hm))
  have hstep := (Nat.cast_le (α := ℝ)).mpr (local_step q hm.2 hpre.2 he)
  rw [Nat.cast_mul] at hstep
  refine hstep.trans ?_
  rw [mul_comm (P+64)]
  exact mul_le_mul (hs.2 l hpre hne).le (by linarith only [hpP]) (Nat.cast_nonneg _) hb₀

end ShellAnalysis.Paper2
