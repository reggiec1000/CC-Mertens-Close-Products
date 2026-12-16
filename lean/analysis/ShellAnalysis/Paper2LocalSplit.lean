import ShellAnalysis.Paper2LocalData
import ShellAnalysis.Paper2LocalStop

/-! # Paper 2, §5. Splitting the finite sum at the first crossing

For fixed g and u, membership in the cofactor list is independent of
the modulus. We impose no coprimality condition on the cofactor. -/
noncomputable section
namespace ShellAnalysis.Paper2
open Finset V08
open scoped Classical

def localU (B P : ℝ) : Finset ℕ :=
  (smoothNumbers ((P+64)*B) P).filter fun u => B ≤ (u:ℝ)

def localPairs (A B P : ℝ) := smoothNumbers A P ×ˢ localU B P

def crossingRows (A B P : ℝ) (q : ℕ) : Finset (ℕ × ℕ) :=
  (localPairs A B P).filter fun z =>
    (z.1*z.2).gcd q = z.1 ∧ stopped B q (z.1*z.2)

def unhit (X P B : ℝ) (q : ℕ) : Finset ℕ :=
  (smoothNumbers X P).filter fun n => ¬ ∃ m, localPrefix n m ∧ stopped B q m

def localCell (X P : ℝ) (m : ℕ) : Finset ℕ :=
  (smoothNumbers X P).filter fun n => localPrefix n m

def localD (X P : ℝ) (m : ℕ) : Finset ℕ :=
  (localCell X P m).image (fun n => n/m)

def rowPoly (X P : ℝ) (c : ℕ → ℂ) (z : ℕ × ℕ) (v : ℝ) : ℂ :=
  trigPoly (localD X P (z.1*z.2)) (fun d => c (z.1*z.2*d)) (((z.1*z.2:ℕ):ℝ)*v)

variable {X P A B : ℝ} {q n : ℕ}

theorem local_unhit_card (hq : 0 < q) :
    (unhit X P B q).card ≤ q.divisors.card * psi B P := by
  rw [psi, ← card_product]
  apply card_le_card_of_injOn (fun n => (n.gcd q,n/n.gcd q))
  · intro n h
    obtain ⟨hs,ht⟩ := mem_filter.mp h
    have hn := mem_smoothNumbers.mp hs
    have hd := smooth_closed hn (quotient_factor (Nat.gcd_dvd_left n q))
    refine mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right n q,hq.ne'⟩,
      mem_smoothNumbers.mpr ⟨hd.1,?_,hd.2.2⟩⟩
    exact (lt_of_not_ge fun he => ht (local_stop_exists hn.1 hq he)).le
  · intro n _ l _ e
    have h := congrArg (fun z : ℕ × ℕ => z.1*z.2) e
    simpa only [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)] using h

theorem localD_subset {m : ℕ} {Y : ℝ} (hm : 0 < m) (hy : X ≤ Y*m) :
    localD X P m ⊆ smoothNumbers Y P := by
  intro d hd
  obtain ⟨n,h,rfl⟩ := mem_image.mp hd
  obtain ⟨hs,ht⟩ := mem_filter.mp h
  have hn := mem_smoothNumbers.mp hs
  have hv := localPrefix_dvd hn.1 ht
  have hh := smooth_closed hn (quotient_factor hv)
  refine mem_smoothNumbers.mpr ⟨hh.1,?_,hh.2.2⟩
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr hm : (0:ℝ) < m)
  rw [← Nat.cast_mul, Nat.div_mul_cancel hv]
  exact hn.2.1.trans hy

theorem rowPoly_eq (X P : ℝ) (c : ℕ → ℂ) (z : ℕ × ℕ) (v : ℝ) :
    rowPoly X P c z v = trigPoly (localCell X P (z.1*z.2)) c v := by
  let m := z.1*z.2
  have hd (n : ℕ) (h : n ∈ localCell X P m) : m*(n/m) = n :=
    Nat.mul_div_cancel' (localPrefix_dvd (mem_smoothNumbers.mp (mem_filter.mp h).1).1
      (mem_filter.mp h).2)
  unfold rowPoly trigPoly localD
  have hinj : Set.InjOn (fun n => n/m) ↑(localCell X P m) := by
    intro n hn l hl he
    exact (hd n hn).symm.trans ((congrArg (fun d => m*d) he).trans (hd l hl))
  rw [sum_image hinj]
  refine sum_congr rfl fun n hn => ?_
  have he := hd n hn
  have hcast := congrArg (fun n : ℕ => (n:ℝ)) he
  rw [Nat.cast_mul] at hcast
  change c (m*(n/m)) * Complex.exp ((2*Real.pi*((n/m:ℕ):ℝ)*((m:ℝ)*v):ℝ)*Complex.I) = _
  rw [he, show 2*Real.pi*((n/m:ℕ):ℝ)*((m:ℝ)*v) = 2*Real.pi*(n:ℝ)*v by
    rw [← hcast]; ring]

private theorem row_encoding {z : ℕ × ℕ} (h : z ∈ crossingRows A B P q) :
    ((z.1*z.2).gcd q,(z.1*z.2)/((z.1*z.2).gcd q)) = z := by
  obtain ⟨h₀,he,_⟩ := mem_filter.mp h
  have hg := (mem_smoothNumbers.mp (mem_product.mp h₀).1).1
  rw [he,Nat.mul_div_cancel_left _ (show 0 < z.1 from hg)]

private theorem local_assignment (hn : SmoothTo X P n) (hq : 0 < q)
    (ha : (q:ℝ) ≤ A) (hp : 1 ≤ P) (hb : 1/64 ≤ B)
    {m : ℕ} (hm : localPrefix n m) (hs : stopped B q m) :
    ∃ z ∈ crossingRows A B P q, z.1*z.2 = m := by
  have hd := Nat.gcd_dvd_left m q
  have he := Nat.mul_div_cancel' hd
  have hl := smooth_closed hn (localPrefix_dvd hn.1 hm)
  have hg := smooth_closed hl hd
  have hu := smooth_closed hl (quotient_factor hd)
  have hv := local_stop_bounds hn hq hp hb hm hs
  have hga : ((m.gcd q):ℝ) ≤ A :=
    (Nat.cast_le.mpr (Nat.le_of_dvd hq (Nat.gcd_dvd_right m q))).trans ha
  refine ⟨(m.gcd q,m/(m.gcd q)),mem_filter.mpr ⟨mem_product.mpr ⟨mem_smoothNumbers.mpr
    ⟨hg.1,hga,hg.2.2⟩,mem_filter.mpr ⟨mem_smoothNumbers.mpr ⟨hu.1,hv.2,hu.2.2⟩,hv.1⟩⟩,?_⟩,he⟩
  change (m.gcd q * (m / m.gcd q)).gcd q = m.gcd q ∧ stopped B q (m.gcd q * (m / m.gcd q))
  rw [he]
  exact ⟨rfl,hs⟩

theorem local_split (hq : 0 < q) (ha : (q:ℝ) ≤ A) (hp : 1 ≤ P) (hb : 1/64 ≤ B)
    (X : ℝ) (c : ℕ → ℂ) (v : ℝ) :
    trigPoly (smoothNumbers X P) c v = trigPoly (unhit X P B q) c v +
      ∑ z ∈ crossingRows A B P q, rowPoly X P c z v := by
  simp_rw [rowPoly_eq]
  unfold trigPoly unhit localCell
  simp_rw [sum_filter]
  rw [sum_comm, ← sum_add_distrib]
  refine sum_congr rfl fun n hn => ?_
  have h := mem_smoothNumbers.mp hn
  by_cases he : ∃ m, localPrefix n m ∧ stopped B q m
  · rw [ite_eq_right (not_not.mpr he),zero_add]
    obtain ⟨m,hm,hs⟩ := he
    obtain ⟨z,hz,hzm⟩ := local_assignment h hq ha hp hb hm hs
    rw [sum_eq_single_of_mem z hz]
    · rw [hzm,ite_eq_left hm]
    intro w hw hne
    apply ite_eq_right
    intro hw'
    have heq := local_stop_unique h.1 hw' (mem_filter.mp hw).2.2 hm hs
    apply hne
    rw [← row_encoding hw, ← row_encoding hz, heq, hzm]
  · rw [ite_eq_left he, sum_eq_zero, add_zero]
    intro z hz
    exact ite_eq_right fun h₁ => he ⟨_,h₁,(mem_filter.mp hz).2.2⟩

end ShellAnalysis.Paper2
