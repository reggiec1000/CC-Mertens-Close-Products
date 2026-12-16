import ShellAnalysis.Paper2Point

/-! # Paper 2, §7. Rational approximation for the closed unit interval

Place n+1 fractional parts into n half-open bins. With n = ⌊√X⌋ this
gives Q ≤ 3√X after reduction. The rational endpoint 1 is represented
by the reduced center 0/1 translated by one. -/
noncomputable section
namespace ShellAnalysis.Paper2
open Real Finset

private theorem moment_pigeonhole (t : ℝ) {n : ℕ} (hn : 0 < n) :
    ∃ k : ℕ, 0 < k ∧ k ≤ n ∧ ∃ j : ℤ, |(k:ℝ)*t-j| * (n:ℝ) < 1 := by
  let f (m : ℕ) := ⌊Int.fract ((m:ℝ)*t) * n⌋₊
  have hn₀ : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hc : (range n).card < (range (n+1)).card := by simp
  have hf : ∀ m ∈ range (n+1), f m ∈ range n := by
    intro m _
    apply mem_range.mpr
    exact (Nat.floor_lt (mul_nonneg (Int.fract_nonneg _) hn₀.le)).mpr
      (mul_lt_of_lt_one_left hn₀ (Int.fract_lt_one _))
  obtain ⟨a,ha,b,hb,hab,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hc hf
  obtain ⟨x,y,hxy,hy,heq⟩ : ∃ x y : ℕ, x < y ∧ y ≤ n ∧ f x = f y := by
    rcases lt_or_gt_of_ne hab with h|h
    · exact ⟨a,b,h,Nat.le_of_lt_succ (mem_range.mp hb),he⟩
    · exact ⟨b,a,h,Nat.le_of_lt_succ (mem_range.mp ha),he.symm⟩
  refine ⟨y-x,Nat.sub_pos_of_lt hxy,(Nat.sub_le y x).trans hy,
    ⌊(y:ℝ)*t⌋-⌊(x:ℝ)*t⌋,?_⟩
  let F (m : ℕ) := Int.fract ((m:ℝ)*t) * n
  have hs (m : ℕ) : (f m:ℝ) ≤ F m := Nat.floor_le (mul_nonneg (Int.fract_nonneg _) hn₀.le)
  have hs' (m : ℕ) : F m < (f m:ℝ)+1 := Nat.lt_floor_add_one _
  have he' : (((y-x:ℕ):ℝ)*t-((⌊(y:ℝ)*t⌋-⌊(x:ℝ)*t⌋:ℤ):ℝ))*(n:ℝ) = F y - F x := by
    rw [Nat.cast_sub hxy.le,Int.cast_sub]
    unfold F Int.fract
    ring
  rw [← abs_of_pos hn₀,← abs_mul,he',abs_lt]
  have he'' : (f x:ℝ) = (f y:ℝ) := by rw [heq]
  constructor <;> linarith only [he'',hs x,hs' x,hs y,hs' y]

private theorem moment_rational {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    {n : ℕ} (hn : 0 < n) :
    ∃ k : ℕ, 0 < k ∧ k ≤ n ∧ ∃ a : ℕ, a ≤ k ∧
      (k:ℝ)*|t-(a:ℝ)/k| * (n:ℝ) ≤ 1 := by
  obtain ⟨k,hk,hkn,j,hj⟩ := moment_pigeonhole t hn
  have hk₀ : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  have hn₁ : 1 ≤ (n:ℝ) := Nat.one_le_cast.mpr hn
  obtain ⟨hl,hu⟩ := abs_lt.mp ((le_mul_of_one_le_right (abs_nonneg _) hn₁).trans_lt hj)
  have hj₀ : 0 ≤ j := by
    have h : (-1:ℝ) < j := by linarith only [hu,mul_nonneg hk₀.le ht.1]
    have h' : (-1:ℤ) < j := by exact_mod_cast h
    omega
  have hj₁ : j ≤ (k:ℤ) := by
    have h : (j:ℝ) < k+1 := by
      linarith only [hl,mul_le_mul_of_nonneg_left ht.2 hk₀.le]
    have h' : j < (k:ℤ)+1 := by exact_mod_cast h
    omega
  refine ⟨k,hk,hkn,j.toNat,by omega,?_⟩
  have hej : (j.toNat:ℝ) = j := by exact_mod_cast Int.toNat_of_nonneg hj₀
  rw [hej,show (k:ℝ)*|t-(j:ℝ)/k| = |(k:ℝ)*t-j| by
    rw [← abs_of_pos hk₀,← abs_mul,abs_of_pos hk₀,mul_sub,mul_div_cancel₀ _ hk₀.ne']]
  exact hj.le

private theorem moment_reduce {k a : ℕ} (hk : 0 < k) (ha : a ≤ k) :
    ∃ x : ℕ × ℕ, 0 < x.1 ∧ x.1 ≤ k ∧ x.2 < x.1 ∧ Nat.Coprime x.2 x.1 ∧
      ∃ j ∈ range 2, (a:ℝ)/k = center x + (j:ℝ) := by
  rcases ha.eq_or_lt with rfl|hlt
  · refine ⟨(1,0),by decide,hk,by decide,by decide,1,by decide,?_⟩
    have h : 0 < (a:ℝ) := Nat.cast_pos.mpr hk
    simp [center,div_self h.ne']
  let g := Nat.gcd a k
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hk
  have hgk : g ∣ k := Nat.gcd_dvd_right _ _
  have hga : g ∣ a := Nat.gcd_dvd_left _ _
  have he := Nat.div_mul_cancel hgk
  have he' := Nat.div_mul_cancel hga
  have hq := Nat.div_pos (Nat.le_of_dvd hk hgk) hg
  refine ⟨(k/g,a/g),hq,Nat.div_le_self _ _,?_,
    Nat.coprime_div_gcd_div_gcd hg,0,by decide,?_⟩
  · apply (Nat.div_lt_iff_lt_mul hg).mpr
    exact hlt.trans_eq he.symm
  · have hg₀ : 0 < (g:ℝ) := Nat.cast_pos.mpr hg
    have h₁ : ((k/g:ℕ):ℝ)*g = k := by exact_mod_cast he
    have h₂ : ((a/g:ℕ):ℝ)*g = a := by exact_mod_cast he'
    simp only [center,Nat.cast_zero,add_zero]
    exact (congrArg₂ (fun u v : ℝ => u/v) h₂.symm h₁.symm).trans
      (mul_div_mul_right _ _ hg₀.ne')

theorem moment_dirichlet {X t : ℝ} (hx : 1 ≤ X) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∃ x : ℕ × ℕ, 0 < x.1 ∧ x.2 < x.1 ∧ Nat.Coprime x.2 x.1 ∧
      ∃ j ∈ range 2, ∃ ξ : ℝ, t = center x + ξ + (j:ℝ) ∧
        (x.1:ℝ)*(1+X*|ξ|) ≤ 3*√X := by
  have hx₀ := zero_lt_one.trans_le hx
  have hs₀ := Real.sqrt_pos.mpr hx₀
  have hs : 1 ≤ √X := by simpa using Real.sqrt_le_sqrt hx
  let n := ⌊√X⌋₊
  have hn : 1 ≤ n := (Nat.le_floor_iff hs₀.le).mpr (by simpa using hs)
  have hnx : (n:ℝ) ≤ √X := Nat.floor_le hs₀.le
  have hn' : √X ≤ 2*(n:ℝ) := by
    have h : 1 ≤ (n:ℝ) := Nat.one_le_cast.mpr hn
    have h' : √X < (n:ℝ)+1 := Nat.lt_floor_add_one _
    linarith only [h,h']
  obtain ⟨k,hk,hkn,a,ha,he⟩ := moment_rational ht hn
  obtain ⟨x,hq,hb,hlt,hcop,j,hj,heq⟩ := moment_reduce hk ha
  let ξ := t-(a:ℝ)/k
  refine ⟨x,hq,hlt,hcop,j,hj,ξ,?_,?_⟩
  · unfold ξ
    rw [heq]
    ring
  have h₀ : 0 ≤ (k:ℝ)*|ξ| := by positivity
  have h₁ : (k:ℝ)*|ξ| * √X ≤ 2 := by
    change (k:ℝ)*|ξ| * (n:ℝ) ≤ 1 at he
    linarith only [he,mul_le_mul_of_nonneg_left hn' h₀]
  have h₂ := mul_le_mul_of_nonneg_right h₁ hs₀.le
  rw [mul_assoc,← sq,Real.sq_sqrt hx₀.le] at h₂
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hb) (by positivity :
    0 ≤ 1+X*|ξ|)).trans ?_
  linarith only [h₂,(Nat.cast_le.mpr hkn).trans hnx]

end ShellAnalysis.Paper2
