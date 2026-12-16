import ShellAnalysis.Paper2Six
import ShellAnalysis.Paper2Point
import ShellAnalysis.Paper2Local
import ShellAnalysis.Paper2Wide
import ShellAnalysis.Paper2
import ShellAnalysis.Paper2Selection
import ShellAnalysis.Paper2Section32
import ProjectAudit

/-! Check the actual specializations used by the companion and Paper 1. -/
#auditProject

open ShellAnalysis ShellAnalysis.Paper2 Finset

-- 1² + 2² + 3² + 2² + 1². This counts ordered quadruples, not sum values.
example : V07.energy {1, 2, 3} = 19 := by
  have h₁ : 1 ∉ ({2, 3} : Finset ℕ) := by decide
  have h₂ : 2 ∉ ({3} : Finset ℕ) := by decide
  simp only [V07.energy, sum_product, sum_insert h₁, sum_insert h₂, sum_singleton]
  norm_num

-- The same integer can have two different product representations.
example : products {2, 3} {2, 3} = {4, 6, 9} := by decide

-- A nonunit multiplier has several preimages in the collision argument.
example : ((univ : Finset (ZMod 12)).filter fun d => d * 4 = 8).card = 4 := by decide

-- Residues 1 and 2 have multiplicities 3 and 1, including the diagonal.
example : residueCount {1, 2, 5, 9} 4 = 10 := by
  unfold residueCount
  rw [show (({1,2,5,9} : Finset ℕ) ×ˢ {1,2,5,9} |>.filter
    (fun p : ℕ × ℕ => p.1 % 4 = p.2 % 4)).card = 10 by decide]
  norm_num

-- Two diagonal terms of weight 6, two off-diagonal terms of weight 2.
example : gcdSum {2, 6} 1 6 = 16 := by
  have h : 2 ∉ ({6} : Finset ℕ) := by decide
  simp only [gcdSum, sum_product, sum_insert h, sum_singleton, gapNat, Real.rpow_one]
  norm_num [Nat.gcd]

example : BSGAt 72 := bsg72

-- Regression for §3.1. Expose all three bounds at a *single* heavy
-- modulus without assuming a graph, a BSG statement or ProductEstimate.
-- The degree on actual products may exceed the chosen graph degree.
open Filter in
open scoped Pointwise in
example {σ K β ε : ℝ} (hs : 0 < σ) (hs' : σ < 1) (hk : 1+σ < K)
    (hb : 0 < β) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ N : ℝ in atTop, ∀ B C : Finset ℕ, (B.card:ℝ) = N →
      (∀ x ∈ B, N^(1+σ) ≤ (x:ℝ) ∧ (x:ℝ) ≤ N^K) →
      N^σ ≤ (C.card:ℝ) → (∀ x ∈ C, 1 ≤ x ∧ (x:ℝ) ≤ N^K) →
      (∀ d : ℕ, 1 ≤ d → (d:ℝ) ≤ N^K →
        ((B.filter fun b => d ∣ b).card:ℝ) ≤ N^(1+δ) * (d:ℝ)^(-β)) →
      (N*C.card)^3 * N^(-δ) ≤ V07.energy (products B C) →
      ∃ A ⊆ products B C, N*C.card ≤ A.card * N^(ε/4) ∧
        (((A+A)+A).card:ℝ) ≤ (N*C.card) * N^ε ∧
        ∃ q ∈ B, (A.card:ℝ) ≤ 2*N*((C.filter fun c => q*c ∈ A).card:ℝ) ∧
          gcdSum B (min β (σ/(2*K))) q ≤ N^ε*N^2 ∧
          gcdSum C (min β (σ/(2*K))) q ≤ N^ε*(C.card:ℝ)^2 ∧
          residueCount B q ≤ N^ε*N := by
  obtain ⟨δ,hd,h⟩ := high_energy_modulus hs hs' hk hb he
  refine ⟨δ,hd,?_⟩
  filter_upwards [h] with N hN
  intro B C hn hB hH hC hm hE
  obtain ⟨A,hA,_,ha,_,ht,D,hsub,hp,_,_,q,hq,hdeg,h₁,h₂,h₃⟩ :=
    hN B C hn hB hH hC hm hE
  have hh : D q ⊆ C.filter (fun c => q*c ∈ A) :=
    fun c h => mem_filter.mpr ⟨hsub q hq h,hp q hq c h⟩
  refine ⟨A,hA,ha,ht,q,hq,?_⟩
  rw [← hn] at h₁ h₂ h₃ ⊢
  exact ⟨hdeg.trans (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (card_le_card hh)) (by positivity)),h₁,h₂,h₃⟩

-- The quotient can identify previously different residue classes.
-- Here all four elements coincide modulo 3, in two equal groups modulo 6.
example : residueCount {1,4,7,10} 3 = 2 * residueCount {1,4,7,10} 6 := by
  let S : Finset ℕ := {1,4,7,10}
  have h₃ : ((S ×ˢ S).filter fun p => p.1 % 3 = p.2 % 3).card = 16 := by decide
  have h₆ : ((S ×ˢ S).filter fun p => p.1 % 6 = p.2 % 6).card = 8 := by decide
  change residueCount S 3 = 2 * residueCount S 6
  unfold residueCount
  rw [h₃,h₆]
  norm_num

-- Section 3.2 from its original high-energy premise. Require one and the
-- same quotient and sets for every divisor and every initial multiplier.
open Filter in
open scoped Pointwise in
example {σ K β ε : ℝ} (hs : 0 < σ) (hs' : σ < 1) (hk : 1+σ < K)
    (hb : 0 < β) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ N : ℝ in atTop, ∀ B C : Finset ℕ, (B.card:ℝ) = N →
      (∀ x ∈ B, N^(1+σ) ≤ (x:ℝ) ∧ (x:ℝ) ≤ N^K) →
      N^σ ≤ (C.card:ℝ) → (∀ x ∈ C, 1 ≤ x ∧ (x:ℝ) ≤ N^K) →
      (∀ d : ℕ, 1 ≤ d → (d:ℝ) ≤ N^K →
        ((B.filter fun b => d ∣ b).card:ℝ) ≤ N^(1+δ) * (d:ℝ)^(-β)) →
      (N*C.card)^3 * N^(-δ) ≤ V07.energy (products B C) →
      ∃ q₀ ∈ B, ∃ q : ℕ, 0 < q ∧ q ∣ q₀ ∧ N^(1+σ-ε/2) ≤ (q:ℝ) ∧ (q:ℝ) ≤ N^K ∧
        ∃ (u : (ZMod q)ˣ) (E F D : Finset (ZMod q)),
          F ⊆ E ∧ F ⊆ B.image (fun b : ℕ => (b:ZMod q)*u) ∧
          N^(1-ε/2) ≤ (F.card:ℝ) ∧ ((E+E).card:ℝ) ≤ N^(1+ε/2) ∧
          D.Nonempty ∧ (∀ d ∈ D, IsUnit d ∧
            N^(1-ε/2) ≤ ((E ∩ E.image (d * ·)).card:ℝ) ∧
            (((E ×ˢ E).image fun p => p.1 + d*p.2).card:ℝ) ≤ N^(1+ε)) ∧
          ∀ z : ℕ, z ∣ q →
            (z:ℝ)^(min β (σ/(2*K))) / N^(ε/2) ≤ ((D.image fun t => t.val % z).card:ℝ) := by
  obtain ⟨δ,hd,h⟩ := high_energy_sets hs hs' hk hb he
  refine ⟨δ,hd,?_⟩
  filter_upwards [h,eventually_gt_atTop (0:ℝ)] with N hN hn
  intro B C hbn hB hH hC hm hE
  obtain ⟨q₀,q,u,E,F,D,w,hq,hq',hdil⟩ := hN B C hbn hB hH hC hm hE
  have lower (x : ℝ) (hx : N ≤ N^(ε/2)*x) : N^(1-ε/2) ≤ x := by
    rw [Real.rpow_sub hn,Real.rpow_one,div_le_iff₀ (by positivity : 0 < N^(ε/2)),mul_comm]
    exact hx
  refine ⟨q₀,w.base,q,w.modulus_pos,w.divides,hq,hq',u,E,F,D,w.subset,w.lift,
    lower _ w.lower,?_,w.start,fun d hdD => ⟨w.units d hdD,lower _ (w.shared d hdD),
      hdil d hdD⟩,?_⟩
  · rw [Real.rpow_add hn,Real.rpow_one,mul_comm]
    exact w.sums
  · intro z hz
    rw [div_le_iff₀ (by positivity : 0 < N^(ε/2)),mul_comm _ (N^(ε/2))]
    exact w.projections z hz

-- The quotient map of a composite modulus identifies 0 with 3 and 5 with 8.
example : (projection 3 ({0,3,5,8} : Finset (ZMod 12))).card = 2 := by decide
example : (({0,3,5,8} : Finset (ZMod 12)).image
    (ZMod.castHom (by decide : 3 ∣ 12) (ZMod 3))).card = 2 := by
  rw [← projection_card]
  decide

-- Paper 2, Theorem 1. Fix both losses and a natural threshold before
-- either factor set is chosen. The only external input is Lemma 2.3.
open Filter in
example (h : Bourgain) {σ K β : ℝ} (hs : 0 < σ) (hs' : σ < 1)
    (hk : 1+σ < K) (hb : 0 < β) :
    ∃ η ρ : ℝ, 0 < η ∧ 0 < ρ ∧ ∃ N₀ : ℕ, ∀ B C : Finset ℕ, N₀ ≤ B.card →
      let N : ℝ := B.card
      let H : ℝ := C.card
      (∀ b ∈ B, N^(1+σ) ≤ (b:ℝ) ∧ (b:ℝ) ≤ N^K) →
      N^σ ≤ H → (∀ c ∈ C, 1 ≤ c ∧ (c:ℝ) ≤ N^K) →
      (∀ d : ℕ, 1 ≤ d → (d:ℝ) ≤ N^K →
        ((B.filter fun b => d ∣ b).card:ℝ) ≤ N^(1+η) * (d:ℝ)^(-β)) →
      V07.energy ((B ×ˢ C).image fun p => p.1 * p.2) ≤ (N*H)^3 * N^(-ρ) := by
  obtain ⟨η,ρ,he,hr,hN⟩ := product_sets h hs hs' hk hb
  obtain ⟨X,hX⟩ := eventually_atTop.mp hN
  obtain ⟨N₀,h₀⟩ := exists_nat_ge X
  refine ⟨η,ρ,he,hr,N₀,?_⟩
  intro B C hB
  exact hX B.card (h₀.trans (Nat.cast_le.mpr hB)) B C rfl

example (h : Bourgain) : ProductEstimate := product_estimate h
example (h : Bourgain) : DivisorClosed := divisor_of_bourgain h
example (h : Bourgain) : V08.SmoothInput := smooth_of_bourgain h
example : SmoothCount := smooth_count
example (h : ProductEstimate) : DivisorClosed := divisor_closed h
example (h : ProductEstimate) : V08.SmoothInput := smooth_of_products h

section FullRanges
open Filter Real Topology ShellAnalysis.V08

-- Theorem 2 in manuscript notation. No assumption from Paper 1.
example (h : Bourgain) {α : ℝ} (ha : 0 < α) (ha' : α < 1) :
    ∃ η ρ : ℝ, 0 < η ∧ 0 < ρ ∧ ∀ᶠ X : ℝ in atTop,
      ∀ S A : Finset ℕ,
      (∀ n ∈ S, 1 ≤ n ∧ (n:ℝ) ≤ X) →
      (∀ n ∈ S, ∀ d : ℕ, d ∣ n → d ∈ S) →
      (∀ U : ℝ, 1 ≤ U → U ≤ X →
        ((S.filter fun n : ℕ => (n:ℝ) ≤ U).card : ℝ) ≤ U^α * X^η) →
      A ⊆ S →
      (∀ n ∈ A, √X < (n:ℝ) → ∃ d : ℕ, d ∣ n ∧
        √X*X^(-η) < (d:ℝ) ∧ (d:ℝ) ≤ √X) →
      V07.energy A ≤ X^(3*α-ρ) :=
  divisor_closed_full h ha ha'

-- Cross both ends of the previous [3/2,3] interval with a single saving.
example (h : Bourgain) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ X : ℝ in atTop, ∀ P : ℝ, 0 < P →
      11/10 ≤ log P / log (log X) → log P / log (log X) ≤ 12 →
      ∀ A : Finset ℕ, (∀ n ∈ A, SmoothTo X P n) →
        V07.energy A ≤ (psi X P:ℝ)^3 * X^(-ρ) :=
  corollary3_full h (by norm_num) (by norm_num)

-- Test the full compact-set quantifiers and the separate exponent limit.
example (h : Bourgain) {I : Set ℝ} (hc : IsCompact I) (hi : I ⊆ Set.Ioi (1:ℝ)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ X : ℝ in atTop, ∀ P : ℝ, 0 < P →
      log P / log (log X) ∈ I → ∀ A : Finset ℕ, (∀ n ∈ A, SmoothTo X P n) →
        V07.energy A ≤ (psi X P:ℝ)^3 * X^(-ρ) :=
  corollary3_compact h hc hi

-- Lemma 2.4 at k=5/4, α=1/5, up to X^4, without Bourgain.
example {P : ℝ → ℝ} (hp : ∀ᶠ X in atTop, 0 < P X)
    (h : Tendsto (fun X => log (P X)/log (log X)) atTop (𝓝 (5/4:ℝ))) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop,
      X^(1/5-ε) ≤ (psi X (P X):ℝ) ∧ (psi X (P X):ℝ) ≤ X^(1/5+ε) ∧
      (∀ U : ℝ, 1 ≤ U → U ≤ X^(4:ℝ) → (psi U (P X):ℝ) ≤ U^(1/5:ℝ)*X^ε) ∧
      (∑ n ∈ smoothNumbers (X^(4:ℝ)) (P X), (n:ℝ)^(-(1/5:ℝ))) ≤ X^ε := by
  have h' := smooth_count_full (X := fun X : ℝ => X) (C := 4) (k := 5/4)
    (by norm_num) (by norm_num) tendsto_id hp h
  simpa only [show (1:ℝ)-1/(5/4) = 1/5 by norm_num] using h'

end FullRanges

section LocalMeanSquare
open Filter Real Topology MeasureTheory ShellAnalysis.V08

-- At A = 1 the sole pair is (q,a) = (1,0).
example : arcSet 1 = {(1,0)} := by
  ext ⟨q,a⟩
  rw [mem_arcSet,mem_singleton]
  constructor
  · rintro ⟨_,hq,ha,_⟩
    have hq' : q ≤ 1 := by exact_mod_cast hq
    have he : q = 1 := by omega
    have ha' : a = 0 := by omega
    exact Prod.ext he ha'
  · rintro h
    have hq : q = 1 := congrArg Prod.fst h
    have ha : a = 0 := congrArg Prod.snd h
    subst q a
    norm_num

-- The cofactor 3 may share a prime with q = 6. Crossing occurs at
-- the second copy of 2, and the prefix gcd is 2 even though gcd(12,6) = 6.
example : localPrefix 12 4 ∧ stopped 2 6 4 ∧
    Nat.gcd (12/4) 6 = 3 ∧ Nat.gcd 4 6 ≠ Nat.gcd 12 6 := by
  have hn : (12:ℕ).primeFactorsList = [2,2,3] := by
    have hperm := Nat.primeFactorsList_unique (n := 12) (l := [2,2,3]) (by decide)
      (by
        intro p hp
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
        rcases hp with rfl|rfl|rfl <;> decide)
    exact (hperm.eq_of_pairwise' (by norm_num) (Nat.primeFactorsList_sorted _).pairwise).symm
  have hm : (4:ℕ).primeFactorsList = [2,2] := Nat.prime_two.primeFactorsList_pow 2
  refine ⟨⟨⟨[3],by simp [hn,hm]⟩,by decide⟩,⟨?_,?_⟩,by decide,by decide⟩
  · rw [show 4 / Nat.gcd 4 6 = 2 by decide]
    norm_num
  · intro l hl hne
    have hpos := hl.2
    have hdiv := localPrefix_dvd (by decide) hl
    have hle := Nat.le_of_dvd (by decide : 0 < 4) hdiv
    have hn₃ : l ≠ 3 := by rintro rfl; exact (by decide : ¬ (3:ℕ) ∣ 4) hdiv
    have hl' : l = 1 ∨ l = 2 := by omega
    have heq : l / l.gcd 6 = 1 := by rcases hl' with rfl|rfl <;> decide
    rw [heq]
    norm_num

-- Theorem 4 expanded through the integral, phase and smooth support.
-- The threshold precedes the choice of arcs and complex coefficients.
example {P : ℝ → ℝ} {k : ℝ} (hk : 1 < k) (hp : ∀ᶠ X in atTop, 0 < P X)
    (h : Tendsto (fun X => log (P X)/log (log X)) atTop (𝓝 k)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop,
      ∀ A R : ℝ, 1 ≤ A → A ≤ R → R ≤ 8*√X →
      ∀ c : ℕ → ℂ, (∀ n, ‖c n‖ ≤ 1) →
        (∑ x ∈ arcSet A, ∫ t in Set.Icc (-(2*R/(A*X))) (2*R/(A*X)),
          ‖∑ n ∈ smoothNumbers X (P X), c n *
            Complex.exp ((2 * π * (n:ℝ) * ((x.2:ℝ)/x.1+t) : ℝ) * Complex.I)‖^2) ≤
          X^(2*(1-1/k)-1+ε)*(A*R)^(1/k) := by
  simpa only [show (1:ℝ)-(1-1/k) = 1/k by ring, localMeanSquare, localMass, trigPoly, center] using
    local_mean_square (X := fun X : ℝ => X) hk tendsto_id hp h

end LocalMeanSquare

section Pointwise
open Filter Real Topology ShellAnalysis.V08

-- Theorem 5 with the exponential, scale, and coprimality condition
-- written out. No multiplicativity at noncoprime arguments is assumed.
example {P : ℝ → ℝ} {k : ℝ} (hk : 2 < k) (hp : ∀ᶠ X in atTop, 0 < P X)
    (h : Tendsto (fun X => log (P X)/log (log X)) atTop (𝓝 k)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop, ∀ (a : ℤ) (q : ℕ) (ξ : ℝ),
      0 < q → Nat.Coprime a.natAbs q →
      let Q := (q:ℝ)*(1+X*|ξ|)
      let α := 1-1/k
      Q ≤ 3*√X → ∀ c : ℕ → ℂ, (∀ n, ‖c n‖ ≤ 1) →
      (∀ d m : ℕ, 0 < d → 0 < m → Nat.Coprime d m → c (d*m) = c d*c m) →
      let F := ∑ n ∈ smoothNumbers X (P X), c n *
        Complex.exp ((2*π*(n:ℝ)*((a:ℝ)/q+ξ) : ℝ)*Complex.I)
      ‖F‖ ≤ X^(α+ε)*Q^(1/2-α) ∧ ‖F‖ ≤ (psi X (P X):ℝ)*Q^(-(k-2)/(2*k))*X^ε :=
  pointwise_bound (X := fun X : ℝ => X) hk tendsto_id hp h

-- At k = 3 the saving is Q^(-1/6), including for the Möbius sum.
example {P : ℝ → ℝ} (hp : ∀ᶠ X in atTop, 0 < P X)
    (h : Tendsto (fun X => log (P X)/log (log X)) atTop (𝓝 (3:ℝ))) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ (a : ℤ) (q : ℕ) (ξ : ℝ),
      0 < q → Nat.Coprime a.natAbs q →
      let Q := (q:ℝ)*(1+X*|ξ|)
      let B := (psi X (P X):ℝ)*Q^(-(1/6:ℝ))*X^ε
      Q ≤ 3*√X →
      ‖trigPoly (smoothNumbers X (P X)) (fun _ => 1) ((a:ℝ)/q+ξ)‖ ≤ B ∧
      ‖trigPoly (smoothNumbers X (P X))
        (fun n => (ArithmeticFunction.moebius n : ℤ)) ((a:ℝ)/q+ξ)‖ ≤ B := by
  filter_upwards [pointwise_bound (X := fun X : ℝ => X) (by norm_num : (2:ℝ) < 3)
    tendsto_id hp h ε he] with X ht
  intro a q ξ hq ha Q B hb
  have hm : PointMult (fun _ => 1) := by intro _ _ _ _ _; simp
  have h₁ := (ht a q ξ hq ha hb (fun _ => 1) (by simp) hm).2
  have h₂ := (ht a q ξ hq ha hb pointMobius pointMobius_norm pointMobius_mult).2
  rw [show -((3:ℝ)-2)/(2*3) = -(1/6:ℝ) by norm_num] at h₁ h₂
  exact ⟨h₁,h₂⟩

end Pointwise

section EnergyAndMoments
open Filter Real Topology MeasureTheory ShellAnalysis.V08

-- Theorem 6(i) compares the fourth moment even for nonmultiplicative c.
-- Check the ordering of quadruples against the concrete finite example.
example : (∫ t in Set.Icc (0:ℝ) 1, ‖trigPoly {1,2,3} (fun _ => 1) t‖^4) = 19 := by
  rw [fourth_eq_energy]
  have h₁ : 1 ∉ ({2,3} : Finset ℕ) := by decide
  have h₂ : 2 ∉ ({3} : Finset ℕ) := by decide
  simp only [V07.energy,sum_product,sum_insert h₁,sum_insert h₂,sum_singleton]
  norm_num

-- At k = 3 the saving relative to Ψ³ is X^(-1/6+ε).
example {P : ℝ → ℝ} (hp : ∀ᶠ X in atTop, 0 < P X)
    (h : Tendsto (fun X => log (P X)/log (log X)) atTop (𝓝 (3:ℝ))) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop,
      (∀ c : ℕ → ℂ, (∀ n, ‖c n‖ ≤ 1) →
        (∫ t in Set.Icc (0:ℝ) 1, ‖trigPoly (smoothNumbers X (P X)) c t‖^4) ≤
          V07.energy (smoothNumbers X (P X))) ∧
      V07.energy (smoothNumbers X (P X)) ≤ (psi X (P X):ℝ)^3 * X^(-(1/6:ℝ)+ε) := by
  filter_upwards [energy_bound (X := fun X : ℝ => X) (by norm_num : (2:ℝ) < 3)
    tendsto_id hp h ε he] with X ht
  refine ⟨ht.1,?_⟩
  simpa only [show min ((1:ℝ)/3) ((3-2)/(2*3)) = 1/6 by norm_num] using ht.2.1

-- The equality in the exponent includes the endpoint k = 4.
example {P : ℝ → ℝ} (hp : ∀ᶠ X in atTop, 0 < P X)
    (h : Tendsto (fun X => log (P X)/log (log X)) atTop (𝓝 (4:ℝ))) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop,
      (psi X (P X):ℝ)^4 * X^(-1-ε) ≤ V07.energy (smoothNumbers X (P X)) ∧
      V07.energy (smoothNumbers X (P X)) ≤ (psi X (P X):ℝ)^4 * X^(-1+ε) := by
  filter_upwards [energy_bound (X := fun X : ℝ => X) (by norm_num : (2:ℝ) < 4)
    tendsto_id hp h ε he] with X ht
  exact ht.2.2 le_rfl

-- Theorem 6(ii) for real p. Expand the Fourier polynomial and the
-- hypothesis on c. The size threshold is independent of c.
example {P : ℝ → ℝ} {k p : ℝ} (hk : 2 < k) (hp : 2 ≤ p)
    (hy : ∀ᶠ X in atTop, 0 < P X)
    (h : Tendsto (fun X => log (P X)/log (log X)) atTop (𝓝 k)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop, ∀ c : ℕ → ℂ, (∀ n, ‖c n‖ ≤ 1) →
      (∀ d m : ℕ, 0 < d → 0 < m → Nat.Coprime d m → c (d*m) = c d*c m) →
        (∫ t in Set.Icc (0:ℝ) 1, ‖∑ n ∈ smoothNumbers X (P X), c n *
          Complex.exp ((2*π*(n:ℝ)*t : ℝ)*Complex.I)‖^p) ≤
          (psi X (P X):ℝ)^p / X * X^(max 0 (1/k-(p-2)*(k-2)/(4*k))+ε) :=
  moment_bound (X := fun X : ℝ => X) hk hp tendsto_id hy h

-- A fractional moment of the smooth Möbius sum, k = 3 and p = 5/2.
example {P : ℝ → ℝ} (hy : ∀ᶠ X in atTop, 0 < P X)
    (h : Tendsto (fun X => log (P X)/log (log X)) atTop (𝓝 (3:ℝ))) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop,
      (∫ t in Set.Icc (0:ℝ) 1, ‖trigPoly (smoothNumbers X (P X)) pointMobius t‖^(5/2:ℝ)) ≤
        (psi X (P X):ℝ)^(5/2:ℝ) / X * X^(7/24+ε) := by
  filter_upwards [moment_bound (X := fun X : ℝ => X) (by norm_num : (2:ℝ) < 3)
    (by norm_num : (2:ℝ) ≤ 5/2) tendsto_id hy h ε he] with X ht
  simpa only [show max (0:ℝ) (1/3-(5/2-2)*(3-2)/(4*3)) = 7/24 by norm_num] using
    ht pointMobius pointMobius_norm pointMobius_mult

end EnergyAndMoments

#print axioms ShellAnalysis.Paper2.smooth_count
#print axioms ShellAnalysis.Paper2.bsg72
#print axioms ShellAnalysis.Paper2.triple_le
#print axioms ShellAnalysis.Paper2.modulus_selection
#print axioms ShellAnalysis.Paper2.high_energy_modulus
#print axioms ShellAnalysis.Paper2.residue_refinement
#print axioms ShellAnalysis.Paper2.projection_pairs
#print axioms ShellAnalysis.Paper2.finite_construction
#print axioms ShellAnalysis.Paper2.high_energy_sets
#print axioms ShellAnalysis.Paper2.modular_obstruction
#print axioms ShellAnalysis.Paper2.collision_margins
#print axioms ShellAnalysis.Paper2.divisor_closed
#print axioms ShellAnalysis.Paper2.energy_of_products
#print axioms ShellAnalysis.Paper2.paper1_character_moment
#print axioms ShellAnalysis.Paper2.paper1_critical
#print axioms ShellAnalysis.Paper2.projection_card
#print axioms ShellAnalysis.Paper2.iteration_count
#print axioms ShellAnalysis.Paper2.iteration_cost
#print axioms ShellAnalysis.Paper2.strict_projections
#print axioms ShellAnalysis.Paper2.quotient_threshold
#print axioms ShellAnalysis.Paper2.growth_plan
#print axioms ShellAnalysis.Paper2.high_energy_growth
#print axioms ShellAnalysis.Paper2.GrownSets.impossible
#print axioms ShellAnalysis.Paper2.product_sets
#print axioms ShellAnalysis.Paper2.product_estimate
#print axioms ShellAnalysis.Paper2.divisor_of_bourgain
#print axioms ShellAnalysis.Paper2.energy_of_bourgain
#print axioms ShellAnalysis.Paper2.smooth_of_bourgain
#print axioms ShellAnalysis.Paper2.paper1_character_of_bourgain
#print axioms ShellAnalysis.Paper2.paper1_critical_of_bourgain

#print axioms ShellAnalysis.Paper2.divisor_count_wide
#print axioms ShellAnalysis.Paper2.small_product_wide
#print axioms ShellAnalysis.Paper2.wide_band_energy
#print axioms ShellAnalysis.Paper2.divisor_closed_uniform
#print axioms ShellAnalysis.Paper2.divisor_closed_full
#print axioms ShellAnalysis.Paper2.smooth_range_wide
#print axioms ShellAnalysis.Paper2.smooth_limit_range
#print axioms ShellAnalysis.Paper2.smooth_lower_wide
#print axioms ShellAnalysis.Paper2.euler_bound_wide
#print axioms ShellAnalysis.Paper2.smooth_euler_wide
#print axioms ShellAnalysis.Paper2.smooth_upper_wide
#print axioms ShellAnalysis.Paper2.smooth_weight_rankin
#print axioms ShellAnalysis.Paper2.smooth_count_near
#print axioms ShellAnalysis.Paper2.corollary3_full
#print axioms ShellAnalysis.Paper2.smooth_count_full
#print axioms ShellAnalysis.Paper2.corollary3_compact

#print axioms ShellAnalysis.Paper2.mem_arcSet
#print axioms ShellAnalysis.Paper2.localPrefix_dvd
#print axioms ShellAnalysis.Paper2.local_stop_exists
#print axioms ShellAnalysis.Paper2.local_stop_unique
#print axioms ShellAnalysis.Paper2.local_stop_bounds
#print axioms ShellAnalysis.Paper2.local_unhit_card
#print axioms ShellAnalysis.Paper2.localD_subset
#print axioms ShellAnalysis.Paper2.rowPoly_eq
#print axioms ShellAnalysis.Paper2.local_split
#print axioms ShellAnalysis.Paper2.trigPoly_norm
#print axioms ShellAnalysis.Paper2.local_point
#print axioms ShellAnalysis.Paper2.trigPoly_cont
#print axioms ShellAnalysis.Paper2.trigPoly_period
#print axioms ShellAnalysis.Paper2.local_parseval
#print axioms ShellAnalysis.Paper2.local_sum_bound
#print axioms ShellAnalysis.Paper2.local_overlap
#print axioms ShellAnalysis.Paper2.local_arcs_integral
#print axioms ShellAnalysis.Paper2.local_radius
#print axioms ShellAnalysis.Paper2.local_geometry
#print axioms ShellAnalysis.Paper2.local_inputs_limit
#print axioms ShellAnalysis.Paper2.local_combine
#print axioms ShellAnalysis.Paper2.local_row_bound
#print axioms ShellAnalysis.Paper2.local_rows_total
#print axioms ShellAnalysis.Paper2.local_mean_square_at
#print axioms ShellAnalysis.Paper2.local_mean_square

#print axioms ShellAnalysis.Paper2.factor_prime_mem
#print axioms ShellAnalysis.Paper2.factor_prime_le
#print axioms ShellAnalysis.Paper2.factor_prefix
#print axioms ShellAnalysis.Paper2.factor_multiplicative
#print axioms ShellAnalysis.Paper2.factor_groups_card
#print axioms ShellAnalysis.Paper2.factor_group_mem
#print axioms ShellAnalysis.Paper2.factor_crossing
#print axioms ShellAnalysis.Paper2.factor_rows_iff
#print axioms ShellAnalysis.Paper2.factor_reindex
#print axioms ShellAnalysis.Paper2.factor_row_sum
#print axioms ShellAnalysis.Paper2.point_split
#print axioms ShellAnalysis.Paper2.phase_fiber_card
#print axioms ShellAnalysis.Paper2.phase_arc
#print axioms ShellAnalysis.Paper2.pointDiff_le
#print axioms ShellAnalysis.Paper2.point_kernel_term
#print axioms ShellAnalysis.Paper2.point_kernel
#print axioms ShellAnalysis.Paper2.point_bilinear_sq
#print axioms ShellAnalysis.Paper2.point_geometry
#print axioms ShellAnalysis.Paper2.point_scale_eq
#print axioms ShellAnalysis.Paper2.point_bilinear_budget
#print axioms ShellAnalysis.Paper2.point_small
#print axioms ShellAnalysis.Paper2.point_add_groups
#print axioms ShellAnalysis.Paper2.point_inputs_limit
#print axioms ShellAnalysis.Paper2.point_normalize
#print axioms ShellAnalysis.Paper2.pointMobius_mult
#print axioms ShellAnalysis.Paper2.pointMobius_norm
#print axioms ShellAnalysis.Paper2.point_group
#print axioms ShellAnalysis.Paper2.pointwise_at
#print axioms ShellAnalysis.Paper2.pointwise_bound

#print axioms ShellAnalysis.Paper2.moment_dirichlet
#print axioms ShellAnalysis.Paper2.moment_cover
#print axioms ShellAnalysis.Paper2.moment_budget
#print axioms ShellAnalysis.Paper2.moment_window_nonneg
#print axioms ShellAnalysis.Paper2.moment_window_int
#print axioms ShellAnalysis.Paper2.moment_window_ge
#print axioms ShellAnalysis.Paper2.moment_window_bound
#print axioms ShellAnalysis.Paper2.moment_at_arc
#print axioms ShellAnalysis.Paper2.moment_sum
#print axioms ShellAnalysis.Paper2.moment_bound
#print axioms ShellAnalysis.Paper2.fourth_le_energy
#print axioms ShellAnalysis.Paper2.fourth_eq_energy
#print axioms ShellAnalysis.Paper2.energy_lower
#print axioms ShellAnalysis.Paper2.energy_bound
