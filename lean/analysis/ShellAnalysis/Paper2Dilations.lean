import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Paper 2, §3.3. Growing a family of small dilations

This finite argument propagates a small-sumset bound through arbitrary
addition and multiplication of dilations. The dilations need not be units.
The last theorem uses explicit bounds on |3E − 2E| and sum-product expansion.
-/

noncomputable section
namespace ShellAnalysis.Paper2
open Finset

variable {R : Type*} [Ring R] [DecidableEq R]
variable {E F D : Finset R} {K L b U : ℝ}

/-- Cardinality of E + d·E, in the same form as the collision count. -/
def dilationSize (E : Finset R) (d : R) : ℝ :=
  ((E ×ˢ E).image (fun p => p.1 + d*p.2)).card

/-- Every element has the form x + (u − v) + (w − z), with all five entries in E. -/
def tripleDifference (E : Finset R) : Finset R :=
  let A := image₂ (· - ·) E E
  image₂ (· + ·) (image₂ (· + ·) E A) A

/-- The overlap-to-sumset estimate in §3.2. For each sum s we fix one
representation, then inject (s,w) into (E+E) × d·(E−E). -/
theorem dilation_overlap (E : Finset R) (d : R) :
    dilationSize E d * (E ∩ E.image (d * ·)).card ≤
      ((image₂ (· + ·) E E).card:ℝ) * (image₂ (· - ·) E E).card := by
  classical
  let S := (E ×ˢ E).image (fun p => p.1 + d*p.2)
  let W := E ∩ E.image (d * ·)
  let A := image₂ (· + ·) E E
  let B := image₂ (· - ·) E E
  let g := fun p : R × R => p.1 + d*p.2
  have hrep : ∀ s : R, ∃ p : R × R, s ∈ S → p ∈ E ×ˢ E ∧ g p = s := by
    intro s
    by_cases hs : s ∈ S
    · obtain ⟨p,hp,he⟩ := mem_image.mp hs
      exact ⟨p,fun _ => ⟨hp,he⟩⟩
    · exact ⟨(0,0),fun h => (hs h).elim⟩
  choose f hf using hrep
  let h := fun p : R × R => ((f p.1).1 + p.2, d*(f p.1).2 - p.2)
  have hi : Set.InjOn h ↑(S ×ˢ W) := by
    rintro ⟨s,x⟩ hs ⟨t,y⟩ ht he
    have hl := (hf s (mem_product.mp hs).1).2
    have hr := (hf t (mem_product.mp ht).1).2
    have hst := congrArg (fun p : R × R => p.1 + p.2) he
    change (f s).1 + x + (d*(f s).2 - x) = (f t).1 + y + (d*(f t).2 - y) at hst
    have hst' : s = t := by
      calc
        s = (f s).1 + d*(f s).2 := hl.symm
        _ = (f s).1 + x + (d*(f s).2 - x) := by abel
        _ = (f t).1 + y + (d*(f t).2 - y) := hst
        _ = (f t).1 + d*(f t).2 := by abel
        _ = t := hr
    subst t
    have hx : (f s).1 + x = (f s).1 + y := congrArg Prod.fst he
    rw [add_left_cancel hx]
  have hm : (S ×ˢ W).image h ⊆ A ×ˢ B.image (d * ·) := by
    intro x hx
    obtain ⟨⟨s,w⟩,hsw,rfl⟩ := mem_image.mp hx
    obtain ⟨hs,hw⟩ := mem_product.mp hsw
    obtain ⟨hw₁,hw₂⟩ := mem_inter.mp hw
    obtain ⟨a,ha,hea⟩ := mem_image.mp hw₂
    obtain ⟨hl,hr⟩ := mem_product.mp (hf s hs).1
    refine mem_product.mpr ⟨mem_image₂.mpr ⟨_,hl,_,hw₁,rfl⟩, ?_⟩
    refine mem_image.mpr ⟨_, mem_image₂.mpr ⟨_,hr,_,ha,rfl⟩,?_⟩
    change d*a = w at hea
    change d*((f s).2 - a) = d*(f s).2 - w
    rw [mul_sub,hea]
  have hc := card_le_card hm
  rw [card_image_of_injOn hi, card_product, card_product] at hc
  have hb : S.card * W.card ≤ A.card * B.card :=
    hc.trans (Nat.mul_le_mul_left _ card_image_le)
  change (S.card:ℝ) * W.card ≤ A.card * B.card
  exact_mod_cast hb

/-- Sufficient initial hypotheses for the dilation iteration. -/
theorem initial_dilation {d : R}
    (hpos : (E ∩ E.image (d * ·)).Nonempty)
    (hbound : ((image₂ (· + ·) E E).card:ℝ) * (image₂ (· - ·) E E).card ≤
      K * E.card * (E ∩ E.image (d * ·)).card) :
    dilationSize E d ≤ K * E.card := by
  have hw : 0 < ((E ∩ E.image (d * ·)).card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hpos)
  exact (mul_le_mul_iff_left₀ hw).mp ((dilation_overlap E d).trans hbound)

private def Separate (E V : Finset R) : Prop :=
  ∀ u ∈ V, ∀ v ∈ V, ∀ x ∈ E, ∀ y ∈ E, u+x = v+y → u = v

/-- The disjoint-translate proof of the covering lemma. -/
theorem dilation_cover (hE : E.Nonempty) (d : R) :
    ∃ V : Finset R, (V.card : ℝ) * E.card ≤ dilationSize E d ∧
      ∀ x ∈ E, ∃ u ∈ V, ∃ y ∈ E, ∃ z ∈ E, d*x = u + (y-z) := by
  classical
  let C := (E.image (d * ·)).powerset.filter (Separate E)
  have hC : C.Nonempty := ⟨∅, by simp [C, Separate]⟩
  obtain ⟨V,hV,hmax⟩ := C.exists_max_image card hC
  obtain ⟨hs,hsep⟩ := mem_filter.mp hV
  have hsub := mem_powerset.mp hs
  refine ⟨V, ?_, ?_⟩
  · let f (p : R × R) := p.1 + p.2
    have hi : Set.InjOn f ↑(V ×ˢ E) := by
      rintro ⟨u,x⟩ hux ⟨v,y⟩ hvy he
      obtain ⟨hu,hx⟩ := mem_product.mp hux
      obtain ⟨hv,hy⟩ := mem_product.mp hvy
      change u+x = v+y at he
      have he' : u = v := hsep u hu v hv x hx y hy he
      subst v
      rw [add_left_cancel he]
    have hsz : V.card * E.card ≤ ((E ×ˢ E).image (fun p => p.1 + d*p.2)).card := by
      rw [← card_product, ← card_image_of_injOn hi]
      apply card_le_card
      rintro t ht
      obtain ⟨⟨u,x⟩,hux,rfl⟩ := mem_image.mp ht
      obtain ⟨hu,hx⟩ := mem_product.mp hux
      obtain ⟨y,hy,he⟩ := mem_image.mp (hsub hu)
      change d*y = u at he
      subst u
      exact mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,add_comm _ _⟩
    unfold dilationSize
    exact_mod_cast hsz
  · intro x hx
    by_contra! h
    have hne : d*x ∉ V := by
      obtain ⟨a,ha⟩ := hE
      exact fun hd => h (d*x) hd a ha a ha (by simp)
    have hdis : Separate E (insert (d*x) V) := by
      intro u hu v hv y hy z hz he
      rcases mem_insert.mp hu with rfl|hu <;> rcases mem_insert.mp hv with rfl|hv
      · rfl
      · exact (h v hv z hz y hy (by rw [← add_sub_assoc, ← he, add_sub_cancel_right])).elim
      · exact (h u hu y hy z hz (by rw [← add_sub_assoc, he, add_sub_cancel_right])).elim
      · exact hsep _ hu _ hv _ hy _ hz he
    have hi : insert (d*x) V ∈ C := mem_filter.mpr
      ⟨mem_powerset.mpr (insert_subset (mem_image_of_mem _ hx) hsub),hdis⟩
    have hle := hmax _ hi
    rw [card_insert_of_notMem hne] at hle
    exact (Nat.not_succ_le_self _ hle).elim

private theorem small_centres (hE : E.Nonempty) {d : R}
    (hd : dilationSize E d ≤ K * E.card) :
    ∃ V : Finset R, (V.card : ℝ) ≤ K ∧
      ∀ x ∈ E, ∃ u ∈ V, ∃ y ∈ E, ∃ z ∈ E, d*x = u + (y-z) := by
  obtain ⟨V,hV,hcov⟩ := dilation_cover hE d
  have hp : 0 < (E.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hE)
  exact ⟨V, (mul_le_mul_iff_left₀ hp).mp (hV.trans hd), hcov⟩

private theorem triple_mem {x a b c d : R}
    (hx : x ∈ E) (ha : a ∈ E) (hb : b ∈ E) (hc : c ∈ E) (hd : d ∈ E) :
    x + (a-b) + (c-d) ∈ tripleDifference E :=
  mem_image₂.mpr ⟨_,mem_image₂.mpr ⟨_,hx,_,mem_image₂.mpr ⟨_,ha,_,hb,rfl⟩,rfl⟩,
    _,mem_image₂.mpr ⟨_,hc,_,hd,rfl⟩,rfl⟩

private theorem covered_size {d : R} {W : Finset R}
    (hw : (W.card : ℝ) ≤ K^3)
    (htr : ((tripleDifference E).card:ℝ) ≤ L * E.card)
    (hc : ∀ x ∈ E, ∀ y ∈ E, x + d*y ∈ image₂ (· + ·) W (tripleDifference E)) :
    dilationSize E d ≤ K^3 * L * E.card := by
  have hsub : ((E ×ˢ E).image (fun p => p.1 + d*p.2)) ⊆ image₂ (· + ·) W (tripleDifference E) := by
    intro t ht
    obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp ht
    exact hc _ (mem_product.mp hxy).1 _ (mem_product.mp hxy).2
  unfold dilationSize
  rw [mul_assoc]
  refine (Nat.cast_le.mpr ((card_le_card hsub).trans (card_image₂_le _ _ _))).trans ?_
  rw [Nat.cast_mul]
  exact mul_le_mul hw htr (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hw)


/-- The two dilation operations. No unit or invertibility premise is used. -/
theorem dilation_step (hE : E.Nonempty) (hK : 1 ≤ K)
    (htr : ((tripleDifference E).card:ℝ) ≤ L * E.card) {d e : R}
    (hd : dilationSize E d ≤ K * E.card) (he : dilationSize E e ≤ K * E.card) :
    dilationSize E (d+e) ≤ K^3 * L * E.card ∧
      dilationSize E (d*e) ≤ K^3 * L * E.card := by
  obtain ⟨V,hV,hv⟩ := small_centres hE hd
  obtain ⟨W,hW,hw⟩ := small_centres hE he
  have hk : 0 ≤ K := zero_le_one.trans hK
  constructor
  · apply covered_size (W := image₂ (· + ·) V W) _ htr
    · intro x hx y hy
      obtain ⟨u,hu,a,ha,b,hb,h₁⟩ := hv y hy
      obtain ⟨v,hv',c,hc,f,hf,h₂⟩ := hw y hy
      refine mem_image₂.mpr ⟨_,mem_image₂.mpr ⟨_,hu,_,hv',rfl⟩,
        _,triple_mem hx ha hb hc hf,?_⟩
      rw [add_mul,h₁,h₂]
      abel
    · refine (Nat.cast_le.mpr (card_image₂_le _ _ _)).trans ?_
      rw [Nat.cast_mul]
      exact (mul_le_mul hV hW (Nat.cast_nonneg _) hk).trans
        (by nlinarith [mul_le_mul_of_nonneg_left hK (sq_nonneg K)])
  · apply covered_size (W := image₂ (· + ·) (W.image (d * ·)) (image₂ (· - ·) V V)) _ htr
    · intro x hx y hy
      obtain ⟨v,hv',a,ha,b,hb,h₁⟩ := hw y hy
      obtain ⟨u,hu,c,hc,f,hf,h₂⟩ := hv a ha
      obtain ⟨w,hw',g,hg,i,hi,h₃⟩ := hv b hb
      refine mem_image₂.mpr ⟨_,mem_image₂.mpr ⟨_,mem_image_of_mem _ hv',
        _,mem_image₂.mpr ⟨_,hu,_,hw',rfl⟩,rfl⟩,_,triple_mem hx hc hf hi hg,?_⟩
      rw [mul_assoc,h₁,mul_add,mul_sub,h₂,h₃]
      abel
    · refine (Nat.cast_le.mpr (card_image₂_le _ _ _)).trans ?_
      rw [Nat.cast_mul, show K^3 = K * (K*K) by ring]
      refine mul_le_mul ((Nat.cast_le.mpr card_image_le).trans hW) ?_ (Nat.cast_nonneg _) hk
      refine (Nat.cast_le.mpr (card_image₂_le _ _ _)).trans ?_
      rw [Nat.cast_mul]
      exact mul_le_mul hV hV (Nat.cast_nonneg _) hk

/-- The generated families D_i of §3.3. -/
def grow (D : Finset R) : ℕ → Finset R
  | 0 => D
  | n+1 =>
    let T := grow D n
    T ∪ (image₂ (· + ·) T T ∪ image₂ (· * ·) T T)

def dilationCost (K L : ℝ) : ℕ → ℝ
  | 0 => K
  | n+1 => dilationCost K L n ^ 3 * L

private theorem cost_step (hK : 1 ≤ K) (hL : 1 ≤ L) : K ≤ K^3 * L := by
  have hk := zero_le_one.trans hK
  have h : K ≤ K^3 := by
    calc
      _ = K^1 := by ring
      _ ≤ _ := pow_le_pow_right₀ hK (by norm_num : 1 ≤ 3)
  exact h.trans (le_mul_of_one_le_right (pow_nonneg hk _) hL)

theorem cost_ge_one (hK : 1 ≤ K) (hL : 1 ≤ L) (n : ℕ) :
    1 ≤ dilationCost K L n := by
  induction n with
  | zero => exact hK
  | succ n ih => exact ih.trans (cost_step ih hL)

theorem grow_contains (D : Finset R) (n : ℕ) : D ⊆ grow D n := by
  induction n with
  | zero => exact Subset.rfl
  | succ n ih => exact fun _ h => mem_union.mpr (.inl (ih h))

/-- Fixed-depth iteration of the bound, including every nonunit produced. -/
theorem dilation_iteration (hE : E.Nonempty) (hK : 1 ≤ K) (hL : 1 ≤ L)
    (htr : ((tripleDifference E).card:ℝ) ≤ L * E.card)
    (hinit : ∀ d ∈ D, dilationSize E d ≤ K * E.card) (n : ℕ) :
    ∀ d ∈ grow D n, dilationSize E d ≤ dilationCost K L n * E.card := by
  induction n with
  | zero => exact hinit
  | succ n ih =>
    intro d hd
    rw [dilationCost]
    have ht := cost_ge_one hK hL n
    rcases mem_union.mp hd with hi|hi
    · exact (ih _ hi).trans (mul_le_mul_of_nonneg_right (cost_step ht hL) (Nat.cast_nonneg _))
    rcases mem_union.mp hi with ha|hm
    · obtain ⟨x,hx,y,hy,rfl⟩ := mem_image₂.mp ha
      exact (dilation_step hE ht htr (ih _ hx) (ih _ hy)).1
    · obtain ⟨x,hx,y,hy,rfl⟩ := mem_image₂.mp hm
      exact (dilation_step hE ht htr (ih _ hx) (ih _ hy)).2


/-- The sum-product input required here. A projection lower bound on D
passes to all T containing D. In the paper 2b is q^γ and U is q^(1−δ₁). -/
def Expansion (D : Finset R) (b U : ℝ) : Prop :=
  ∀ T : Finset R, D ⊆ T → (T.card:ℝ) < U →
    2*b*T.card ≤ ((image₂ (· + ·) T T).card:ℝ) + (image₂ (· * ·) T T).card

theorem grow_lower (hD : D.Nonempty) (hb : 0 ≤ b) (hexp : Expansion D b U) (n : ℕ) :
    U ≤ ((grow D n).card:ℝ) ∨ b^n ≤ ((grow D n).card:ℝ) := by
  induction n with
  | zero =>
    right
    rw [pow_zero]
    exact Nat.one_le_cast.mpr (card_pos.mpr hD)
  | succ n ih =>
    let T := grow D n
    let W := grow D (n+1)
    have hTW : T ⊆ W := fun _ h => mem_union.mpr (.inl h)
    rcases le_or_gt U (T.card:ℝ) with hu|hu
    · exact Or.inl (hu.trans (Nat.cast_le.mpr (card_le_card hTW)))
    right
    have ht := ih.resolve_left (not_le.mpr hu)
    have ha : image₂ (· + ·) T T ⊆ W := fun _ h => mem_union.mpr (.inr (mem_union.mpr (.inl h)))
    have hm : image₂ (· * ·) T T ⊆ W := fun _ h => mem_union.mpr (.inr (mem_union.mpr (.inr h)))
    have ha' := Nat.cast_le (α := ℝ) |>.mpr (card_le_card ha)
    have hm' := Nat.cast_le (α := ℝ) |>.mpr (card_le_card hm)
    have hbound := hexp T (grow_contains D n) hu
    have hstep : b * T.card ≤ (W.card:ℝ) := by linarith only [hbound,ha',hm']
    rw [pow_succ']
    exact (mul_le_mul_of_nonneg_left ht hb).trans hstep

theorem dilationSize_mono (hF : F ⊆ E) (d : R) : dilationSize F d ≤ dilationSize E d := by
  apply Nat.cast_le.mpr
  apply card_le_card
  intro t ht
  obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp ht
  exact mem_image.mpr ⟨(x,y),mem_product.mpr
    ⟨hF (mem_product.mp hxy).1,hF (mem_product.mp hxy).2⟩,rfl⟩

/-- Finite D* conclusion of §3.3. The number of steps n and the
constants K,L need not be uniform here. They are explicit parameters. -/
theorem grown_dilations (n : ℕ) (hE : E.Nonempty) (hF : F ⊆ E) (hD : D.Nonempty)
    (hK : 1 ≤ K) (hL : 1 ≤ L) (hb : 0 ≤ b) (hU : U ≤ b^n)
    (htr : ((tripleDifference E).card:ℝ) ≤ L * E.card)
    (hinit : ∀ d ∈ D, dilationSize E d ≤ K * E.card) (hexp : Expansion D b U) :
    ∃ T : Finset R, D ⊆ T ∧ U ≤ (T.card:ℝ) ∧
      ∀ d ∈ T, dilationSize F d ≤ dilationCost K L n * E.card := by
  refine ⟨grow D n, grow_contains D n, ?_, ?_⟩
  · exact (grow_lower hD hb hexp n).elim id (hU.trans ·)
  · intro d hd
    exact (dilationSize_mono hF d).trans (dilation_iteration hE hK hL htr hinit n d hd)

end ShellAnalysis.Paper2
