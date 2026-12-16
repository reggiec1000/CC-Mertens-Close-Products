import ShellAnalysis.Paper2Quotient
import ShellAnalysis.Paper2Neighbours

/-! # Paper 2 §3.2. From common neighbours to actual residue sets -/

noncomputable section
namespace ShellAnalysis.Paper2
open Finset Real

/-- Every member of E is the residue of a product divided by g.
The multiplier set consists of ratios of the units of the selected rows. -/
theorem residue_sets {B C A J : Finset ℕ} (edges : ℕ → Finset ℕ)
    {q₀ g q c₀ : ℕ} [NeZero q] (hq₀ : 0 < q₀) (hq : q₀ = g*q) (hdiv : q = q₀/g)
    {N H R X l : ℝ} (hn : 0 < N) (hh : 0 < H) (hr : 2 ≤ R) (hx : R ≤ X)
    (hl : 0 < l) (hg : (g:ℝ) ≤ X)
    (hp : ∀ b ∈ B, ∀ c ∈ edges b, b*c ∈ A)
    (hc₀ : c₀ ∈ C) (hc : Nat.gcd c₀ q₀ = g)
    (hj : J ⊆ C) (hne : J.Nonempty) (hsize : H ≤ (2*(R^2)^2)*J.card)
    (hrows : ∀ c ∈ J, Nat.gcd c q₀ = g ∧
      N ≤ (2*(R^2)^2)*(bothRows B edges c₀ c).card)
    (hC : gcdSum C l q₀ ≤ R*H^2) (hB : residueCount B q₀ ≤ R*N) :
    ∃ (u : (ZMod q)ˣ) (E F D : Finset (ZMod q)),
      (∀ e ∈ E, ∃ k : ℕ, g*k ∈ A ∧ (k:ZMod q) = e) ∧
      F ⊆ E ∧ F ⊆ B.image (fun b : ℕ => (b:ZMod q)*u) ∧ N ≤ X^12 * F.card ∧
      D.Nonempty ∧ (∀ d ∈ D, IsUnit d) ∧
      (∀ d ∈ D, N ≤ X^12 * (E ∩ E.image (d * ·)).card) ∧
      (∀ z : ℕ, z ∣ q → (z:ℝ)^l ≤ X^11 * (projection z D).card) := by
  obtain ⟨u,hu⟩ := quotient_unit hq₀ hc hdiv
  let U (c : ℕ) : ZMod q := ((c/g:ℕ):ZMod q)
  let I := (B ×ˢ C).filter fun p => p.2 ∈ edges p.1 ∧ Nat.gcd p.2 q₀ = g
  let E := I.image fun p => (p.1:ZMod q)*U p.2
  let B₀ := B.filter fun b => c₀ ∈ edges b
  let F := B₀.image fun b : ℕ => (b:ZMod q)*u
  let D := J.image fun c => U c * (↑u⁻¹:ZMod q)
  have hX : 0 < X := by linarith
  have hmem {b c : ℕ} (hb : b ∈ B) (hC' : c ∈ C) (he : c ∈ edges b)
      (hc' : Nat.gcd c q₀ = g) : (b:ZMod q)*U c ∈ E :=
    mem_image.mpr ⟨(b,c),mem_filter.mpr ⟨mem_product.mpr ⟨hb,hC'⟩,he,hc'⟩,rfl⟩
  have hbase {b : ℕ} (hb : b ∈ B) (he : c₀ ∈ edges b) : (b:ZMod q)*u ∈ E := by
    rw [hu]
    exact hmem hb hc₀ he hc
  have him (c : ℕ) (hcj : c ∈ J) (v : (ZMod q)ˣ) :
      N ≤ X^12 * ((bothRows B edges c₀ c).image (fun b : ℕ => (b:ZMod q)*v)).card := by
    have h := quotient_images hq hq₀ v
      (show bothRows B edges c₀ c ⊆ B from filter_subset _ _)
    exact image_scale hn (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      hr hx hg (hrows c hcj).2 (h.trans (mul_le_mul_of_nonneg_left hB (by positivity)))
  refine ⟨u,E,F,D,?_,?_,image_mono _ (filter_subset _ _),?_,hne.image _,?_,?_,?_⟩
  · intro e he
    obtain ⟨⟨b,c⟩,hi,rfl⟩ := mem_image.mp he
    obtain ⟨hbc,he',hgc⟩ := mem_filter.mp hi
    have hd : g ∣ c := hgc ▸ Nat.gcd_dvd_left _ _
    refine ⟨b*(c/g),?_,by simp only [Nat.cast_mul,U]⟩
    rw [mul_left_comm, Nat.mul_div_cancel' hd]
    exact hp b (mem_product.mp hbc).1 c he'
  · intro f hf
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hf
    exact hbase (mem_filter.mp hb).1 (mem_filter.mp hb).2
  · obtain ⟨c,hcj⟩ := hne
    have hs : bothRows B edges c₀ c ⊆ B₀ := fun b hb =>
      mem_filter.mpr ⟨(mem_filter.mp hb).1,(mem_filter.mp hb).2.1⟩
    exact (him c hcj u).trans (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (card_le_card (image_mono _ hs))) (by positivity))
  · intro d hd
    obtain ⟨c,hcj,rfl⟩ := mem_image.mp hd
    obtain ⟨v,hv⟩ := quotient_unit hq₀ (hrows c hcj).1 hdiv
    exact ⟨v*u⁻¹,by rw [Units.val_mul,hv]⟩
  · intro d hd
    obtain ⟨c,hcj,rfl⟩ := mem_image.mp hd
    obtain ⟨v,hv⟩ := quotient_unit hq₀ (hrows c hcj).1 hdiv
    refine (him c hcj v).trans (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (card_le_card ?_)) (by positivity))
    intro z hz
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hz
    obtain ⟨hb',he₀,he⟩ := mem_filter.mp hb
    rw [hv]
    refine mem_inter.mpr ⟨hmem hb' (hj hcj) he (hrows c hcj).1,
      mem_image.mpr ⟨_,hbase hb' he₀,?_⟩⟩
    change U c * (↑u⁻¹:ZMod q) * ((b:ZMod q)*u) = b * U c
    rw [mul_mul_mul_comm, Units.inv_mul, mul_one, mul_comm]
  · intro z hz
    have hd : ∀ c ∈ J, g ∣ c := fun c h => (hrows c h).1 ▸ Nat.gcd_dvd_left _ _
    have hq' : q ∣ q₀ := ⟨g,hq.trans (Nat.mul_comm _ _)⟩
    have h := projection_pairs hj hd hq' hq₀ hl u⁻¹ z hz
    exact projection_scale hh (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by positivity)
      hr hx hsize (h.trans (mul_le_mul_of_nonneg_left hC (Nat.cast_nonneg _)))

end ShellAnalysis.Paper2
