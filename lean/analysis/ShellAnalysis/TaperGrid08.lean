import ShellAnalysis.EdgeBands08

/-! # Paper 1, §6.2. A fixed grid for the tapered edge

Use equal widths K/n. The half-open convention makes the floor
of z divided by the width the unique index for each 0 ≤ z < K. -/
noncomputable section
namespace ShellAnalysis.V08
open Set

theorem taper_grid {K ρ : ℝ} (hk : 0 < K) (hr : 0 < ρ) :
    ∃ (n : ℕ) (G : EdgeGrid n), G.K = K ∧ ∀ i, G.right i - G.left i ≤ ρ := by
  obtain ⟨n,hn⟩ := exists_nat_gt (K/ρ)
  have hn₀ : 0 < (n:ℝ) := (div_pos hk hr).trans hn
  let d := K/(n:ℝ)
  have hd : 0 < d := div_pos hk hn₀
  have ht : (n:ℝ)*d = K := mul_div_cancel₀ _ hn₀.ne'
  have hρ : d ≤ ρ := (div_le_iff₀ hn₀).mpr
    (by rw [mul_comm]; exact ((div_lt_iff₀ hr).mp hn).le)
  let a (i : Fin n) := (i.val:ℝ)*d
  let b (i : Fin n) := ((i.val:ℝ)+1)*d
  have hstart (i : Fin n) : 0 ≤ a i := mul_nonneg (Nat.cast_nonneg _) hd.le
  have hwidth (i : Fin n) : a i < b i :=
    mul_lt_mul_of_pos_right (lt_add_one _) hd
  have hstop (i : Fin n) : b i ≤ K := by
    have h : (i.val:ℝ)+1 ≤ (n:ℝ) := by exact_mod_cast (show i.val + 1 ≤ n from i.isLt)
    exact (mul_le_mul_of_nonneg_right h hd.le).trans_eq ht
  have hsep {i j : Fin n} (hij : i < j) : Disjoint (Ico (a i) (b i)) (Ico (a j) (b j)) := by
    have h : (i.val:ℝ)+1 ≤ j.val := by
      exact_mod_cast (show i.val+1 ≤ j.val from hij)
    have hle : b i ≤ a j := mul_le_mul_of_nonneg_right h hd.le
    exact Set.disjoint_left.mpr fun _ hi hj => hi.2.not_ge (hle.trans hj.1)
  have hp : Pairwise (fun i j => Disjoint (Ico (a i) (b i)) (Ico (a j) (b j))) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h|h
    · exact hsep h
    · exact (hsep h).symm
  have hc : ∀ z ∈ Ico 0 K, ∃ i, z ∈ Ico (a i) (b i) := by
    intro z hz
    have hl := Nat.floor_le (div_nonneg hz.1 hd.le)
    have hlt : z/d < (n:ℝ) := (div_lt_iff₀ hd).mpr (hz.2.trans_eq ht.symm)
    have hi : ⌊z/d⌋₊ < n := Nat.cast_lt.mp (hl.trans_lt hlt)
    exact ⟨⟨⌊z/d⌋₊,hi⟩,(le_div_iff₀ hd).mp hl,(div_lt_iff₀ hd).mp (Nat.lt_floor_add_one _)⟩
  refine ⟨n,⟨K,hk,a,b,hstart,hwidth,hstop,hp,hc⟩,rfl,?_⟩
  intro i
  change b i - a i ≤ ρ
  unfold a b
  rw [add_mul,one_mul,add_sub_cancel_left]
  exact hρ

end ShellAnalysis.V08
