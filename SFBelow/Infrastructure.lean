import Mathlib

/-!
# Common infrastructure (blueprint, Chapter 2)

Dyadic intervals and cubes, dyadic Lebesgue differentiation, maximal dyadic
families, lattice sums, weights and the `A₂` transfer inequality.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

noncomputable section

namespace SFBelow

/-- The dyadic interval `[k 2^m, (k+1) 2^m)`, encoded by its scale `m` and position `k`. -/
@[ext] structure DyadicInterval where
  scale : ℤ
  pos : ℤ
  deriving DecidableEq

namespace DyadicInterval

instance : Countable DyadicInterval :=
  Function.Injective.countable (f := fun I : DyadicInterval => (I.scale, I.pos))
    (fun I J h => by cases I; cases J; simp_all)

def length (I : DyadicInterval) : ℝ := (2 : ℝ) ^ I.scale

def toSet (I : DyadicInterval) : Set ℝ := Ico ((I.pos : ℝ) * I.length) ((I.pos + 1) * I.length)

def left (I : DyadicInterval) : DyadicInterval := ⟨I.scale - 1, 2 * I.pos⟩

def right (I : DyadicInterval) : DyadicInterval := ⟨I.scale - 1, 2 * I.pos + 1⟩

def parent (I : DyadicInterval) : DyadicInterval := ⟨I.scale + 1, I.pos / 2⟩

/-- The `k`-th dyadic ancestor. -/
def ancestor (I : DyadicInterval) (k : ℕ) : DyadicInterval := ⟨I.scale + k, I.pos / 2 ^ k⟩

/-- The dyadic interval of length `2^m` containing `x`. -/
def containing (m : ℤ) (x : ℝ) : DyadicInterval := ⟨m, ⌊x / (2 : ℝ) ^ m⌋⟩

/-- The density `|V ∩ I| / |I|`. -/
def density (V : Set ℝ) (I : DyadicInterval) : ℝ := (volume (V ∩ I.toSet)).toReal / I.length

theorem length_pos (I : DyadicInterval) : 0 < I.length := zpow_pos (by norm_num) _

theorem length_left (I : DyadicInterval) : I.left.length = I.length / 2 := by
  simp only [length, left, zpow_sub_one₀ (two_ne_zero : (2 : ℝ) ≠ 0)]
  ring

theorem length_right (I : DyadicInterval) : I.right.length = I.length / 2 := by
  simp only [length, right, zpow_sub_one₀ (two_ne_zero : (2 : ℝ) ≠ 0)]
  ring

theorem measurableSet_toSet (I : DyadicInterval) : MeasurableSet I.toSet := measurableSet_Ico

theorem volume_toSet (I : DyadicInterval) : volume I.toSet = ENNReal.ofReal I.length := by
  rw [toSet, Real.volume_Ico]
  congr 1
  ring

theorem mem_toSet_iff {I : DyadicInterval} {x : ℝ} :
    x ∈ I.toSet ↔ (I.pos : ℝ) ≤ x / I.length ∧ x / I.length < I.pos + 1 := by
  have h := I.length_pos
  rw [toSet, mem_Ico, le_div_iff₀ h, div_lt_iff₀ h]

theorem mem_containing (m : ℤ) (x : ℝ) : x ∈ (containing m x).toSet :=
  mem_toSet_iff.mpr ⟨Int.floor_le _, Int.lt_floor_add_one _⟩

/-- A point of `I` determines `I` among the dyadic intervals of the same scale. -/
theorem containing_eq_of_mem {I : DyadicInterval} {x : ℝ} (hx : x ∈ I.toSet) :
    containing I.scale x = I := by
  have h : ⌊x / (2 : ℝ) ^ I.scale⌋ = I.pos := Int.floor_eq_iff.mpr (mem_toSet_iff.mp hx)
  ext
  · rfl
  · exact h

theorem disjoint_of_scale_eq {I J : DyadicInterval} (h : I.scale = J.scale) (hne : I ≠ J) :
    Disjoint I.toSet J.toSet := by
  rw [Set.disjoint_left]
  intro x hxI hxJ
  apply hne
  rw [← containing_eq_of_mem hxI, ← containing_eq_of_mem hxJ, h]

theorem toSet_eq_union (I : DyadicInterval) : I.toSet = I.left.toSet ∪ I.right.toSet := by
  have hl := length_left I
  have hr := length_right I
  have e1 : ((I.left.pos : ℤ) : ℝ) = 2 * I.pos := by simp [left]
  have e2 : ((I.right.pos : ℤ) : ℝ) = 2 * I.pos + 1 := by simp [right]
  ext x
  simp only [toSet, mem_union, mem_Ico]
  rw [hl, hr, e1, e2]
  constructor
  · rintro ⟨h1, h2⟩
    by_cases hx : x < (2 * (I.pos : ℝ) + 1) * (I.length / 2)
    · exact Or.inl ⟨by linarith, hx⟩
    · exact Or.inr ⟨not_lt.mp hx, by linarith⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨by linarith, by nlinarith [I.length_pos]⟩
    · exact ⟨by nlinarith [I.length_pos], by linarith⟩

/-- Two points of a dyadic interval are closer than its length. -/
theorem abs_sub_lt_length {I : DyadicInterval} {x y : ℝ} (hx : x ∈ I.toSet) (hy : y ∈ I.toSet) :
    |x - y| < I.length := by
  simp only [toSet, mem_Ico] at hx hy
  rw [abs_sub_lt_iff]
  constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

theorem disjoint_left_right (I : DyadicInterval) : Disjoint I.left.toSet I.right.toSet :=
  disjoint_of_scale_eq rfl fun h => by
    have := congrArg DyadicInterval.pos h
    simp only [left, right] at this
    omega

theorem left_mem_toSet (I : DyadicInterval) : (I.pos : ℝ) * I.length ∈ I.toSet := by
  have h := I.length_pos
  simp only [toSet, mem_Ico]
  exact ⟨le_rfl, by linarith⟩

theorem left_subset (I : DyadicInterval) : I.left.toSet ⊆ I.toSet := by
  rw [toSet_eq_union I]
  exact subset_union_left

theorem right_subset (I : DyadicInterval) : I.right.toSet ⊆ I.toSet := by
  rw [toSet_eq_union I]
  exact subset_union_right

/-- The ancestor of `I` of scale `scale I + k` is the dyadic interval of that scale containing
any point of `I`. -/
theorem containing_ancestor {I : DyadicInterval} {x : ℝ} (hx : x ∈ I.toSet) (k : ℕ) :
    containing (I.scale + k) x = I.ancestor k := by
  have h0 : ⌊x / (2 : ℝ) ^ I.scale⌋ = I.pos := congrArg DyadicInterval.pos (containing_eq_of_mem hx)
  have hpow : (2 : ℝ) ^ (I.scale + (k : ℤ)) = (2 : ℝ) ^ I.scale * ((2 ^ k : ℕ) : ℝ) := by
    rw [zpow_add₀ two_ne_zero, zpow_natCast]
    push_cast
    ring
  have h1 : ⌊x / (2 : ℝ) ^ (I.scale + (k : ℤ))⌋ = I.pos / 2 ^ k := by
    rw [hpow, ← div_div, Int.floor_div_natCast, h0]
    push_cast
    rfl
  ext
  · rfl
  · exact h1

theorem toSet_subset_ancestor (I : DyadicInterval) (k : ℕ) : I.toSet ⊆ (I.ancestor k).toSet := by
  intro x hx
  rw [← containing_ancestor hx k]
  exact mem_containing _ _

theorem eq_of_subset_of_scale_eq {I J : DyadicInterval} (h : I.scale = J.scale)
    (hsub : I.toSet ⊆ J.toSet) : I = J := by
  have hx := left_mem_toSet I
  rw [← containing_eq_of_mem hx, ← containing_eq_of_mem (hsub hx), h]

/-- Nestedness of dyadic intervals. -/
theorem disjoint_or_subset (I J : DyadicInterval) (h : I.scale ≤ J.scale) :
    Disjoint I.toSet J.toSet ∨ I.toSet ⊆ J.toSet := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, J.scale = I.scale + k :=
    ⟨(J.scale - I.scale).toNat, by rw [Int.toNat_of_nonneg (by omega)]; ring⟩
  by_cases hA : I.ancestor k = J
  · right
    rw [← hA]
    exact toSet_subset_ancestor I k
  · left
    exact (disjoint_of_scale_eq (show (I.ancestor k).scale = J.scale from hk.symm) hA).mono_left
      (toSet_subset_ancestor I k)

/-- A dyadic interval strictly inside `I` lies in one of its halves. -/
theorem subset_left_or_right {I J : DyadicInterval} (hJI : J.toSet ⊆ I.toSet)
    (hlt : J.scale < I.scale) : J.toSet ⊆ I.left.toSet ∨ J.toSet ⊆ I.right.toSet := by
  have hl : J.scale ≤ I.left.scale := show J.scale ≤ I.scale - 1 by omega
  have hr : J.scale ≤ I.right.scale := show J.scale ≤ I.scale - 1 by omega
  rcases disjoint_or_subset J I.left hl with h1 | h1
  · rcases disjoint_or_subset J I.right hr with h2 | h2
    · exfalso
      have hx := hJI (left_mem_toSet J)
      rw [toSet_eq_union] at hx
      rcases hx with hx | hx
      · exact Set.disjoint_left.mp h1 (left_mem_toSet J) hx
      · exact Set.disjoint_left.mp h2 (left_mem_toSet J) hx
    · exact Or.inr h2
  · exact Or.inl h1

theorem volume_inter_toSet_ne_top (V : Set ℝ) (I : DyadicInterval) : volume (V ∩ I.toSet) ≠ ∞ :=
  ne_top_of_le_ne_top (I.volume_toSet ▸ ENNReal.ofReal_ne_top) (measure_mono inter_subset_right)

theorem density_nonneg (V : Set ℝ) (I : DyadicInterval) : 0 ≤ density V I :=
  div_nonneg ENNReal.toReal_nonneg I.length_pos.le

theorem density_le_one (V : Set ℝ) (I : DyadicInterval) : density V I ≤ 1 := by
  rw [density, div_le_one I.length_pos]
  have h : volume (V ∩ I.toSet) ≤ ENNReal.ofReal I.length :=
    I.volume_toSet ▸ measure_mono inter_subset_right
  calc (volume (V ∩ I.toSet)).toReal ≤ (ENNReal.ofReal I.length).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top h
    _ = I.length := ENNReal.toReal_ofReal I.length_pos.le

theorem density_mul_length (V : Set ℝ) (I : DyadicInterval) :
    density V I * I.length = (volume (V ∩ I.toSet)).toReal :=
  div_mul_cancel₀ _ I.length_pos.ne'

theorem density_le_div {V : Set ℝ} (hfin : volume V ≠ ∞) (I : DyadicInterval) :
    density V I ≤ (volume V).toReal / I.length := by
  unfold density
  rw [div_le_div_iff_of_pos_right I.length_pos]
  exact ENNReal.toReal_mono hfin (measure_mono inter_subset_left)

/-- The density of `I` is the average of the densities of its halves. -/
theorem density_eq_avg_children {V : Set ℝ} (hV : MeasurableSet V) (I : DyadicInterval) :
    density V I = (density V I.left + density V I.right) / 2 := by
  have hvol : volume (V ∩ I.toSet) = volume (V ∩ I.left.toSet) + volume (V ∩ I.right.toSet) := by
    rw [toSet_eq_union I, Set.inter_union_distrib_left]
    exact measure_union ((disjoint_left_right I).mono inter_subset_right inter_subset_right)
      (hV.inter I.right.measurableSet_toSet)
  have h := I.length_pos
  simp only [density, hvol, ENNReal.toReal_add (volume_inter_toSet_ne_top _ _)
    (volume_inter_toSet_ne_top _ _), I.length_left, I.length_right]
  field_simp

/-- The density of an interval `[a, b)` in `I`. -/
theorem density_Ico (a b : ℝ) (I : DyadicInterval) :
    density (Ico a b) I =
      max (min b ((I.pos + 1) * I.length) - max a (I.pos * I.length)) 0 / I.length := by
  rw [density, toSet, Set.Ico_inter_Ico, Real.volume_Ico, ENNReal.toReal_ofReal']

theorem density_eq_one_of_subset {A : Set ℝ} {I : DyadicInterval} (h : I.toSet ⊆ A) :
    density A I = 1 := by
  rw [density, inter_eq_right.mpr h, I.volume_toSet, ENNReal.toReal_ofReal I.length_pos.le,
    div_self I.length_pos.ne']

theorem density_eq_zero_of_disjoint {A : Set ℝ} {I : DyadicInterval} (h : Disjoint A I.toSet) :
    density A I = 0 := by
  rw [density, h.inter_eq, measure_empty, ENNReal.toReal_zero, zero_div]

/-- An interval of length at most `1` lies inside or outside an interval with integer
endpoints. -/
theorem subset_or_disjoint_Ico_int {I : DyadicInterval} (hI : I.scale ≤ 0) (a b : ℤ) :
    I.toSet ⊆ Ico (a : ℝ) b ∨ Disjoint (Ico (a : ℝ) b) I.toSet := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, I.scale + k = 0 := ⟨(-I.scale).toNat, by omega⟩
  have hsub := toSet_subset_ancestor I k
  have hJ : (I.ancestor k).toSet = Ico ((I.ancestor k).pos : ℝ) ((I.ancestor k).pos + 1) := by
    simp only [toSet, length, ancestor, hk, zpow_zero, mul_one]
  rw [hJ] at hsub
  rcases lt_or_ge (I.ancestor k).pos a with h | h
  · have h' : ((I.ancestor k).pos : ℝ) + 1 ≤ a := by exact_mod_cast h
    exact Or.inr (Set.disjoint_left.mpr fun x hx hx' => by
      have := (hsub hx').2
      linarith [hx.1])
  · rcases lt_or_ge (I.ancestor k).pos b with h' | h'
    · have h'' : ((I.ancestor k).pos : ℝ) + 1 ≤ b := by exact_mod_cast h'
      exact Or.inl (hsub.trans (Ico_subset_Ico (by exact_mod_cast h) h''))
    · have h'' : (b : ℝ) ≤ (I.ancestor k).pos := by exact_mod_cast h'
      exact Or.inr (Set.disjoint_left.mpr fun x hx hx' => by
        have := (hsub hx').1
        linarith [hx.2])

theorem left_end_eq_right_start (I : DyadicInterval) :
    ((I.left.pos : ℝ) + 1) * I.left.length = (I.right.pos : ℝ) * I.right.length := by
  simp only [left, right, length]
  push_cast
  ring

/-- If the midpoint of `I` is at most `lo`, the left half misses `[lo, hi)`. -/
theorem disjoint_left_of_mid_le {I : DyadicInterval} {lo hi : ℝ}
    (h : (I.right.pos : ℝ) * I.right.length ≤ lo) : Disjoint (Ico lo hi) I.left.toSet := by
  refine Set.disjoint_left.mpr fun x hx hx' => ?_
  have h1 : x < ((I.left.pos : ℝ) + 1) * I.left.length := hx'.2
  rw [left_end_eq_right_start] at h1
  linarith [hx.1]

/-- If the midpoint of `I` is at least `hi`, the right half misses `[lo, hi)`. -/
theorem disjoint_right_of_le_mid {I : DyadicInterval} {lo hi : ℝ}
    (h : hi ≤ (I.right.pos : ℝ) * I.right.length) : Disjoint (Ico lo hi) I.right.toSet := by
  refine Set.disjoint_left.mpr fun x hx hx' => ?_
  have h1 : (I.right.pos : ℝ) * I.right.length ≤ x := hx'.1
  linarith [hx.2]

/-- The midpoint of an interval of length `2^{e+1}` is the integer `(2k+1) 2^e`. -/
theorem mid_cases {I : DyadicInterval} (hs : 1 ≤ I.scale) {lo hi : ℤ}
    (h1 : (lo : ℝ) < (I.right.pos : ℝ) * I.right.length)
    (h2 : (I.right.pos : ℝ) * I.right.length < hi) :
    ∃ e : ℕ, I.scale = e + 1 ∧ lo < (2 * I.pos + 1) * 2 ^ e ∧ (2 * I.pos + 1) * 2 ^ e < hi := by
  obtain ⟨e, he⟩ : ∃ e : ℕ, I.scale = e + 1 := ⟨(I.scale - 1).toNat, by omega⟩
  have hc : (I.right.pos : ℝ) * I.right.length = (((2 * I.pos + 1) * 2 ^ e : ℤ) : ℝ) := by
    simp only [right, length, he, add_sub_cancel_right, zpow_natCast]
    push_cast
    ring
  rw [hc] at h1 h2
  exact ⟨e, he, by exact_mod_cast h1, by exact_mod_cast h2⟩

/-- `I` is maximal among the dyadic intervals satisfying `p`. -/
def IsMaximal (p : DyadicInterval → Prop) (I : DyadicInterval) : Prop :=
  p I ∧ ∀ k : ℕ, 0 < k → ¬ p (I.ancestor k)

theorem ancestor_zero (I : DyadicInterval) : I.ancestor 0 = I := by
  ext <;> simp [ancestor]

theorem ancestor_ancestor (I : DyadicInterval) (k j : ℕ) :
    (I.ancestor k).ancestor j = I.ancestor (k + j) := by
  have hx := left_mem_toSet I
  have hxk := toSet_subset_ancestor I k hx
  rw [← containing_ancestor hxk j, ← containing_ancestor hx (k + j)]
  congr 1
  change I.scale + (k : ℤ) + (j : ℤ) = I.scale + ((k + j : ℕ) : ℤ)
  push_cast
  ring

/-- A dyadic interval containing `I` is an ancestor of `I`. -/
theorem eq_ancestor_of_subset {I J : DyadicInterval} (hIJ : I.toSet ⊆ J.toSet) {k : ℕ}
    (hk : J.scale = I.scale + k) : I.ancestor k = J := by
  by_contra hne
  have hd := disjoint_of_scale_eq (show (I.ancestor k).scale = J.scale from hk.symm) hne
  have hx := left_mem_toSet I
  exact Set.disjoint_left.mp hd (toSet_subset_ancestor I k hx) (hIJ hx)

theorem maximal_cover_disjoint (p : DyadicInterval → Prop)
    (hb : ∃ M : ℤ, ∀ I, p I → I.scale ≤ M) :
    (∀ I, p I → ∃ J, IsMaximal p J ∧ I.toSet ⊆ J.toSet) ∧
    (∀ I J, IsMaximal p I → IsMaximal p J → I ≠ J → Disjoint I.toSet J.toSet) := by
  classical
  obtain ⟨M, hM⟩ := hb
  constructor
  · intro I hI
    have hk : p (I.ancestor (Nat.findGreatest (fun k => p (I.ancestor k)) (M - I.scale).toNat)) :=
      Nat.findGreatest_spec (P := fun k => p (I.ancestor k)) (Nat.zero_le _)
        (by rw [ancestor_zero]; exact hI)
    refine ⟨_, ⟨hk, fun j hj hpj => ?_⟩, toSet_subset_ancestor I _⟩
    rw [ancestor_ancestor] at hpj
    have hs := hM _ hpj
    change I.scale + ((_ + j : ℕ) : ℤ) ≤ M at hs
    have hle := Nat.le_findGreatest (P := fun k => p (I.ancestor k))
      (n := (M - I.scale).toNat) (by omega) hpj
    omega
  · intro I J hI hJ hne
    wlog h : I.scale ≤ J.scale generalizing I J
    · exact (this J I hJ hI (Ne.symm hne) (by omega)).symm
    rcases disjoint_or_subset I J h with hd | hsub
    · exact hd
    · obtain ⟨k, hk⟩ : ∃ k : ℕ, J.scale = I.scale + k := ⟨(J.scale - I.scale).toNat, by omega⟩
      have hA := eq_ancestor_of_subset hsub hk
      rcases Nat.eq_zero_or_pos k with h0 | hpos
      · subst h0
        rw [ancestor_zero] at hA
        exact absurd hA hne
      · exact absurd (hA ▸ hJ.1) (hI.2 k hpos)

end DyadicInterval

/-- The dyadic cube `∏ᵢ [kᵢ 2^m, (kᵢ+1) 2^m)` in `ℝⁿ = Fin n → ℝ` (sup norm). -/
@[ext] structure DyadicCube (n : ℕ) where
  scale : ℤ
  pos : Fin n → ℤ

namespace DyadicCube

variable {n : ℕ}

instance : Countable (DyadicCube n) :=
  Function.Injective.countable (f := fun Q : DyadicCube n => (Q.scale, Q.pos))
    (fun Q R h => by cases Q; cases R; simp_all)

def side (Q : DyadicCube n) : ℝ := (2 : ℝ) ^ Q.scale

def toSet (Q : DyadicCube n) : Set (Fin n → ℝ) :=
  Set.pi univ fun i => Ico ((Q.pos i : ℝ) * Q.side) ((Q.pos i + 1) * Q.side)

def center (Q : DyadicCube n) : Fin n → ℝ := fun i => ((Q.pos i : ℝ) + 1 / 2) * Q.side

/-- The `k`-th dyadic ancestor. -/
def ancestor (Q : DyadicCube n) (k : ℕ) : DyadicCube n :=
  ⟨Q.scale + k, fun i => Q.pos i / 2 ^ k⟩

def containing (m : ℤ) (x : Fin n → ℝ) : DyadicCube n := ⟨m, fun i => ⌊x i / (2 : ℝ) ^ m⌋⟩

/-- The closed cube `λQ` (same center, side `λ ℓ(Q)`): a closed sup-norm ball. -/
def dilate (lam : ℝ) (Q : DyadicCube n) : Set (Fin n → ℝ) :=
  Metric.closedBall Q.center (lam * Q.side / 2)

/-- The `i`-th coordinate interval of `Q`. -/
def coord (Q : DyadicCube n) (i : Fin n) : DyadicInterval := ⟨Q.scale, Q.pos i⟩

theorem toSet_eq_pi (Q : DyadicCube n) : Q.toSet = Set.pi univ fun i => (Q.coord i).toSet := rfl

theorem side_pos (Q : DyadicCube n) : 0 < Q.side := zpow_pos (by norm_num) _

theorem coord_length (Q : DyadicCube n) (i : Fin n) : (Q.coord i).length = Q.side := rfl

theorem measurableSet_toSet (Q : DyadicCube n) : MeasurableSet Q.toSet :=
  MeasurableSet.univ_pi fun i => (Q.coord i).measurableSet_toSet

theorem toSet_nonempty (Q : DyadicCube n) : Q.toSet.Nonempty :=
  Set.univ_pi_nonempty_iff.mpr fun i => ⟨_, (Q.coord i).left_mem_toSet⟩

theorem volume_toSet (Q : DyadicCube n) : volume Q.toSet = ENNReal.ofReal (Q.side ^ n) := by
  rw [toSet, Real.volume_pi_Ico]
  simp_rw [show ∀ i, ((Q.pos i : ℝ) + 1) * Q.side - (Q.pos i : ℝ) * Q.side = Q.side from
    fun i => by ring]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ENNReal.ofReal_pow Q.side_pos.le]

theorem mem_containing (m : ℤ) (x : Fin n → ℝ) : x ∈ (containing m x).toSet :=
  fun i _ => DyadicInterval.mem_containing m (x i)

theorem coord_ancestor (Q : DyadicCube n) (k : ℕ) (i : Fin n) :
    (Q.ancestor k).coord i = (Q.coord i).ancestor k := rfl

theorem disjoint_or_subset (Q R : DyadicCube n) (h : Q.scale ≤ R.scale) :
    Disjoint Q.toSet R.toSet ∨ Q.toSet ⊆ R.toSet := by
  by_cases hd : ∃ i, Disjoint (Q.coord i).toSet (R.coord i).toSet
  · exact Or.inl (Set.disjoint_univ_pi.mpr hd)
  · right
    rw [not_exists] at hd
    exact Set.pi_mono fun i _ =>
      ((DyadicInterval.disjoint_or_subset (Q.coord i) (R.coord i) h).resolve_left (hd i))

theorem toSet_subset_ancestor (Q : DyadicCube n) (k : ℕ) : Q.toSet ⊆ (Q.ancestor k).toSet :=
  Set.pi_mono fun i _ => DyadicInterval.toSet_subset_ancestor (Q.coord i) k

theorem toSet_subset_closedBall_center (Q : DyadicCube n) :
    Q.toSet ⊆ Metric.closedBall Q.center (Q.side / 2) := by
  intro x hx
  rw [Metric.mem_closedBall, dist_pi_le_iff (by linarith [Q.side_pos])]
  intro i
  have hxi := hx i (mem_univ i)
  simp only [mem_Ico] at hxi
  rw [Real.dist_eq, abs_le]
  simp only [center]
  constructor <;> nlinarith [hxi.1, hxi.2]

theorem toSet_subset_closedBall_of_mem (Q : DyadicCube n) {x : Fin n → ℝ} (hx : x ∈ Q.toSet) :
    Q.toSet ⊆ Metric.closedBall x Q.side := by
  intro y hy
  rw [Metric.mem_closedBall, dist_pi_le_iff Q.side_pos.le]
  intro i
  rw [Real.dist_eq]
  exact (DyadicInterval.abs_sub_lt_length (I := Q.coord i) (hy i (mem_univ i))
    (hx i (mem_univ i))).le

theorem ancestor_side (Q : DyadicCube n) (k : ℕ) : (Q.ancestor k).side = 2 ^ k * Q.side := by
  simp only [side, ancestor]
  rw [zpow_add₀ two_ne_zero, zpow_natCast]
  ring

theorem dilate_nine_subset (Q : DyadicCube n) : Q.dilate 9 ⊆ (Q.ancestor 2).dilate 3 := by
  have hs := Q.side_pos
  have hdist : dist Q.center (Q.ancestor 2).center ≤ 3 * Q.side / 2 := by
    rw [dist_pi_le_iff (by linarith)]
    intro i
    simp only [center, ancestor_side]
    simp only [ancestor]
    obtain ⟨q, r, hr0, hr4, hp⟩ : ∃ q r : ℤ, 0 ≤ r ∧ r < 4 ∧ Q.pos i = 4 * q + r :=
      ⟨Q.pos i / 4, Q.pos i % 4, by omega, by omega, by omega⟩
    have hq : Q.pos i / 2 ^ 2 = q := by rw [hp]; omega
    rw [hq, hp, Real.dist_eq]
    push_cast
    have hr0' : (0 : ℝ) ≤ r := by exact_mod_cast hr0
    have hr3 : (r : ℝ) ≤ 3 := by exact_mod_cast (show r ≤ 3 by omega)
    rw [abs_le]
    constructor <;> nlinarith
  intro y hy
  simp only [dilate, Metric.mem_closedBall] at hy ⊢
  rw [ancestor_side]
  calc dist y (Q.ancestor 2).center ≤ dist y Q.center + dist Q.center (Q.ancestor 2).center :=
        dist_triangle _ _ _
    _ ≤ 9 * Q.side / 2 + 3 * Q.side / 2 := add_le_add hy hdist
    _ = 3 * (2 ^ 2 * Q.side) / 2 := by ring

/-- `Q` is maximal among the cubes satisfying `p`. -/
def IsMaximal (p : DyadicCube n → Prop) (Q : DyadicCube n) : Prop :=
  p Q ∧ ∀ k : ℕ, 0 < k → ¬ p (Q.ancestor k)

theorem ancestor_zero (Q : DyadicCube n) : Q.ancestor 0 = Q := by
  ext <;> simp [ancestor]

theorem ancestor_ancestor (Q : DyadicCube n) (k j : ℕ) :
    (Q.ancestor k).ancestor j = Q.ancestor (k + j) := by
  ext i
  · simp only [ancestor]
    push_cast
    ring
  · exact congrArg DyadicInterval.pos (DyadicInterval.ancestor_ancestor (Q.coord i) k j)

/-- A dyadic cube containing `Q` is an ancestor of `Q`. -/
theorem eq_ancestor_of_subset {Q R : DyadicCube n} (hQR : Q.toSet ⊆ R.toSet) {k : ℕ}
    (hk : R.scale = Q.scale + k) : Q.ancestor k = R := by
  have hsub : ∀ i, (Q.coord i).toSet ⊆ (R.coord i).toSet := by
    rcases Set.pi_subset_pi_iff.mp hQR with h | h
    · exact fun i => h i (mem_univ i)
    · exact absurd h (Set.nonempty_iff_ne_empty.mp Q.toSet_nonempty)
  ext i
  · exact hk.symm
  · exact congrArg DyadicInterval.pos (DyadicInterval.eq_ancestor_of_subset (hsub i) hk)

theorem maximal_cover_disjoint [NeZero n] (p : DyadicCube n → Prop)
    (hb : ∃ M : ℤ, ∀ Q, p Q → Q.scale ≤ M) :
    (∀ Q, p Q → ∃ Q', IsMaximal p Q' ∧ Q.toSet ⊆ Q'.toSet) ∧
    (∀ Q Q', IsMaximal p Q → IsMaximal p Q' → Q ≠ Q' → Disjoint Q.toSet Q'.toSet) := by
  classical
  obtain ⟨M, hM⟩ := hb
  constructor
  · intro Q hQ
    have hk : p (Q.ancestor (Nat.findGreatest (fun k => p (Q.ancestor k)) (M - Q.scale).toNat)) :=
      Nat.findGreatest_spec (P := fun k => p (Q.ancestor k)) (Nat.zero_le _)
        (by rw [ancestor_zero]; exact hQ)
    refine ⟨_, ⟨hk, fun j hj hpj => ?_⟩, toSet_subset_ancestor Q _⟩
    rw [ancestor_ancestor] at hpj
    have hs := hM _ hpj
    change Q.scale + ((_ + j : ℕ) : ℤ) ≤ M at hs
    have hle := Nat.le_findGreatest (P := fun k => p (Q.ancestor k))
      (n := (M - Q.scale).toNat) (by omega) hpj
    omega
  · intro Q R hQ hR hne
    wlog h : Q.scale ≤ R.scale generalizing Q R
    · exact (this R Q hR hQ (Ne.symm hne) (by omega)).symm
    rcases disjoint_or_subset Q R h with hd | hsub
    · exact hd
    · obtain ⟨k, hk⟩ : ∃ k : ℕ, R.scale = Q.scale + k := ⟨(R.scale - Q.scale).toNat, by omega⟩
      have hA := eq_ancestor_of_subset hsub hk
      rcases Nat.eq_zero_or_pos k with h0 | hpos
      · subst h0
        rw [ancestor_zero] at hA
        exact absurd hA hne
      · exact absurd (hA ▸ hR.1) (hQ.2 k hpos)

end DyadicCube

/-! ### Lebesgue differentiation along dyadic squares in `ℝ × ℝ` -/

/-- The dyadic square of side `2^m` containing `p`. -/
def dyadicSquare (m : ℤ) (p : ℝ × ℝ) : Set (ℝ × ℝ) :=
  (DyadicInterval.containing m p.1).toSet ×ˢ (DyadicInterval.containing m p.2).toSet

theorem measurableSet_dyadicSquare (m : ℤ) (p : ℝ × ℝ) : MeasurableSet (dyadicSquare m p) :=
  (DyadicInterval.measurableSet_toSet _).prod (DyadicInterval.measurableSet_toSet _)

/-- `Q_m(p) ⊆ closedBall p (2^m)` for the max norm on `ℝ × ℝ`. -/
theorem dyadicSquare_subset_closedBall (m : ℤ) (p : ℝ × ℝ) :
    dyadicSquare m p ⊆ Metric.closedBall p ((2 : ℝ) ^ m) := by
  intro q hq
  have h1 := DyadicInterval.abs_sub_lt_length hq.1 (DyadicInterval.mem_containing m p.1)
  have h2 := DyadicInterval.abs_sub_lt_length hq.2 (DyadicInterval.mem_containing m p.2)
  rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  exact max_le h1.le h2.le

theorem volume_dyadicSquare (m : ℤ) (p : ℝ × ℝ) :
    volume (dyadicSquare m p) = ENNReal.ofReal ((2 : ℝ) ^ m * (2 : ℝ) ^ m) := by
  rw [dyadicSquare, Measure.volume_eq_prod, Measure.prod_prod, DyadicInterval.volume_toSet,
    DyadicInterval.volume_toSet, ← ENNReal.ofReal_mul (DyadicInterval.length_pos _).le]
  rfl

/-- `|closedBall p r| = 4 r²` for the max norm on `ℝ × ℝ`. -/
theorem volume_closedBall_prod (p : ℝ × ℝ) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.closedBall p r) = 4 * ENNReal.ofReal (r * r) := by
  have hball : Metric.closedBall p r = Metric.closedBall p.1 r ×ˢ Metric.closedBall p.2 r := by
    rw [closedBall_prod_same, Prod.mk.eta]
  rw [hball, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_closedBall,
    Real.volume_closedBall, ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * r),
    ← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
  congr 1
  ring

/-- Comparing densities in `S ⊆ B` with `|B| = c |S|`:
`1 - c (1 - |V ∩ B|/|B|) ≤ |V ∩ S|/|S| ≤ 1`.  No measurability of `V` is needed. -/
theorem density_compare {α : Type*} [MeasurableSpace α] {μ : Measure α} {V S B : Set α} {c : ℝ}
    (hc : 0 < c) (hSB : S ⊆ B) (hS : MeasurableSet S) (hS0 : μ S ≠ 0) (hBfin : μ B ≠ ∞)
    (hBS : μ B = ENNReal.ofReal c * μ S) :
    1 - c * (1 - (μ (V ∩ B) / μ B).toReal) ≤ (μ (V ∩ S) / μ S).toReal ∧
      (μ (V ∩ S) / μ S).toReal ≤ 1 := by
  have hSfin : μ S ≠ ∞ := ne_top_of_le_ne_top hBfin (measure_mono hSB)
  have hxS : μ (V ∩ S) ≤ μ S := measure_mono inter_subset_right
  have hxfin : μ (V ∩ S) ≠ ∞ := ne_top_of_le_ne_top hSfin hxS
  -- `μ (V ∩ B) ≤ μ (V ∩ S) + μ (B \ S)`
  have hsub : V ∩ B ⊆ (V ∩ S) ∪ (B \ S) := by
    rintro q ⟨hqV, hqB⟩
    by_cases hqS : q ∈ S
    · exact Or.inl ⟨hqV, hqS⟩
    · exact Or.inr ⟨hqB, hqS⟩
  have hy : μ (V ∩ B) ≤ μ (V ∩ S) + (μ B - μ S) := by
    calc μ (V ∩ B) ≤ μ ((V ∩ S) ∪ (B \ S)) := measure_mono hsub
      _ ≤ μ (V ∩ S) + μ (B \ S) := measure_union_le _ _
      _ = μ (V ∩ S) + (μ B - μ S) := by rw [measure_sdiff hSB hS.nullMeasurableSet hSfin]
  -- pass to real numbers
  have hs : 0 < (μ S).toReal := ENNReal.toReal_pos hS0 hSfin
  have hb : (μ B).toReal = c * (μ S).toReal := by
    rw [hBS, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.le]
  have hyr : (μ (V ∩ B)).toReal ≤ (μ (V ∩ S)).toReal + ((μ B).toReal - (μ S).toReal) := by
    have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hxfin, ENNReal.sub_ne_top hBfin⟩) hy
    rwa [ENNReal.toReal_add hxfin (ENNReal.sub_ne_top hBfin),
      ENNReal.toReal_sub_of_le (measure_mono hSB) hBfin] at h
  have hxr : (μ (V ∩ S)).toReal ≤ (μ S).toReal := ENNReal.toReal_mono hSfin hxS
  rw [ENNReal.toReal_div, ENNReal.toReal_div, hb]
  constructor
  · rw [le_div_iff₀ hs]
    have h4 : c * ((μ (V ∩ B)).toReal / (c * (μ S).toReal)) * (μ S).toReal =
        (μ (V ∩ B)).toReal := by
      field_simp
    linarith
  · exact (div_le_one hs).mpr hxr

/-- The dyadic radii `2^m` tend to `0` from above as `m → -∞`. -/
theorem tendsto_two_zpow_nhdsGT : Tendsto (fun m : ℤ => (2 : ℝ) ^ m) atBot (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun m =>
    show (2 : ℝ) ^ m ∈ Ioi 0 from zpow_pos (by norm_num : (0 : ℝ) < 2) m⟩
  have h := (tendsto_rpow_atBot_of_base_gt_one 2 (by norm_num)).comp
    (tendsto_intCast_atBot_iff.mpr tendsto_id : Tendsto (fun m : ℤ => (m : ℝ)) atBot atBot)
  refine h.congr fun m => ?_
  simp only [Function.comp, Real.rpow_intCast]

/-- Squeeze: if `u → 1` and `1 - c (1 - u) ≤ v ≤ 1` (real parts), then `v → 1`. -/
theorem tendsto_one_of_density_squeeze {ι : Type*} {l : Filter ι} {u v : ι → ℝ≥0∞} {c : ℝ}
    (hu : Tendsto u l (𝓝 1)) (hv : ∀ i, v i ≠ ∞)
    (key : ∀ i, 1 - c * (1 - (u i).toReal) ≤ (v i).toReal ∧ (v i).toReal ≤ 1) :
    Tendsto v l (𝓝 1) := by
  have hu' : Tendsto (fun i => (u i).toReal) l (𝓝 1) := by
    have h := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp hu
    rwa [ENNReal.toReal_one] at h
  have hlow : Tendsto (fun i => 1 - c * (1 - (u i).toReal)) l (𝓝 1) := by
    have h : Tendsto (fun i => 1 - c * (1 - (u i).toReal)) l (𝓝 (1 - c * (1 - 1))) :=
      tendsto_const_nhds.sub ((tendsto_const_nhds.sub hu').const_mul c)
    rwa [sub_self, mul_zero, sub_zero] at h
  have hv' := tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
    (fun i => (key i).1) (fun i => (key i).2)
  refine (ENNReal.tendsto_toReal_iff hv ENNReal.one_ne_top).mp ?_
  rwa [ENNReal.toReal_one]

/-- At a density point of `V` for closed balls, the density of `V` in the dyadic squares
`Q_m(p)` tends to `1` as `m → -∞`. -/
theorem tendsto_density_dyadicSquare_of_closedBall {V : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (hp : Tendsto (fun r => volume (V ∩ Metric.closedBall p r) / volume (Metric.closedBall p r))
      (𝓝[>] 0) (𝓝 1)) :
    Tendsto (fun m : ℤ => volume (V ∩ dyadicSquare m p) / volume (dyadicSquare m p)) atBot
      (𝓝 1) := by
  have hS0 : ∀ m : ℤ, volume (dyadicSquare m p) ≠ 0 := fun m => by
    rw [volume_dyadicSquare]
    exact (ENNReal.ofReal_pos.mpr (by positivity : (0 : ℝ) < (2 : ℝ) ^ m * (2 : ℝ) ^ m)).ne'
  refine tendsto_one_of_density_squeeze (c := 4) (hp.comp tendsto_two_zpow_nhdsGT)
    (fun m => ENNReal.div_ne_top (ne_top_of_le_ne_top
      (volume_dyadicSquare m p ▸ ENNReal.ofReal_ne_top) (measure_mono inter_subset_right)) (hS0 m))
    fun m => density_compare (by norm_num) (dyadicSquare_subset_closedBall m p)
      (measurableSet_dyadicSquare m p) (hS0 m) measure_closedBall_lt_top.ne
      (by rw [volume_closedBall_prod p (zpow_pos (by norm_num : (0 : ℝ) < 2) m).le,
        volume_dyadicSquare, ENNReal.ofReal_ofNat])

/-- Lebesgue differentiation along dyadic squares in `ℝ × ℝ`. -/
theorem ae_tendsto_density_dyadicSquare (V : Set (ℝ × ℝ)) :
    ∀ᵐ p ∂(volume.restrict V),
      Tendsto (fun m : ℤ =>
        volume (V ∩ (DyadicInterval.containing m p.1).toSet ×ˢ (DyadicInterval.containing m p.2).toSet) /
          volume ((DyadicInterval.containing m p.1).toSet ×ˢ (DyadicInterval.containing m p.2).toSet))
        atBot (𝓝 1) := by
  filter_upwards [Besicovitch.ae_tendsto_measure_inter_div (volume : Measure (ℝ × ℝ)) V]
    with p hp
  exact tendsto_density_dyadicSquare_of_closedBall hp

/-! ### Lebesgue differentiation along dyadic intervals in `ℝ` -/

theorem DyadicInterval.containing_subset_closedBall (m : ℤ) (x : ℝ) :
    (DyadicInterval.containing m x).toSet ⊆ Metric.closedBall x ((2 : ℝ) ^ m) := by
  intro y hy
  rw [Metric.mem_closedBall, Real.dist_eq]
  exact (DyadicInterval.abs_sub_lt_length hy (DyadicInterval.mem_containing m x)).le

theorem DyadicInterval.tendsto_density_of_closedBall {V : Set ℝ} {x : ℝ}
    (hx : Tendsto (fun r => volume (V ∩ Metric.closedBall x r) / volume (Metric.closedBall x r))
      (𝓝[>] 0) (𝓝 1)) :
    Tendsto (fun m : ℤ => volume (V ∩ (DyadicInterval.containing m x).toSet) /
      volume (DyadicInterval.containing m x).toSet) atBot (𝓝 1) := by
  have hS0 : ∀ m : ℤ, volume (DyadicInterval.containing m x).toSet ≠ 0 := fun m => by
    rw [DyadicInterval.volume_toSet]
    exact (ENNReal.ofReal_pos.mpr (DyadicInterval.length_pos _)).ne'
  refine tendsto_one_of_density_squeeze (c := 2) (hx.comp tendsto_two_zpow_nhdsGT)
    (fun m => ENNReal.div_ne_top (ne_top_of_le_ne_top
      (DyadicInterval.volume_toSet _ ▸ ENNReal.ofReal_ne_top) (measure_mono inter_subset_right))
      (hS0 m))
    fun m => density_compare (by norm_num) (DyadicInterval.containing_subset_closedBall m x)
      (DyadicInterval.measurableSet_toSet _) (hS0 m) measure_closedBall_lt_top.ne
      (by rw [Real.volume_closedBall, DyadicInterval.volume_toSet,
        ← ENNReal.ofReal_mul (by norm_num)]; rfl)

/-- Dyadic differentiation in `ℝⁿ`, from differentiation along sup-norm balls. -/
theorem DyadicCube.tendsto_density_of_closedBall {n : ℕ} {V : Set (Fin n → ℝ)} {x : Fin n → ℝ}
    (hx : Tendsto (fun r => volume (V ∩ Metric.closedBall x r) / volume (Metric.closedBall x r))
      (𝓝[>] 0) (𝓝 1)) :
    Tendsto (fun m : ℤ => volume (V ∩ (DyadicCube.containing m x).toSet) /
      volume (DyadicCube.containing m x).toSet) atBot (𝓝 1) := by
  have hS0 : ∀ m : ℤ, volume (DyadicCube.containing m x).toSet ≠ 0 := fun m => by
    rw [DyadicCube.volume_toSet]
    exact (ENNReal.ofReal_pos.mpr (pow_pos (DyadicCube.side_pos _) n)).ne'
  refine tendsto_one_of_density_squeeze (c := 2 ^ n) (hx.comp tendsto_two_zpow_nhdsGT)
    (fun m => ENNReal.div_ne_top (ne_top_of_le_ne_top
      (DyadicCube.volume_toSet _ ▸ ENNReal.ofReal_ne_top) (measure_mono inter_subset_right))
      (hS0 m))
    fun m => density_compare (by positivity)
      (DyadicCube.toSet_subset_closedBall_of_mem _ (DyadicCube.mem_containing m x))
      (DyadicCube.measurableSet_toSet _) (hS0 m) measure_closedBall_lt_top.ne ?_
  change volume (Metric.closedBall x ((2 : ℝ) ^ m)) = _
  rw [Real.volume_pi_closedBall _ (zpow_pos (by norm_num) m).le, DyadicCube.volume_toSet,
    Fintype.card_fin, ← ENNReal.ofReal_mul (by positivity), mul_pow]
  rfl

/-- Lebesgue differentiation along dyadic cubes. -/
theorem ae_tendsto_density_dyadicCube {n : ℕ} (V : Set (Fin n → ℝ)) :
    ∀ᵐ x ∂(volume.restrict V),
      Tendsto (fun m : ℤ => volume (V ∩ (DyadicCube.containing m x).toSet) /
        volume (DyadicCube.containing m x).toSet) atBot (𝓝 1) := by
  filter_upwards [Besicovitch.ae_tendsto_measure_inter_div (volume : Measure (Fin n → ℝ)) V]
    with x hx
  exact DyadicCube.tendsto_density_of_closedBall hx

/-- Lebesgue differentiation along dyadic intervals. -/
theorem DyadicInterval.ae_tendsto_density (V : Set ℝ) :
    ∀ᵐ x ∂(volume.restrict V),
      Tendsto (fun m : ℤ => volume (V ∩ (DyadicInterval.containing m x).toSet) /
        volume (DyadicInterval.containing m x).toSet) atBot (𝓝 1) := by
  filter_upwards [Besicovitch.ae_tendsto_measure_inter_div (volume : Measure ℝ) V] with x hx
  exact DyadicInterval.tendsto_density_of_closedBall hx

/-! ### Lattice sums and tails -/

lemma lattice_aux_summable_nat {p : ℝ} (hp : 1 < p) :
    Summable (fun n : ℕ => (1 + (n : ℝ)) ^ (-p)) := by
  have h := (summable_nat_add_iff 1).mpr
    (Real.summable_nat_rpow.mpr (by linarith : -p < -1))
  refine h.congr (fun n => ?_)
  simp only [Nat.cast_add, Nat.cast_one]
  ring_nf

lemma lattice_aux_summable_int {p : ℝ} (hp : 1 < p) :
    Summable (fun j : ℤ => (1 + |(j : ℝ)|) ^ (-p)) := by
  apply Summable.of_nat_of_neg
  · refine (lattice_aux_summable_nat hp).congr (fun n => ?_)
    simp
  · refine (lattice_aux_summable_nat hp).congr (fun n => ?_)
    simp

lemma lattice_aux_one_dim {p : ℝ} (hp : 1 < p) :
    ∃ S : ℝ, ∀ t : ℝ, ∀ s : Finset ℤ, ∑ j ∈ s, (1 + |t - (j : ℝ)|) ^ (-p) ≤ S := by
  set g : ℤ → ℝ := fun j => (1 + |(j : ℝ)|) ^ (-p) with hg_def
  have hg : Summable g := lattice_aux_summable_int hp
  have hg0 : ∀ j, 0 ≤ g j := fun j => Real.rpow_nonneg (by positivity) _
  refine ⟨2 ^ p * ∑' j, g j, fun t s => ?_⟩
  set m : ℤ := ⌊t⌋ with hm
  have key : ∀ j : ℤ, (1 + |t - (j : ℝ)|) ^ (-p) ≤ 2 ^ p * g (m - j) := by
    intro j
    have h1 : 0 ≤ t - m := Int.fract_nonneg t
    have h2 : t - m < 1 := Int.fract_lt_one t
    have hle : (1 + |((m - j : ℤ) : ℝ)|) / 2 ≤ 1 + |t - (j : ℝ)| := by
      push_cast
      have : |(m : ℝ) - j| ≤ |t - j| + 1 := by
        calc |(m : ℝ) - j| = |(t - j) - (t - m)| := by ring_nf
          _ ≤ |t - j| + |t - m| := abs_sub _ _
          _ ≤ |t - j| + 1 := by rw [abs_of_nonneg h1]; linarith
      linarith [abs_nonneg (t - j)]
    have hpos : 0 < (1 + |((m - j : ℤ) : ℝ)|) / 2 := by positivity
    calc (1 + |t - (j : ℝ)|) ^ (-p) ≤ ((1 + |((m - j : ℤ) : ℝ)|) / 2) ^ (-p) :=
          Real.rpow_le_rpow_of_nonpos hpos hle (by linarith)
      _ = 2 ^ p * g (m - j) := by
          rw [Real.div_rpow (by positivity) (by norm_num),
            Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), div_inv_eq_mul, mul_comm]
  calc ∑ j ∈ s, (1 + |t - (j : ℝ)|) ^ (-p) ≤ ∑ j ∈ s, 2 ^ p * g (m - j) :=
        Finset.sum_le_sum (fun j _ => key j)
    _ = 2 ^ p * ∑ j ∈ s, g (m - j) := by rw [Finset.mul_sum]
    _ ≤ 2 ^ p * ∑' j, g (m - j) := by
        gcongr
        exact ((Equiv.subLeft m).summable_iff.mpr hg).sum_le_tsum s (fun j _ => hg0 _)
    _ = 2 ^ p * ∑' j, g j := by
        congr 1
        exact (Equiv.subLeft m).tsum_eq g

lemma lattice_aux_prod_bound {n : ℕ} (hn : 0 < n) {N : ℝ} (hN : 0 ≤ N) (x : Fin n → ℝ) :
    (1 + ‖x‖) ^ (-N) ≤ ∏ i, (1 + |x i|) ^ (-(N / n)) := by
  have hx : 0 < 1 + ‖x‖ := by positivity
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  calc (1 + ‖x‖) ^ (-N) = ∏ _i : Fin n, (1 + ‖x‖) ^ (-(N / n)) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.rpow_natCast,
          ← Real.rpow_mul hx.le]
        congr 1
        field_simp
    _ ≤ ∏ i, (1 + |x i|) ^ (-(N / n)) := by
        apply Finset.prod_le_prod₀
        · intro i _; exact Real.rpow_nonneg hx.le _
        · intro i _
          apply Real.rpow_le_rpow_of_nonpos (by positivity)
          · have := norm_le_pi_norm x i
            rw [Real.norm_eq_abs] at this
            linarith
          · have : 0 ≤ N / n := by positivity
            linarith

lemma lattice_aux_partial {n : ℕ} {N : ℝ} (hN : (n : ℝ) < N) :
    ∃ C, ∀ a : Fin n → ℝ, ∀ u : Finset (Fin n → ℤ),
      ∑ k ∈ u, (1 + ‖a - fun i => (k i : ℝ)‖) ^ (-N) ≤ C := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨1, fun a u => ?_⟩
    have h1 : ∀ k : Fin 0 → ℤ, (1 + ‖a - fun i => (k i : ℝ)‖) ^ (-N) = 1 := by
      intro k
      have : (a - fun i => (k i : ℝ)) = 0 := Subsingleton.elim _ _
      rw [this, norm_zero, add_zero, Real.one_rpow]
    simp only [h1, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast Finset.card_le_one_of_subsingleton u
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hp : 1 < N / n := by
      rw [lt_div_iff₀ hn']; linarith
    obtain ⟨S, hS⟩ := lattice_aux_one_dim hp
    refine ⟨S ^ n, fun a u => ?_⟩
    set t : Fin n → Finset ℤ := fun i => u.image (fun k => k i) with ht
    calc ∑ k ∈ u, (1 + ‖a - fun i => (k i : ℝ)‖) ^ (-N)
        ≤ ∑ k ∈ u, ∏ i, (1 + |a i - (k i : ℝ)|) ^ (-(N / n)) := by
          apply Finset.sum_le_sum; intro k _
          exact lattice_aux_prod_bound hn (by linarith) _
      _ ≤ ∑ k ∈ Fintype.piFinset t, ∏ i, (1 + |a i - (k i : ℝ)|) ^ (-(N / n)) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro k hk
            rw [Fintype.mem_piFinset]
            intro i
            exact Finset.mem_image_of_mem _ hk
          · intro k _ _
            exact Finset.prod_nonneg (fun i _ => Real.rpow_nonneg (by positivity) _)
      _ = ∏ i, ∑ j ∈ t i, (1 + |a i - (j : ℝ)|) ^ (-(N / n)) := by
          rw [Finset.prod_univ_sum]
      _ ≤ ∏ _i : Fin n, S := by
          apply Finset.prod_le_prod₀
          · intro i _
            exact Finset.sum_nonneg (fun j _ => Real.rpow_nonneg (by positivity) _)
          · intro i _; exact hS _ _
      _ = S ^ n := by simp

theorem lattice_sum_le {n : ℕ} {N : ℝ} (hN : (n : ℝ) < N) :
    ∃ C, ∀ a : Fin n → ℝ, Summable (fun k : Fin n → ℤ => (1 + ‖a - fun i => (k i : ℝ)‖) ^ (-N)) ∧
      ∑' k : Fin n → ℤ, (1 + ‖a - fun i => (k i : ℝ)‖) ^ (-N) ≤ C := by
  obtain ⟨C, hC⟩ := lattice_aux_partial hN
  exact ⟨C, fun a => ⟨summable_of_sum_le (fun k => Real.rpow_nonneg (by positivity) _) (hC a),
    Real.tsum_le_of_sum_le (fun k => Real.rpow_nonneg (by positivity) _) (hC a)⟩⟩

lemma lattice_aux_pointwise {N : ℝ} (hN : 0 ≤ N) {x y d : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hd : 0 ≤ d) (hxyd : d ≤ x + y) :
    (1 + x) ^ (-N) * (1 + y) ^ (-N) ≤
      2 ^ N * (1 + d) ^ (-N) * ((1 + x) ^ (-N) + (1 + y) ^ (-N)) := by
  have key : ∀ x : ℝ, 0 ≤ x → d ≤ 2 * x → (1 + x) ^ (-N) ≤ 2 ^ N * (1 + d) ^ (-N) := by
    intro x hx hdx
    calc (1 + x) ^ (-N) ≤ ((1 + d) / 2) ^ (-N) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
      _ = 2 ^ N * (1 + d) ^ (-N) := by
          rw [Real.div_rpow (by positivity) (by norm_num),
            Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), div_inv_eq_mul, mul_comm]
  have hx' : 0 ≤ (1 + x) ^ (-N) := Real.rpow_nonneg (by positivity) _
  have hy' : 0 ≤ (1 + y) ^ (-N) := Real.rpow_nonneg (by positivity) _
  have hC : 0 ≤ 2 ^ N * (1 + d) ^ (-N) := by positivity
  rcases le_total y x with h | h
  · have := key x hx (by linarith)
    calc (1 + x) ^ (-N) * (1 + y) ^ (-N) ≤ (2 ^ N * (1 + d) ^ (-N)) * (1 + y) ^ (-N) :=
          mul_le_mul_of_nonneg_right this hy'
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ hC
          linarith
  · have := key y hy (by linarith)
    calc (1 + x) ^ (-N) * (1 + y) ^ (-N) ≤ (1 + x) ^ (-N) * (2 ^ N * (1 + d) ^ (-N)) :=
          mul_le_mul_of_nonneg_left this hx'
      _ = (2 ^ N * (1 + d) ^ (-N)) * (1 + x) ^ (-N) := by ring
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ hC
          linarith

theorem lattice_conv_le {n : ℕ} {N : ℝ} (hN : (n : ℝ) < N) :
    ∃ C, ∀ a b : Fin n → ℝ,
      ∑' k : Fin n → ℤ, (1 + ‖a - fun i => (k i : ℝ)‖) ^ (-N) * (1 + ‖b - fun i => (k i : ℝ)‖) ^ (-N)
        ≤ C * (1 + ‖a - b‖) ^ (-N) := by
  obtain ⟨C, hC⟩ := lattice_aux_partial hN
  have hN0 : 0 ≤ N := le_trans (Nat.cast_nonneg n) hN.le
  refine ⟨2 ^ N * (2 * C), fun a b => ?_⟩
  apply Real.tsum_le_of_sum_le (fun k => mul_nonneg (Real.rpow_nonneg (by positivity) _)
    (Real.rpow_nonneg (by positivity) _))
  intro u
  calc ∑ k ∈ u, (1 + ‖a - fun i => (k i : ℝ)‖) ^ (-N) * (1 + ‖b - fun i => (k i : ℝ)‖) ^ (-N)
      ≤ ∑ k ∈ u, 2 ^ N * (1 + ‖a - b‖) ^ (-N) * ((1 + ‖a - fun i => (k i : ℝ)‖) ^ (-N) +
          (1 + ‖b - fun i => (k i : ℝ)‖) ^ (-N)) := by
        apply Finset.sum_le_sum; intro k _
        apply lattice_aux_pointwise hN0 (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
        calc ‖a - b‖ = ‖(a - fun i => (k i : ℝ)) - (b - fun i => (k i : ℝ))‖ := by
              rw [sub_sub_sub_cancel_right]
          _ ≤ _ := norm_sub_le _ _
    _ = 2 ^ N * (1 + ‖a - b‖) ^ (-N) * (∑ k ∈ u, (1 + ‖a - fun i => (k i : ℝ)‖) ^ (-N) +
          ∑ k ∈ u, (1 + ‖b - fun i => (k i : ℝ)‖) ^ (-N)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ 2 ^ N * (1 + ‖a - b‖) ^ (-N) * (C + C) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact add_le_add (hC a u) (hC b u)
    _ = 2 ^ N * (2 * C) * (1 + ‖a - b‖) ^ (-N) := by ring

theorem tail_integral_le {n : ℕ} {N : ℝ} (hN : (n : ℝ) + 1 < N) :
    ∃ C, ∀ R : ℝ, 0 ≤ R →
      ∫ z in {z : Fin n → ℝ | R < ‖z‖}, (1 + ‖z‖) ^ (-N) ≤ C * (1 + R) ^ (-(N - n - 1)) := by
  have hfin : (Module.finrank ℝ (Fin n → ℝ) : ℝ) = n := by simp
  have hg : Integrable (fun z : Fin n → ℝ => (1 + ‖z‖) ^ (-((n : ℝ) + 1))) :=
    integrable_one_add_norm (by rw [hfin]; linarith)
  have hf : Integrable (fun z : Fin n → ℝ => (1 + ‖z‖) ^ (-N)) :=
    integrable_one_add_norm (by rw [hfin]; linarith)
  refine ⟨∫ z : Fin n → ℝ, (1 + ‖z‖) ^ (-((n : ℝ) + 1)), fun R hR => ?_⟩
  have hs : MeasurableSet {z : Fin n → ℝ | R < ‖z‖} :=
    measurableSet_lt measurable_const measurable_norm
  calc ∫ z in {z : Fin n → ℝ | R < ‖z‖}, (1 + ‖z‖) ^ (-N)
      ≤ ∫ z in {z : Fin n → ℝ | R < ‖z‖},
          (1 + R) ^ (-(N - n - 1)) * (1 + ‖z‖) ^ (-((n : ℝ) + 1)) := by
        apply setIntegral_mono_on hf.integrableOn (hg.const_mul _).integrableOn hs
        intro z hz
        simp only [Set.mem_ofPred_eq] at hz
        have hz1 : 0 < 1 + ‖z‖ := by positivity
        calc (1 + ‖z‖) ^ (-N)
            = (1 + ‖z‖) ^ (-(N - n - 1)) * (1 + ‖z‖) ^ (-((n : ℝ) + 1)) := by
              rw [← Real.rpow_add hz1]; congr 1; ring
          _ ≤ (1 + R) ^ (-(N - n - 1)) * (1 + ‖z‖) ^ (-((n : ℝ) + 1)) := by
              apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hz1.le _)
              exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
    _ = (1 + R) ^ (-(N - n - 1)) *
          ∫ z in {z : Fin n → ℝ | R < ‖z‖}, (1 + ‖z‖) ^ (-((n : ℝ) + 1)) := by
        rw [integral_const_mul]
    _ ≤ (1 + R) ^ (-(N - n - 1)) * ∫ z, (1 + ‖z‖) ^ (-((n : ℝ) + 1)) := by
        apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (by positivity) _)
        exact setIntegral_le_integral hg
          (Eventually.of_forall fun z => Real.rpow_nonneg (by positivity) _)
    _ = _ := mul_comm _ _

/-! ### Weights -/

def A2Dyadic (w : ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ I : DyadicInterval,
    ((∫⁻ x in I.toSet, w x) / ENNReal.ofReal I.length) *
    ((∫⁻ x in I.toSet, (w x)⁻¹) / ENNReal.ofReal I.length)

/-- `A₂` characteristic over cubes (closed sup-norm balls). -/
def A2 {n : ℕ} (w : (Fin n → ℝ) → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ (x : Fin n → ℝ) (r : ℝ) (_ : 0 < r),
    ((∫⁻ y in Metric.closedBall x r, w y) / volume (Metric.closedBall x r)) *
    ((∫⁻ y in Metric.closedBall x r, (w y)⁻¹) / volume (Metric.closedBall x r))

/-- Cauchy–Schwarz for lower integrals, squared form. -/
theorem lintegral_mul_sq_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ≥0∞}
    (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    (∫⁻ a, f a * g a ∂μ) ^ 2 ≤ (∫⁻ a, f a ^ 2 ∂μ) * ∫⁻ a, g a ^ 2 ∂μ := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hf hg
  simp only [Pi.mul_apply, ENNReal.rpow_two] at h
  calc (∫⁻ a, f a * g a ∂μ) ^ 2
      ≤ ((∫⁻ a, f a ^ 2 ∂μ) ^ (1 / 2 : ℝ) * (∫⁻ a, g a ^ 2 ∂μ) ^ (1 / 2 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ zero_le h 2
    _ = (∫⁻ a, f a ^ 2 ∂μ) * ∫⁻ a, g a ^ 2 ∂μ := by
        rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast ((∫⁻ a, g a ^ 2 ∂μ) ^ _),
          ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
        norm_num

/-- The `A₂` transfer inequality for dyadic intervals, division-free form. -/
theorem A2Dyadic_transfer (w : ℝ → ℝ≥0∞) (hw : Measurable w) (h0 : ∀ᵐ x, w x ≠ 0)
    (htop : ∀ᵐ x, w x ≠ ∞) (I : DyadicInterval) {E : Set ℝ} (_hE : MeasurableSet E)
    (hEI : E ⊆ I.toSet) :
    volume E ^ 2 * (∫⁻ y in I.toSet, w y) ≤ A2Dyadic w * volume I.toSet ^ 2 * ∫⁻ y in E, w y := by
  -- Cauchy–Schwarz: `|E|² ≤ w(E) ∫_E w⁻¹`
  have hCS : volume E ^ 2 ≤ (∫⁻ y in E, w y) * ∫⁻ y in E, (w y)⁻¹ := by
    have h := lintegral_mul_sq_le (μ := volume.restrict E) (f := fun y => w y ^ (1 / 2 : ℝ))
      (g := fun y => (w y)⁻¹ ^ (1 / 2 : ℝ)) (hw.pow_const _).aemeasurable
      (hw.inv.pow_const _).aemeasurable
    have h1 : ∫⁻ y in E, w y ^ (1 / 2 : ℝ) * (w y)⁻¹ ^ (1 / 2 : ℝ) = volume E := by
      rw [← setLIntegral_one]
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae h0, ae_restrict_of_ae htop] with y hy0 hyt
      rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.mul_inv_cancel hy0 hyt,
        ENNReal.one_rpow]
    have h2 : ∀ y, (w y ^ (1 / 2 : ℝ)) ^ 2 = w y := fun y => by
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num
    have h3 : ∀ y, ((w y)⁻¹ ^ (1 / 2 : ℝ)) ^ 2 = (w y)⁻¹ := fun y => by
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num
    simp only [h2, h3] at h
    rwa [h1] at h
  have hsub : ∫⁻ y in E, (w y)⁻¹ ≤ ∫⁻ y in I.toSet, (w y)⁻¹ := lintegral_mono_set hEI
  have hL0 : ENNReal.ofReal I.length ≠ 0 := (ENNReal.ofReal_pos.mpr I.length_pos).ne'
  have hLt : ENNReal.ofReal I.length ≠ ∞ := ENNReal.ofReal_ne_top
  have hA : (∫⁻ y in I.toSet, w y) * (∫⁻ y in I.toSet, (w y)⁻¹) ≤
      A2Dyadic w * volume I.toSet ^ 2 := by
    have hle : ((∫⁻ y in I.toSet, w y) / ENNReal.ofReal I.length) *
        ((∫⁻ y in I.toSet, (w y)⁻¹) / ENNReal.ofReal I.length) ≤ A2Dyadic w :=
      le_iSup (fun J : DyadicInterval => ((∫⁻ x in J.toSet, w x) / ENNReal.ofReal J.length) *
        ((∫⁻ x in J.toSet, (w x)⁻¹) / ENNReal.ofReal J.length)) I
    calc (∫⁻ y in I.toSet, w y) * (∫⁻ y in I.toSet, (w y)⁻¹)
        = ((∫⁻ y in I.toSet, w y) / ENNReal.ofReal I.length * ENNReal.ofReal I.length) *
            ((∫⁻ y in I.toSet, (w y)⁻¹) / ENNReal.ofReal I.length *
              ENNReal.ofReal I.length) := by
          rw [ENNReal.div_mul_cancel hL0 hLt, ENNReal.div_mul_cancel hL0 hLt]
      _ = ((∫⁻ y in I.toSet, w y) / ENNReal.ofReal I.length) *
            ((∫⁻ y in I.toSet, (w y)⁻¹) / ENNReal.ofReal I.length) *
              ENNReal.ofReal I.length ^ 2 := by ring
      _ ≤ A2Dyadic w * ENNReal.ofReal I.length ^ 2 := mul_le_mul_left hle _
      _ = A2Dyadic w * volume I.toSet ^ 2 := by rw [I.volume_toSet]
  calc volume E ^ 2 * (∫⁻ y in I.toSet, w y)
      ≤ ((∫⁻ y in E, w y) * ∫⁻ y in E, (w y)⁻¹) * (∫⁻ y in I.toSet, w y) :=
        mul_le_mul_left hCS _
    _ ≤ ((∫⁻ y in E, w y) * ∫⁻ y in I.toSet, (w y)⁻¹) * (∫⁻ y in I.toSet, w y) := by
        gcongr
    _ = (∫⁻ y in E, w y) * ((∫⁻ y in I.toSet, w y) * ∫⁻ y in I.toSet, (w y)⁻¹) := by ring
    _ ≤ (∫⁻ y in E, w y) * (A2Dyadic w * volume I.toSet ^ 2) := mul_le_mul_right hA _
    _ = A2Dyadic w * volume I.toSet ^ 2 * ∫⁻ y in E, w y := by ring

/-- Cauchy–Schwarz for a weight: `|E|² ≤ w(E) ∫_E w⁻¹`. -/
theorem volume_sq_le_lintegral_mul {α : Type*} [MeasureSpace α] {w : α → ℝ≥0∞}
    (hw : Measurable w) (h0 : ∀ᵐ x, w x ≠ 0) (htop : ∀ᵐ x, w x ≠ ∞) (E : Set α) :
    volume E ^ 2 ≤ (∫⁻ y in E, w y) * ∫⁻ y in E, (w y)⁻¹ := by
  have h := lintegral_mul_sq_le (μ := volume.restrict E) (f := fun y => w y ^ (1 / 2 : ℝ))
    (g := fun y => (w y)⁻¹ ^ (1 / 2 : ℝ)) (hw.pow_const _).aemeasurable
    (hw.inv.pow_const _).aemeasurable
  have h1 : ∫⁻ y in E, w y ^ (1 / 2 : ℝ) * (w y)⁻¹ ^ (1 / 2 : ℝ) = volume E := by
    rw [← setLIntegral_one]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae h0, ae_restrict_of_ae htop] with y hy0 hyt
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.mul_inv_cancel hy0 hyt,
      ENNReal.one_rpow]
  have h2 : ∀ y, (w y ^ (1 / 2 : ℝ)) ^ 2 = w y := fun y => by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have h3 : ∀ y, ((w y)⁻¹ ^ (1 / 2 : ℝ)) ^ 2 = (w y)⁻¹ := fun y => by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  simp only [h2, h3] at h
  rwa [h1] at h

/-- The `A₂` transfer inequality for cubes, division-free form. -/
theorem A2_transfer {n : ℕ} (w : (Fin n → ℝ) → ℝ≥0∞) (hw : Measurable w)
    (h0 : ∀ᵐ x, w x ≠ 0) (htop : ∀ᵐ x, w x ≠ ∞) {x : Fin n → ℝ} {r : ℝ} (hr : 0 < r)
    {E : Set (Fin n → ℝ)} (_hE : MeasurableSet E) (hEB : E ⊆ Metric.closedBall x r) :
    volume E ^ 2 * (∫⁻ y in Metric.closedBall x r, w y) ≤
      A2 w * volume (Metric.closedBall x r) ^ 2 * ∫⁻ y in E, w y := by
  have hCS := volume_sq_le_lintegral_mul hw h0 htop E
  have hsub : ∫⁻ y in E, (w y)⁻¹ ≤ ∫⁻ y in Metric.closedBall x r, (w y)⁻¹ := lintegral_mono_set hEB
  have hL0 : volume (Metric.closedBall x r) ≠ 0 := (Metric.measure_closedBall_pos volume x hr).ne'
  have hLt : volume (Metric.closedBall x r) ≠ ∞ := measure_closedBall_lt_top.ne
  have hA : (∫⁻ y in Metric.closedBall x r, w y) * (∫⁻ y in Metric.closedBall x r, (w y)⁻¹) ≤
      A2 w * volume (Metric.closedBall x r) ^ 2 := by
    have hle : ((∫⁻ y in Metric.closedBall x r, w y) / volume (Metric.closedBall x r)) *
        ((∫⁻ y in Metric.closedBall x r, (w y)⁻¹) / volume (Metric.closedBall x r)) ≤ A2 w := by
      unfold A2
      exact le_iSup_of_le x (le_iSup_of_le r (le_iSup_of_le hr le_rfl))
    calc (∫⁻ y in Metric.closedBall x r, w y) * (∫⁻ y in Metric.closedBall x r, (w y)⁻¹)
        = ((∫⁻ y in Metric.closedBall x r, w y) / volume (Metric.closedBall x r) *
              volume (Metric.closedBall x r)) *
            ((∫⁻ y in Metric.closedBall x r, (w y)⁻¹) / volume (Metric.closedBall x r) *
              volume (Metric.closedBall x r)) := by
          rw [ENNReal.div_mul_cancel hL0 hLt, ENNReal.div_mul_cancel hL0 hLt]
      _ = ((∫⁻ y in Metric.closedBall x r, w y) / volume (Metric.closedBall x r)) *
            ((∫⁻ y in Metric.closedBall x r, (w y)⁻¹) / volume (Metric.closedBall x r)) *
              volume (Metric.closedBall x r) ^ 2 := by ring
      _ ≤ A2 w * volume (Metric.closedBall x r) ^ 2 := mul_le_mul_left hle _
  calc volume E ^ 2 * (∫⁻ y in Metric.closedBall x r, w y)
      ≤ ((∫⁻ y in E, w y) * ∫⁻ y in E, (w y)⁻¹) * (∫⁻ y in Metric.closedBall x r, w y) :=
        mul_le_mul_left hCS _
    _ ≤ ((∫⁻ y in E, w y) * ∫⁻ y in Metric.closedBall x r, (w y)⁻¹) *
          (∫⁻ y in Metric.closedBall x r, w y) := by gcongr
    _ = (∫⁻ y in E, w y) * ((∫⁻ y in Metric.closedBall x r, w y) *
          ∫⁻ y in Metric.closedBall x r, (w y)⁻¹) := by ring
    _ ≤ (∫⁻ y in E, w y) * (A2 w * volume (Metric.closedBall x r) ^ 2) := mul_le_mul_right hA _
    _ = A2 w * volume (Metric.closedBall x r) ^ 2 * ∫⁻ y in E, w y := by ring

end SFBelow
