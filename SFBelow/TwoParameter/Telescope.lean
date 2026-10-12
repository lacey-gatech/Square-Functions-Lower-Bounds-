import SFBelow.TwoParameter.Basic
import SFBelow.TwoParameter.LocalInequality

/-!
# Mixed second differences and telescoping (paper, Lemma 5.6; blueprint, Section 6.2)
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

noncomputable section

namespace SFBelow.TwoParameter

/-- `Δ_R` for the densities of `V` in the four children of `R`. -/
def Delta (V : Set (ℝ × ℝ)) (R : Rect) : ℝ :=
  mixedDiff (density V (R.1.left, R.2.left)) (density V (R.1.left, R.2.right))
    (density V (R.1.right, R.2.left)) (density V (R.1.right, R.2.right))

/-- `E_{m,k} 1_V`. -/
def avg (V : Set (ℝ × ℝ)) (m k : ℤ) (p : ℝ × ℝ) : ℝ :=
  density V (DyadicInterval.containing m p.1, DyadicInterval.containing k p.2)

/-- `Φ(m,k) = ∫ (E_{m,k} 1_V)^{5/2}`. -/
def Phi (V : Set (ℝ × ℝ)) (m k : ℤ) : ℝ := ∫ p, Psi (avg V m k p)

/-! ### General profiles

The telescoping identity holds for any profile `φ` with `|φ x| ≤ x` on `[0,1]`; the paper
uses `φ = Ψ` (Lemma 5.6) and, for Example 5.19, `φ(x) = x³`. -/

/-- An admissible profile: measurable, with `|φ x| ≤ x` on `[0,1]`. -/
def IsProfile (φ : ℝ → ℝ) : Prop := Measurable φ ∧ ∀ x ∈ Icc (0 : ℝ) 1, |φ x| ≤ x

/-- `Φ_φ(m,k) = ∫ φ(E_{m,k} 1_V)`. -/
def PhiF (φ : ℝ → ℝ) (V : Set (ℝ × ℝ)) (m k : ℤ) : ℝ := ∫ p, φ (avg V m k p)

/-- The mixed second difference of a profile `φ` at `a,b,c,d = p_ll, p_lr, p_rl, p_rr`. -/
def mixedDiffF (φ : ℝ → ℝ) (a b c d : ℝ) : ℝ :=
  (φ a + φ b + φ c + φ d) / 4 - (φ ((a + b) / 2) + φ ((c + d) / 2)) / 2
    - (φ ((a + c) / 2) + φ ((b + d) / 2)) / 2 + φ ((a + b + c + d) / 4)

/-- `Δ^φ_R` for the densities of `V` in the four children of `R`. -/
def DeltaF (φ : ℝ → ℝ) (V : Set (ℝ × ℝ)) (R : Rect) : ℝ :=
  mixedDiffF φ (density V (R.1.left, R.2.left)) (density V (R.1.left, R.2.right))
    (density V (R.1.right, R.2.left)) (density V (R.1.right, R.2.right))

theorem Phi_eq_PhiF (V : Set (ℝ × ℝ)) : Phi V = PhiF Psi V := rfl

theorem Delta_eq_DeltaF (V : Set (ℝ × ℝ)) : Delta V = DeltaF Psi V := rfl

theorem isProfile_Psi : IsProfile Psi :=
  ⟨continuous_Psi.measurable, fun x hx => by
    rw [abs_of_nonneg (Psi_nonneg x)]
    exact Psi_le_self hx⟩

/-! ### The tiling by rectangles of fixed scales -/

/-- The dyadic rectangles with side lengths `2^m` and `2^k`. -/
abbrev Tile (m k : ℤ) := {R : Rect // R.1.scale = m ∧ R.2.scale = k}

theorem tile_disjoint (m k : ℤ) :
    Pairwise (Function.onFun Disjoint fun R : Tile m k => R.1.toSet) := by
  intro R R' hne
  simp only [Function.onFun, Rect.toSet]
  rw [Set.disjoint_prod]
  by_cases h1 : R.1.1 = R'.1.1
  · right
    have h2 : R.1.2 ≠ R'.1.2 := fun h2 => hne (Subtype.ext (Prod.ext h1 h2))
    exact DyadicInterval.disjoint_of_scale_eq (R.2.2.trans R'.2.2.symm) h2
  · left
    exact DyadicInterval.disjoint_of_scale_eq (R.2.1.trans R'.2.1.symm) h1

theorem iUnion_tile (m k : ℤ) : ⋃ R : Tile m k, R.1.toSet = univ := by
  refine eq_univ_of_forall fun p => mem_iUnion.mpr ?_
  exact ⟨⟨(DyadicInterval.containing m p.1, DyadicInterval.containing k p.2), rfl, rfl⟩,
    DyadicInterval.mem_containing m p.1, DyadicInterval.mem_containing k p.2⟩

/-! ### The averages `E_{m,k} 1_V` -/

theorem avg_eq_of_mem (V : Set (ℝ × ℝ)) {R : Rect} {p : ℝ × ℝ} (hp : p ∈ R.toSet) :
    avg V R.1.scale R.2.scale p = density V R := by
  simp only [avg, DyadicInterval.containing_eq_of_mem hp.1,
    DyadicInterval.containing_eq_of_mem hp.2]

theorem avg_nonneg (V : Set (ℝ × ℝ)) (m k : ℤ) (p : ℝ × ℝ) : 0 ≤ avg V m k p :=
  density_nonneg _ _

theorem avg_le_one (V : Set (ℝ × ℝ)) (m k : ℤ) (p : ℝ × ℝ) : avg V m k p ≤ 1 :=
  density_le_one _ _

theorem measurable_avg (V : Set (ℝ × ℝ)) (m k : ℤ) : Measurable (avg V m k) := by
  have hf : Measurable fun p : ℝ × ℝ => (⌊p.1 / (2 : ℝ) ^ m⌋, ⌊p.2 / (2 : ℝ) ^ k⌋) :=
    (Int.measurable_floor.comp (measurable_fst.div_const _)).prodMk
      (Int.measurable_floor.comp (measurable_snd.div_const _))
  have heq : avg V m k = (fun ij : ℤ × ℤ => density V (⟨m, ij.1⟩, ⟨k, ij.2⟩)) ∘
      fun p : ℝ × ℝ => (⌊p.1 / (2 : ℝ) ^ m⌋, ⌊p.2 / (2 : ℝ) ^ k⌋) := by
    funext p
    simp only [avg, DyadicInterval.containing, Function.comp]
  rw [heq]
  exact (measurable_of_countable _).comp hf

/-- `∫ E_{m,k} 1_V = |V|`. -/
theorem lintegral_avg {V : Set (ℝ × ℝ)} (hV : MeasurableSet V) (m k : ℤ) :
    ∫⁻ p, ENNReal.ofReal (avg V m k p) = volume V := by
  have htile : ∀ R : Tile m k,
      ∫⁻ p in R.1.toSet, ENNReal.ofReal (avg V m k p) = volume (V ∩ R.1.toSet) := by
    rintro ⟨R, hm, hk⟩
    subst hm hk
    rw [setLIntegral_congr_fun R.measurableSet_toSet
      (fun p hp => by rw [avg_eq_of_mem V hp]), setLIntegral_const, R.volume_toSet,
      ← ENNReal.ofReal_mul (density_nonneg V R), density_mul_area,
      ENNReal.ofReal_toReal (volume_inter_toSet_ne_top V R)]
  rw [← setLIntegral_univ, ← iUnion_tile m k,
    lintegral_iUnion (fun R => R.1.measurableSet_toSet) (tile_disjoint m k)]
  simp_rw [htile]
  rw [← measure_iUnion (fun R R' h => (tile_disjoint m k h).mono inter_subset_right
    inter_subset_right) (fun R => hV.inter R.1.measurableSet_toSet), ← inter_iUnion,
    iUnion_tile, inter_univ]

theorem integrable_avg {V : Set (ℝ × ℝ)} (hV : MeasurableSet V) (hfin : volume V ≠ ∞)
    (m k : ℤ) : Integrable (avg V m k) := by
  refine ⟨(measurable_avg V m k).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall (avg_nonneg V m k)), lintegral_avg hV]
  exact hfin.lt_top

theorem integrable_comp_avg {φ : ℝ → ℝ} (hφ : IsProfile φ) {V : Set (ℝ × ℝ)}
    (hV : MeasurableSet V) (hfin : volume V ≠ ∞) (m k : ℤ) :
    Integrable fun p => φ (avg V m k p) := by
  refine (integrable_avg hV hfin m k).mono'
    (hφ.1.comp (measurable_avg V m k)).aestronglyMeasurable ?_
  refine Eventually.of_forall fun p => ?_
  rw [Real.norm_eq_abs]
  exact hφ.2 _ ⟨avg_nonneg V m k p, avg_le_one V m k p⟩

theorem integrable_Psi_avg {V : Set (ℝ × ℝ)} (hV : MeasurableSet V) (hfin : volume V ≠ ∞)
    (m k : ℤ) : Integrable fun p => Psi (avg V m k p) :=
  integrable_comp_avg isProfile_Psi hV hfin m k

/-! ### Integrals over a single rectangle -/

theorem setIntegral_rect_of_eqOn {f : ℝ × ℝ → ℝ} {R : Rect} {c : ℝ}
    (h : ∀ p ∈ R.toSet, f p = c) : ∫ p in R.toSet, f p = R.area * c := by
  rw [setIntegral_congr_fun R.measurableSet_toSet h, setIntegral_const, smul_eq_mul,
    measureReal_def, R.volume_toSet, ENNReal.toReal_ofReal R.area_pos.le]

theorem setIntegral_split_fst {f : ℝ × ℝ → ℝ} (hf : Integrable f) (I J : DyadicInterval) :
    ∫ p in Rect.toSet (I, J), f p =
      (∫ p in Rect.toSet (I.left, J), f p) + ∫ p in Rect.toSet (I.right, J), f p := by
  rw [toSet_split_fst]
  exact setIntegral_union (disjoint_split_fst I J) (Rect.measurableSet_toSet _)
    hf.integrableOn hf.integrableOn

theorem setIntegral_split_snd {f : ℝ × ℝ → ℝ} (hf : Integrable f) (I J : DyadicInterval) :
    ∫ p in Rect.toSet (I, J), f p =
      (∫ p in Rect.toSet (I, J.left), f p) + ∫ p in Rect.toSet (I, J.right), f p := by
  rw [toSet_split_snd]
  exact setIntegral_union (disjoint_split_snd I J) (Rect.measurableSet_toSet _)
    hf.integrableOn hf.integrableOn

theorem Rect.area_left (I J : DyadicInterval) :
    Rect.area (I.left, J) = Rect.area (I, J) / 2 := by
  simp only [Rect.area, I.length_left]; ring

theorem Rect.area_right (I J : DyadicInterval) :
    Rect.area (I.right, J) = Rect.area (I, J) / 2 := by
  simp only [Rect.area, I.length_right]; ring

theorem Rect.area_left' (I J : DyadicInterval) :
    Rect.area (I, J.left) = Rect.area (I, J) / 2 := by
  simp only [Rect.area, J.length_left]; ring

theorem Rect.area_right' (I J : DyadicInterval) :
    Rect.area (I, J.right) = Rect.area (I, J) / 2 := by
  simp only [Rect.area, J.length_right]; ring

theorem comp_avg_eq_of_mem (φ : ℝ → ℝ) (V : Set (ℝ × ℝ)) {I J : DyadicInterval} {p : ℝ × ℝ}
    (hp : p ∈ Rect.toSet (I, J)) {m k : ℤ} (hm : I.scale = m) (hk : J.scale = k) :
    φ (avg V m k p) = φ (density V (I, J)) := by
  subst hm hk
  rw [avg_eq_of_mem V hp]

/-- `∫_R φ(E_{m,k} 1_V) = |R| φ(q)`. -/
theorem integral_rect_WF (φ : ℝ → ℝ) (V : Set (ℝ × ℝ)) (I J : DyadicInterval) :
    ∫ p in Rect.toSet (I, J), φ (avg V I.scale J.scale p) =
      Rect.area (I, J) * φ (density V (I, J)) :=
  setIntegral_rect_of_eqOn fun p hp => by rw [avg_eq_of_mem V (R := (I, J)) hp]

/-- `∫_R φ(E_{m-1,k} 1_V) = (|R|/2) (φ(r_l) + φ(r_r))`. -/
theorem integral_rect_YF {φ : ℝ → ℝ} (hφ : IsProfile φ) {V : Set (ℝ × ℝ)}
    (hV : MeasurableSet V) (hfin : volume V ≠ ∞)
    (I J : DyadicInterval) :
    ∫ p in Rect.toSet (I, J), φ (avg V (I.scale - 1) J.scale p) =
      Rect.area (I, J) / 2 * (φ (density V (I.left, J)) + φ (density V (I.right, J))) := by
  let f := fun p => φ (avg V (I.scale - 1) J.scale p)
  rw [setIntegral_split_fst (f := f) (integrable_comp_avg hφ hV hfin _ _) I J,
    setIntegral_rect_of_eqOn (f := f) (R := (I.left, J)) (c := φ (density V (I.left, J)))
      (fun p hp => comp_avg_eq_of_mem φ V hp rfl rfl),
    setIntegral_rect_of_eqOn (f := f) (R := (I.right, J)) (c := φ (density V (I.right, J)))
      (fun p hp => comp_avg_eq_of_mem φ V hp rfl rfl),
    Rect.area_left, Rect.area_right]
  ring

/-- `∫_R φ(E_{m,k-1} 1_V) = (|R|/2) (φ(c_l) + φ(c_r))`. -/
theorem integral_rect_ZF {φ : ℝ → ℝ} (hφ : IsProfile φ) {V : Set (ℝ × ℝ)}
    (hV : MeasurableSet V) (hfin : volume V ≠ ∞)
    (I J : DyadicInterval) :
    ∫ p in Rect.toSet (I, J), φ (avg V I.scale (J.scale - 1) p) =
      Rect.area (I, J) / 2 * (φ (density V (I, J.left)) + φ (density V (I, J.right))) := by
  let f := fun p => φ (avg V I.scale (J.scale - 1) p)
  rw [setIntegral_split_snd (f := f) (integrable_comp_avg hφ hV hfin _ _) I J,
    setIntegral_rect_of_eqOn (f := f) (R := (I, J.left)) (c := φ (density V (I, J.left)))
      (fun p hp => comp_avg_eq_of_mem φ V hp rfl rfl),
    setIntegral_rect_of_eqOn (f := f) (R := (I, J.right)) (c := φ (density V (I, J.right)))
      (fun p hp => comp_avg_eq_of_mem φ V hp rfl rfl),
    Rect.area_left', Rect.area_right']
  ring

/-- `∫_R φ(E_{m-1,k-1} 1_V) = (|R|/4) ∑ φ(p_ab)`. -/
theorem integral_rect_XF {φ : ℝ → ℝ} (hφ : IsProfile φ) {V : Set (ℝ × ℝ)}
    (hV : MeasurableSet V) (hfin : volume V ≠ ∞)
    (I J : DyadicInterval) :
    ∫ p in Rect.toSet (I, J), φ (avg V (I.scale - 1) (J.scale - 1) p) =
      Rect.area (I, J) / 4 * (φ (density V (I.left, J.left)) + φ (density V (I.left, J.right))
        + φ (density V (I.right, J.left)) + φ (density V (I.right, J.right))) := by
  let f := fun p => φ (avg V (I.scale - 1) (J.scale - 1) p)
  have hf : Integrable f := integrable_comp_avg hφ hV hfin _ _
  rw [setIntegral_split_fst hf I J, setIntegral_split_snd hf I.left J,
    setIntegral_split_snd hf I.right J,
    setIntegral_rect_of_eqOn (f := f) (R := (I.left, J.left))
      (c := φ (density V (I.left, J.left))) (fun p hp => comp_avg_eq_of_mem φ V hp rfl rfl),
    setIntegral_rect_of_eqOn (f := f) (R := (I.left, J.right))
      (c := φ (density V (I.left, J.right))) (fun p hp => comp_avg_eq_of_mem φ V hp rfl rfl),
    setIntegral_rect_of_eqOn (f := f) (R := (I.right, J.left))
      (c := φ (density V (I.right, J.left))) (fun p hp => comp_avg_eq_of_mem φ V hp rfl rfl),
    setIntegral_rect_of_eqOn (f := f) (R := (I.right, J.right))
      (c := φ (density V (I.right, J.right))) (fun p hp => comp_avg_eq_of_mem φ V hp rfl rfl)]
  simp only [Rect.area, I.length_left, I.length_right, J.length_left, J.length_right]
  ring

/-- `|R| Δ^φ_R` as a combination of the four rectangle integrals. -/
theorem area_mul_DeltaF {φ : ℝ → ℝ} (hφ : IsProfile φ) {V : Set (ℝ × ℝ)}
    (hV : MeasurableSet V) (hfin : volume V ≠ ∞)
    (I J : DyadicInterval) :
    Rect.area (I, J) * DeltaF φ V (I, J) =
      (∫ p in Rect.toSet (I, J), φ (avg V (I.scale - 1) (J.scale - 1) p))
        - (∫ p in Rect.toSet (I, J), φ (avg V (I.scale - 1) J.scale p))
        - (∫ p in Rect.toSet (I, J), φ (avg V I.scale (J.scale - 1) p))
        + ∫ p in Rect.toSet (I, J), φ (avg V I.scale J.scale p) := by
  rw [integral_rect_XF hφ hV hfin, integral_rect_YF hφ hV hfin, integral_rect_ZF hφ hV hfin,
    integral_rect_WF φ]
  have hrl := density_split_snd hV I.left J
  have hrr := density_split_snd hV I.right J
  have hcl := density_split_fst hV I J.left
  have hcr := density_split_fst hV I J.right
  have hq : density V (I, J) = (density V (I.left, J.left) + density V (I.left, J.right)
      + density V (I.right, J.left) + density V (I.right, J.right)) / 4 := by
    rw [density_split_fst hV I J, hrl, hrr]; ring
  rw [hrl, hrr, hcl, hcr, hq]
  simp only [DeltaF, mixedDiffF]
  ring_nf

/-! ### The telescoping identity -/

/-- The tile-wise sum of `|R| Δ^φ_R` converges to the mixed second difference of `Φ`. -/
theorem hasSum_area_mul_DeltaF {φ : ℝ → ℝ} (hφ : IsProfile φ) {V : Set (ℝ × ℝ)}
    (hV : MeasurableSet V) (hfin : volume V ≠ ∞)
    (m k : ℤ) :
    HasSum (fun R : {R : Rect // R.1.scale = m ∧ R.2.scale = k} => R.1.area * DeltaF φ V R.1)
      (PhiF φ V (m - 1) (k - 1) - PhiF φ V (m - 1) k - PhiF φ V m (k - 1) + PhiF φ V m k) := by
  have hasSum_Phi : ∀ m' k' : ℤ,
      HasSum (fun R : Tile m k => ∫ p in R.1.toSet, φ (avg V m' k' p)) (PhiF φ V m' k') := by
    intro m' k'
    have h := hasSum_integral_iUnion (fun R : Tile m k => R.1.measurableSet_toSet)
      (tile_disjoint m k) (integrable_comp_avg hφ hV hfin m' k').integrableOn
    rwa [iUnion_tile, Measure.restrict_univ] at h
  have key : ∀ R : Tile m k, R.1.area * DeltaF φ V R.1 =
      (∫ p in R.1.toSet, φ (avg V (m - 1) (k - 1) p))
        - (∫ p in R.1.toSet, φ (avg V (m - 1) k p))
        - (∫ p in R.1.toSet, φ (avg V m (k - 1) p))
        + ∫ p in R.1.toSet, φ (avg V m k p) := by
    rintro ⟨⟨I, J⟩, hm, hk⟩
    subst hm hk
    exact area_mul_DeltaF hφ hV hfin I J
  rw [show (fun R : Tile m k => R.1.area * DeltaF φ V R.1) = _ from funext key]
  exact (((hasSum_Phi (m - 1) (k - 1)).sub (hasSum_Phi (m - 1) k)).sub
    (hasSum_Phi m (k - 1))).add (hasSum_Phi m k)

theorem telescope_stepF {φ : ℝ → ℝ} (hφ : IsProfile φ) {V : Set (ℝ × ℝ)}
    (hV : MeasurableSet V) (hfin : volume V ≠ ∞) (m k : ℤ) :
    ∑' R : {R : Rect // R.1.scale = m ∧ R.2.scale = k}, R.1.area * DeltaF φ V R.1 =
      PhiF φ V (m - 1) (k - 1) - PhiF φ V (m - 1) k - PhiF φ V m (k - 1) + PhiF φ V m k :=
  (hasSum_area_mul_DeltaF hφ hV hfin m k).tsum_eq

/-- One-variable telescoping over `(a, b]`. -/
theorem sum_Ioc_telescope (G : ℤ → ℝ) {a b : ℤ} (hab : a ≤ b) :
    ∑ m ∈ Finset.Ioc a b, (G m - G (m - 1)) = G b - G a := by
  induction b, hab using Int.leInduction with
  | base => simp
  | succ n hn ih =>
    rw [show Finset.Ioc a (n + 1) = insert (n + 1) (Finset.Ioc a n) by ext x; simp; omega,
      Finset.sum_insert (by simp), ih, add_sub_cancel_right]
    ring

/-- Two-variable telescoping of mixed second differences. -/
theorem sum_Ioc_Ioc_telescope (F : ℤ → ℤ → ℝ) {a b c d : ℤ} (hab : a ≤ b) (hcd : c ≤ d) :
    ∑ m ∈ Finset.Ioc a b, ∑ k ∈ Finset.Ioc c d,
        (F (m - 1) (k - 1) - F (m - 1) k - F m (k - 1) + F m k) =
      F a c - F a d - F b c + F b d := by
  have inner : ∀ m, ∑ k ∈ Finset.Ioc c d,
      (F (m - 1) (k - 1) - F (m - 1) k - F m (k - 1) + F m k) =
        (F m d - F m c) - (F (m - 1) d - F (m - 1) c) := by
    intro m
    rw [← sum_Ioc_telescope (fun k => F m k) hcd, ← sum_Ioc_telescope (fun k => F (m - 1) k) hcd,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [Finset.sum_congr rfl fun m _ => inner m]
  have h := sum_Ioc_telescope (fun m => F m d - F m c) hab
  linarith

/-- The telescoping identity for a general profile. -/
theorem telescopeF {φ : ℝ → ℝ} (hφ : IsProfile φ) {V : Set (ℝ × ℝ)}
    (hV : MeasurableSet V) (hfin : volume V ≠ ∞) {a b c d : ℤ}
    (hab : a < b) (hcd : c < d) :
    ∑ m ∈ Finset.Ioc a b, ∑ k ∈ Finset.Ioc c d,
        ∑' R : {R : Rect // R.1.scale = m ∧ R.2.scale = k}, R.1.area * DeltaF φ V R.1 =
      PhiF φ V a c - PhiF φ V a d - PhiF φ V b c + PhiF φ V b d := by
  simp_rw [telescope_stepF hφ hV hfin]
  exact sum_Ioc_Ioc_telescope (PhiF φ V) hab.le hcd.le


/-! ### The case `φ = Ψ` -/

theorem Psi_avg_eq_of_mem (V : Set (ℝ × ℝ)) {I J : DyadicInterval} {p : ℝ × ℝ}
    (hp : p ∈ Rect.toSet (I, J)) {m k : ℤ} (hm : I.scale = m) (hk : J.scale = k) :
    Psi (avg V m k p) = Psi (density V (I, J)) :=
  comp_avg_eq_of_mem Psi V hp hm hk

theorem area_mul_Delta {V : Set (ℝ × ℝ)} (hV : MeasurableSet V) (hfin : volume V ≠ ∞)
    (I J : DyadicInterval) :
    Rect.area (I, J) * Delta V (I, J) =
      (∫ p in Rect.toSet (I, J), Psi (avg V (I.scale - 1) (J.scale - 1) p))
        - (∫ p in Rect.toSet (I, J), Psi (avg V (I.scale - 1) J.scale p))
        - (∫ p in Rect.toSet (I, J), Psi (avg V I.scale (J.scale - 1) p))
        + ∫ p in Rect.toSet (I, J), Psi (avg V I.scale J.scale p) :=
  area_mul_DeltaF isProfile_Psi hV hfin I J

theorem hasSum_area_mul_Delta {V : Set (ℝ × ℝ)} (hV : MeasurableSet V) (hfin : volume V ≠ ∞)
    (m k : ℤ) :
    HasSum (fun R : {R : Rect // R.1.scale = m ∧ R.2.scale = k} => R.1.area * Delta V R.1)
      (Phi V (m - 1) (k - 1) - Phi V (m - 1) k - Phi V m (k - 1) + Phi V m k) :=
  hasSum_area_mul_DeltaF isProfile_Psi hV hfin m k

theorem telescope_step {V : Set (ℝ × ℝ)} (hV : MeasurableSet V) (hfin : volume V ≠ ∞) (m k : ℤ) :
    ∑' R : {R : Rect // R.1.scale = m ∧ R.2.scale = k}, R.1.area * Delta V R.1 =
      Phi V (m - 1) (k - 1) - Phi V (m - 1) k - Phi V m (k - 1) + Phi V m k :=
  telescope_stepF isProfile_Psi hV hfin m k

/-- Lemma 5.6, the telescoping identity. -/
theorem telescope {V : Set (ℝ × ℝ)} (hV : MeasurableSet V) (hfin : volume V ≠ ∞) {a b c d : ℤ}
    (hab : a < b) (hcd : c < d) :
    ∑ m ∈ Finset.Ioc a b, ∑ k ∈ Finset.Ioc c d,
        ∑' R : {R : Rect // R.1.scale = m ∧ R.2.scale = k}, R.1.area * Delta V R.1 =
      Phi V a c - Phi V a d - Phi V b c + Phi V b d :=
  telescopeF isProfile_Psi hV hfin hab hcd

/-! ### Lemma 5.6 (i): decay of `Φ` -/

theorem integral_avg {V : Set (ℝ × ℝ)} (hV : MeasurableSet V) (m k : ℤ) :
    ∫ p, avg V m k p = (volume V).toReal := by
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (avg_nonneg V m k))
    (measurable_avg V m k).aestronglyMeasurable, lintegral_avg hV]

theorem avg_le {V : Set (ℝ × ℝ)} (hfin : volume V ≠ ∞) (m k : ℤ) (p : ℝ × ℝ) :
    avg V m k p ≤ (volume V).toReal / ((2 : ℝ) ^ m * (2 : ℝ) ^ k) := by
  show (volume (V ∩ _)).toReal / ((2 : ℝ) ^ m * (2 : ℝ) ^ k) ≤ _
  gcongr
  exact inter_subset_left

theorem Psi_le_mul {x M : ℝ} (hx : 0 ≤ x) (hxM : x ≤ M) : Psi x ≤ M * Real.sqrt M * x := by
  have h1 : Real.sqrt x ≤ Real.sqrt M := Real.sqrt_le_sqrt hxM
  have h2 : x * Real.sqrt x ≤ M * Real.sqrt M :=
    mul_le_mul hxM h1 (Real.sqrt_nonneg x) (hx.trans hxM)
  calc Psi x = x * (x * Real.sqrt x) := by unfold Psi; ring
    _ ≤ x * (M * Real.sqrt M) := mul_le_mul_of_nonneg_left h2 hx
    _ = M * Real.sqrt M * x := by ring

theorem Phi_bounds {V : Set (ℝ × ℝ)} (hV : MeasurableSet V) (hfin : volume V ≠ ∞) (m k : ℤ) :
    0 ≤ Phi V m k ∧
      Phi V m k ≤ (volume V).toReal ^ (5 / 2 : ℝ) * (2 : ℝ) ^ (-(3 / 2 : ℝ) * ((m : ℝ) + k)) := by
  refine ⟨integral_nonneg fun p => Psi_nonneg _, ?_⟩
  set A := (volume V).toReal with hA
  set t : ℝ := (m : ℝ) + k with ht
  have hA0 : 0 ≤ A := ENNReal.toReal_nonneg
  have hD : (2 : ℝ) ^ m * (2 : ℝ) ^ k = (2 : ℝ) ^ t := by
    rw [ht, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_intCast, Real.rpow_intCast]
  have hD0 : 0 < (2 : ℝ) ^ t := Real.rpow_pos_of_pos (by norm_num) t
  have hD2 : 0 < (2 : ℝ) ^ (t / 2) := Real.rpow_pos_of_pos (by norm_num) _
  -- `Φ ≤ M √M ∫ E_{m,k} 1_V` with `M = |V| 2^{-m-k}`
  have hbound : Phi V m k ≤ A / (2 : ℝ) ^ t * Real.sqrt (A / (2 : ℝ) ^ t) * A := by
    calc Phi V m k = ∫ p, Psi (avg V m k p) := rfl
      _ ≤ ∫ p, A / (2 : ℝ) ^ t * Real.sqrt (A / (2 : ℝ) ^ t) * avg V m k p :=
          integral_mono (integrable_Psi_avg hV hfin m k)
            ((integrable_avg hV hfin m k).const_mul _)
            fun p => Psi_le_mul (avg_nonneg V m k p) (hD ▸ avg_le hfin m k p)
      _ = A / (2 : ℝ) ^ t * Real.sqrt (A / (2 : ℝ) ^ t) * A := by
          rw [integral_const_mul, integral_avg hV]
  refine hbound.trans (le_of_eq ?_)
  have hsqrtD : Real.sqrt ((2 : ℝ) ^ t) = (2 : ℝ) ^ (t / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    ring_nf
  have hA52 : A ^ (5 / 2 : ℝ) = A ^ (1 / 2 : ℝ) * A ^ 2 := by
    rw [show (5 / 2 : ℝ) = 1 / 2 + 2 by norm_num, Real.rpow_add' hA0 (by norm_num), Real.rpow_two]
  have h232 : (2 : ℝ) ^ (-(3 / 2 : ℝ) * t) = ((2 : ℝ) ^ t * (2 : ℝ) ^ (t / 2))⁻¹ := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    ring_nf
  rw [Real.sqrt_div hA0, hsqrtD, Real.sqrt_eq_rpow, hA52, h232]
  field_simp

/-! ### Lemma 5.6 (ii): the diagonal limit -/

theorem avg_eq_toReal_div (V : Set (ℝ × ℝ)) (m k : ℤ) (p : ℝ × ℝ) :
    avg V m k p =
      (volume (V ∩ (DyadicInterval.containing m p.1).toSet ×ˢ (DyadicInterval.containing k p.2).toSet) /
        volume ((DyadicInterval.containing m p.1).toSet ×ˢ
          (DyadicInterval.containing k p.2).toSet)).toReal := by
  have h := Rect.volume_toSet (DyadicInterval.containing m p.1, DyadicInterval.containing k p.2)
  simp only [Rect.toSet] at h
  rw [ENNReal.toReal_div, h, ENNReal.toReal_ofReal (Rect.area_pos _).le]
  rfl

/-- The diagonal limit for a general profile with `0 ≤ φ` and `φ 1 = 1`.  Uses dyadic Lebesgue
differentiation in `ℝ × ℝ` (`ae_tendsto_density_dyadicSquare`). -/
theorem PhiF_diag_lower {φ : ℝ → ℝ} (hφ : IsProfile φ) (hφc : Continuous φ)
    (hφ0 : ∀ x, 0 ≤ x → 0 ≤ φ x) (hφ1 : φ 1 = 1) {V : Set (ℝ × ℝ)} (hV : MeasurableSet V)
    (hfin : volume V ≠ ∞) :
    ∀ ε > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, (volume V).toReal - ε ≤ PhiF φ V (-N) (-N) := by
  have : IsFiniteMeasure (volume.restrict V) := isFiniteMeasure_restrict.mpr hfin
  -- dominated convergence on `V`: `∫_V φ(E_{-N,-N} 1_V) → |V|`
  have hlim : Tendsto (fun N : ℕ => ∫ p in V, φ (avg V (-N) (-N) p)) atTop
      (𝓝 (∫ _ in V, φ 1)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun N => (hφ.1.comp (measurable_avg V _ _)).aestronglyMeasurable)
      (integrable_const 1)
      (fun N => Eventually.of_forall fun p => ?_) ?_
    · rw [Real.norm_eq_abs]
      exact (hφ.2 _ ⟨avg_nonneg V _ _ p, avg_le_one V _ _ p⟩).trans (avg_le_one V _ _ p)
    · filter_upwards [ae_tendsto_density_dyadicSquare V] with p hp
      have h1 := hp.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
      have h2 := ((hφc.tendsto 1).comp
        ((ENNReal.tendsto_toReal ENNReal.one_ne_top).comp h1))
      refine h2.congr fun N => ?_
      simp only [Function.comp]
      rw [avg_eq_toReal_div]
  have hconst : ∫ _ in V, φ 1 = (volume V).toReal := by
    simp [hφ1, measureReal_def]
  rw [hconst] at hlim
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (hlim.eventually (Ioi_mem_nhds (by linarith : (volume V).toReal - ε < (volume V).toReal)))
  refine ⟨N₀, fun N hN => ?_⟩
  have h1 : (volume V).toReal - ε < ∫ p in V, φ (avg V (-N) (-N) p) := hN₀ N hN
  have h2 : ∫ p in V, φ (avg V (-N) (-N) p) ≤ PhiF φ V (-N) (-N) :=
    setIntegral_le_integral (integrable_comp_avg hφ hV hfin _ _)
      (Eventually.of_forall fun p => hφ0 _ (avg_nonneg V _ _ p))
  linarith

/-- Lemma 5.6 (ii). -/
theorem Phi_diag_lower {V : Set (ℝ × ℝ)} (hV : MeasurableSet V) (hfin : volume V ≠ ∞) :
    ∀ ε > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, (volume V).toReal - ε ≤ Phi V (-N) (-N) :=
  PhiF_diag_lower isProfile_Psi continuous_Psi (fun x _ => Psi_nonneg x) (by simp [Psi]) hV hfin

end SFBelow.TwoParameter
