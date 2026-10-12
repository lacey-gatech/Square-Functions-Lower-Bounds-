import SFBelow.WeightedDyadic

/-!
# The two-parameter setting (paper, Section 5.1; blueprint, Section 6.1)

Dyadic rectangles, product Haar functions, the product square function.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

noncomputable section

namespace SFBelow.TwoParameter

abbrev Rect := DyadicInterval × DyadicInterval

def Rect.toSet (R : Rect) : Set (ℝ × ℝ) := R.1.toSet ×ˢ R.2.toSet

def Rect.area (R : Rect) : ℝ := R.1.length * R.2.length

def haarR (R : Rect) (p : ℝ × ℝ) : ℝ := haar R.1 p.1 * haar R.2 p.2

def coeff (V : Set (ℝ × ℝ)) (R : Rect) : ℝ := ∫ p, V.indicator 1 p * haarR R p

def density (V : Set (ℝ × ℝ)) (R : Rect) : ℝ := (volume (V ∩ R.toSet)).toReal / R.area

/-- `(S 1_V)²`, valued in `[0, ∞]`. -/
def sqFunSq (V : Set (ℝ × ℝ)) (p : ℝ × ℝ) : ℝ≥0∞ :=
  ∑' R : Rect, ENNReal.ofReal (coeff V R ^ 2 / R.area) * R.toSet.indicator 1 p

/-! ### Elementary facts about rectangles and densities -/

theorem Rect.measurableSet_toSet (R : Rect) : MeasurableSet R.toSet :=
  R.1.measurableSet_toSet.prod R.2.measurableSet_toSet

theorem Rect.area_pos (R : Rect) : 0 < R.area := mul_pos R.1.length_pos R.2.length_pos

theorem Rect.volume_toSet (R : Rect) : volume R.toSet = ENNReal.ofReal R.area := by
  rw [Rect.toSet, Measure.volume_eq_prod, Measure.prod_prod, R.1.volume_toSet, R.2.volume_toSet,
    ← ENNReal.ofReal_mul R.1.length_pos.le, Rect.area]

theorem volume_inter_toSet_ne_top (V : Set (ℝ × ℝ)) (R : Rect) : volume (V ∩ R.toSet) ≠ ∞ :=
  ne_top_of_le_ne_top (R.volume_toSet ▸ ENNReal.ofReal_ne_top) (measure_mono inter_subset_right)

theorem density_nonneg (V : Set (ℝ × ℝ)) (R : Rect) : 0 ≤ density V R :=
  div_nonneg ENNReal.toReal_nonneg R.area_pos.le

theorem density_le_one (V : Set (ℝ × ℝ)) (R : Rect) : density V R ≤ 1 := by
  rw [density, div_le_one R.area_pos]
  have h : volume (V ∩ R.toSet) ≤ ENNReal.ofReal R.area :=
    R.volume_toSet ▸ measure_mono inter_subset_right
  calc (volume (V ∩ R.toSet)).toReal ≤ (ENNReal.ofReal R.area).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top h
    _ = R.area := ENNReal.toReal_ofReal R.area_pos.le

theorem density_mul_area (V : Set (ℝ × ℝ)) (R : Rect) :
    density V R * R.area = (volume (V ∩ R.toSet)).toReal :=
  div_mul_cancel₀ _ R.area_pos.ne'

/-- Splitting a rectangle in the first coordinate. -/
theorem toSet_split_fst (I J : DyadicInterval) :
    Rect.toSet (I, J) = Rect.toSet (I.left, J) ∪ Rect.toSet (I.right, J) := by
  simp only [Rect.toSet]
  rw [I.toSet_eq_union, Set.union_prod]

/-- Splitting a rectangle in the second coordinate. -/
theorem toSet_split_snd (I J : DyadicInterval) :
    Rect.toSet (I, J) = Rect.toSet (I, J.left) ∪ Rect.toSet (I, J.right) := by
  simp only [Rect.toSet]
  rw [J.toSet_eq_union, Set.prod_union]

theorem disjoint_split_fst (I J : DyadicInterval) :
    Disjoint (Rect.toSet (I.left, J)) (Rect.toSet (I.right, J)) :=
  Set.disjoint_prod.mpr (Or.inl I.disjoint_left_right)

theorem disjoint_split_snd (I J : DyadicInterval) :
    Disjoint (Rect.toSet (I, J.left)) (Rect.toSet (I, J.right)) :=
  Set.disjoint_prod.mpr (Or.inr J.disjoint_left_right)

/-- The density of a rectangle is the average of the densities of its two halves
in the first coordinate. -/
theorem density_split_fst {V : Set (ℝ × ℝ)} (hV : MeasurableSet V) (I J : DyadicInterval) :
    density V (I, J) = (density V (I.left, J) + density V (I.right, J)) / 2 := by
  have hvol : volume (V ∩ Rect.toSet (I, J)) =
      volume (V ∩ Rect.toSet (I.left, J)) + volume (V ∩ Rect.toSet (I.right, J)) := by
    rw [toSet_split_fst, Set.inter_union_distrib_left]
    exact measure_union ((disjoint_split_fst I J).mono inter_subset_right inter_subset_right)
      (hV.inter (Rect.measurableSet_toSet _))
  have hI := I.length_pos
  have hJ := J.length_pos
  simp only [density, hvol, ENNReal.toReal_add (volume_inter_toSet_ne_top _ _)
    (volume_inter_toSet_ne_top _ _), Rect.area, I.length_left, I.length_right]
  field_simp

/-- The density of a rectangle is the average of the densities of its two halves
in the second coordinate. -/
theorem density_split_snd {V : Set (ℝ × ℝ)} (hV : MeasurableSet V) (I J : DyadicInterval) :
    density V (I, J) = (density V (I, J.left) + density V (I, J.right)) / 2 := by
  have hvol : volume (V ∩ Rect.toSet (I, J)) =
      volume (V ∩ Rect.toSet (I, J.left)) + volume (V ∩ Rect.toSet (I, J.right)) := by
    rw [toSet_split_snd, Set.inter_union_distrib_left]
    exact measure_union ((disjoint_split_snd I J).mono inter_subset_right inter_subset_right)
      (hV.inter (Rect.measurableSet_toSet _))
  have hI := I.length_pos
  have hJ := J.length_pos
  simp only [density, hvol, ENNReal.toReal_add (volume_inter_toSet_ne_top _ _)
    (volume_inter_toSet_ne_top _ _), Rect.area, J.length_left, J.length_right]
  field_simp

/-! ### Orthonormality of Haar functions -/

theorem integral_haar_mul_haar (I J : DyadicInterval) :
    ∫ x, haar I x * haar J x = if I = J then 1 else 0 := by
  by_cases hIJ : I = J
  · subst hIJ
    simpa using integral_haar_mul_self I
  · simp only [hIJ, ↓reduceIte]
    rcases le_total I.scale J.scale with h | h
    · exact integral_haar_mul_haar_of_scale_le hIJ h
    · rw [show (fun x => haar I x * haar J x) = fun x => haar J x * haar I x from
        funext fun x => mul_comm _ _]
      exact integral_haar_mul_haar_of_scale_le (Ne.symm hIJ) h

theorem integral_haarR_mul_haarR (R R' : Rect) :
    ∫ p, haarR R p * haarR R' p = if R = R' then 1 else 0 := by
  have h : (fun p : ℝ × ℝ => haarR R p * haarR R' p) =
      fun p => (haar R.1 p.1 * haar R'.1 p.1) * (haar R.2 p.2 * haar R'.2 p.2) := by
    funext p
    simp only [haarR]
    ring
  rw [h, Measure.volume_eq_prod, integral_prod_mul (fun x => haar R.1 x * haar R'.1 x)
    (fun y => haar R.2 y * haar R'.2 y), integral_haar_mul_haar, integral_haar_mul_haar]
  by_cases h1 : R.1 = R'.1 <;> by_cases h2 : R.2 = R'.2 <;> simp [h1, h2, Prod.ext_iff]

/-- `h_R` in terms of the indicators of the four children of `R`. -/
theorem haarR_eq (I J : DyadicInterval) (p : ℝ × ℝ) :
    haarR (I, J) p = (Real.sqrt I.length)⁻¹ * (Real.sqrt J.length)⁻¹ *
      ((Rect.toSet (I.left, J.left)).indicator 1 p - (Rect.toSet (I.left, J.right)).indicator 1 p
        - (Rect.toSet (I.right, J.left)).indicator 1 p
        + (Rect.toSet (I.right, J.right)).indicator 1 p) := by
  obtain ⟨x, y⟩ := p
  simp only [haarR, haar, Rect.toSet, Set.indicator_prod_one]
  ring

theorem integrable_indicator_inter_rect {V : Set (ℝ × ℝ)} (hV : MeasurableSet V) (R : Rect) :
    Integrable ((V ∩ R.toSet).indicator (1 : ℝ × ℝ → ℝ)) :=
  (integrableOn_const (volume_inter_toSet_ne_top V R)).integrable_indicator
    (hV.inter R.measurableSet_toSet)

theorem integral_indicator_inter_rect {V : Set (ℝ × ℝ)} (hV : MeasurableSet V) (R : Rect) :
    ∫ p, (V ∩ R.toSet).indicator (1 : ℝ × ℝ → ℝ) p = density V R * R.area := by
  rw [integral_indicator_one (hV.inter R.measurableSet_toSet), measureReal_def, density_mul_area]

/-- `a_R = |R|^{1/2} t_R`. -/
theorem coeff_eq {V : Set (ℝ × ℝ)} (hV : MeasurableSet V) (_hfin : volume V ≠ ∞) (R : Rect) :
    coeff V R = Real.sqrt R.area *
      ((density V (R.1.left, R.2.left) - density V (R.1.left, R.2.right)
        - density V (R.1.right, R.2.left) + density V (R.1.right, R.2.right)) / 4) := by
  obtain ⟨I, J⟩ := R
  have hpt : ∀ p, V.indicator 1 p * haarR (I, J) p =
      (Real.sqrt I.length)⁻¹ * (Real.sqrt J.length)⁻¹ *
        ((V ∩ Rect.toSet (I.left, J.left)).indicator 1 p
          - (V ∩ Rect.toSet (I.left, J.right)).indicator 1 p
          - (V ∩ Rect.toSet (I.right, J.left)).indicator 1 p
          + (V ∩ Rect.toSet (I.right, J.right)).indicator 1 p) := by
    intro p
    rw [haarR_eq]
    simp only [Set.inter_indicator_one, Pi.mul_apply]
    ring
  have h1 := integrable_indicator_inter_rect hV (I.left, J.left)
  have h2 := integrable_indicator_inter_rect hV (I.left, J.right)
  have h3 := integrable_indicator_inter_rect hV (I.right, J.left)
  have h4 := integrable_indicator_inter_rect hV (I.right, J.right)
  have h12 : Integrable fun p => (V ∩ Rect.toSet (I.left, J.left)).indicator (1 : ℝ × ℝ → ℝ) p
      - (V ∩ Rect.toSet (I.left, J.right)).indicator 1 p := h1.sub h2
  have h123 : Integrable fun p => (V ∩ Rect.toSet (I.left, J.left)).indicator (1 : ℝ × ℝ → ℝ) p
      - (V ∩ Rect.toSet (I.left, J.right)).indicator 1 p
      - (V ∩ Rect.toSet (I.right, J.left)).indicator 1 p := h12.sub h3
  simp only [coeff]
  simp_rw [hpt]
  rw [integral_const_mul, integral_add h123 h4, integral_sub h12 h3,
    integral_sub h1 h2, integral_indicator_inter_rect hV, integral_indicator_inter_rect hV,
    integral_indicator_inter_rect hV, integral_indicator_inter_rect hV]
  have hI := I.length_pos
  have hJ := J.length_pos
  have hcI : (Real.sqrt I.length)⁻¹ = Real.sqrt I.length / I.length := by
    field_simp
    nlinarith [Real.sq_sqrt hI.le, Real.mul_self_sqrt hI.le]
  have hcJ : (Real.sqrt J.length)⁻¹ = Real.sqrt J.length / J.length := by
    field_simp
    nlinarith [Real.sq_sqrt hJ.le, Real.mul_self_sqrt hJ.le]
  simp only [Rect.area, I.length_left, I.length_right, J.length_left, J.length_right]
  rw [hcI, hcJ, Real.sqrt_mul hI.le]
  field_simp
  ring

/-! ### Bessel's inequality -/

theorem memLp_haarR (R : Rect) : MemLp (haarR R) 2 volume := by
  obtain ⟨I, J⟩ := R
  have hm : ∀ R' : Rect, MemLp ((R'.toSet).indicator (1 : ℝ × ℝ → ℝ)) 2 volume := fun R' =>
    memLp_indicator_const 2 R'.measurableSet_toSet (1 : ℝ) (Or.inr (R'.volume_toSet ▸ ENNReal.ofReal_ne_top))
  rw [show haarR (I, J) = fun p => (Real.sqrt I.length)⁻¹ * (Real.sqrt J.length)⁻¹ *
      ((Rect.toSet (I.left, J.left)).indicator 1 p - (Rect.toSet (I.left, J.right)).indicator 1 p
        - (Rect.toSet (I.right, J.left)).indicator 1 p
        + (Rect.toSet (I.right, J.right)).indicator 1 p) from funext (haarR_eq I J)]
  exact ((((hm _).sub (hm _)).sub (hm _)).add (hm _)).const_mul _

/-- The product Haar functions as elements of `L²(ℝ²)`. -/
def haarL2 (R : Rect) : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) := (memLp_haarR R).toLp (haarR R)

theorem orthonormal_haarL2 : Orthonormal ℝ haarL2 := by
  classical
  rw [orthonormal_iff_ite]
  intro R R'
  rw [MeasureTheory.L2.inner_def, ← integral_haarR_mul_haarR]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_haarR R).coeFn_toLp, (memLp_haarR R').coeFn_toLp] with p h1 h2
  simp only [haarL2] at *
  rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]

theorem memLp_indicator_V {V : Set (ℝ × ℝ)} (hV : MeasurableSet V) (hfin : volume V ≠ ∞) :
    MemLp (V.indicator (1 : ℝ × ℝ → ℝ)) 2 volume :=
  memLp_indicator_const 2 hV (1 : ℝ) (Or.inr hfin)

theorem inner_haarL2_indicator {V : Set (ℝ × ℝ)} (hV : MeasurableSet V) (hfin : volume V ≠ ∞)
    (R : Rect) : inner ℝ (haarL2 R) ((memLp_indicator_V hV hfin).toLp _) = coeff V R := by
  rw [MeasureTheory.L2.inner_def, coeff]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_haarR R).coeFn_toLp, (memLp_indicator_V hV hfin).coeFn_toLp] with p h1 h2
  simp only [haarL2] at *
  rw [h1, h2, RCLike.inner_apply, conj_trivial]

theorem norm_sq_indicator_V {V : Set (ℝ × ℝ)} (hV : MeasurableSet V) (hfin : volume V ≠ ∞) :
    ‖(memLp_indicator_V hV hfin).toLp (V.indicator (1 : ℝ × ℝ → ℝ))‖ ^ 2 = (volume V).toReal := by
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  have h : ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)),
      inner ℝ (((memLp_indicator_V hV hfin).toLp (V.indicator (1 : ℝ × ℝ → ℝ))) p)
        (((memLp_indicator_V hV hfin).toLp (V.indicator (1 : ℝ × ℝ → ℝ))) p) = V.indicator 1 p := by
    filter_upwards [(memLp_indicator_V hV hfin).coeFn_toLp] with p h1
    rw [h1, RCLike.inner_apply, conj_trivial]
    by_cases hp : p ∈ V <;> simp [hp]
  rw [integral_congr_ae h, integral_indicator_one hV, measureReal_def]

theorem summable_coeff_sq {V : Set (ℝ × ℝ)} (hV : MeasurableSet V) (hfin : volume V ≠ ∞) :
    Summable fun R => coeff V R ^ 2 := by
  have h := orthonormal_haarL2.inner_products_summable
    (x := (memLp_indicator_V hV hfin).toLp (V.indicator (1 : ℝ × ℝ → ℝ)))
  simpa [inner_haarL2_indicator hV hfin, Real.norm_eq_abs, sq_abs] using h

theorem tsum_coeff_sq_le {V : Set (ℝ × ℝ)} (hV : MeasurableSet V) (hfin : volume V ≠ ∞) :
    ∑' R, coeff V R ^ 2 ≤ (volume V).toReal := by
  have h := orthonormal_haarL2.tsum_inner_products_le
    (x := (memLp_indicator_V hV hfin).toLp (V.indicator (1 : ℝ × ℝ → ℝ)))
  rw [norm_sq_indicator_V hV hfin] at h
  simpa [inner_haarL2_indicator hV hfin, Real.norm_eq_abs, sq_abs] using h

/-- Bessel's inequality `∑ a_R² ≤ |V|`. -/
theorem bessel {V : Set (ℝ × ℝ)} (hV : MeasurableSet V) (hfin : volume V ≠ ∞) :
    ∑' R : Rect, ENNReal.ofReal (coeff V R ^ 2) ≤ volume V := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun R => sq_nonneg _) (summable_coeff_sq hV hfin),
    ← ENNReal.ofReal_toReal hfin]
  exact ENNReal.ofReal_le_ofReal (tsum_coeff_sq_le hV hfin)

/-- `∫_V (S 1_V)² = ∑_R a_R² q_R`. -/
theorem lintegral_sqFunSq_eq {V : Set (ℝ × ℝ)} (_hV : MeasurableSet V) (_hfin : volume V ≠ ∞) :
    ∫⁻ p in V, sqFunSq V p = ∑' R : Rect, ENNReal.ofReal (coeff V R ^ 2 * density V R) := by
  simp only [sqFunSq]
  rw [lintegral_tsum fun R =>
    ((measurable_one.indicator R.measurableSet_toSet).const_mul _).aemeasurable]
  congr 1
  funext R
  rw [lintegral_const_mul _ (measurable_one.indicator R.measurableSet_toSet),
    lintegral_indicator_one R.measurableSet_toSet, Measure.restrict_apply R.measurableSet_toSet,
    Set.inter_comm, ← ENNReal.ofReal_toReal (volume_inter_toSet_ne_top V R),
    ← density_mul_area, ← ENNReal.ofReal_mul (div_nonneg (sq_nonneg _) R.area_pos.le)]
  congr 1
  field_simp [R.area_pos.ne']

/-- `q_R` is the average of the four child densities. -/
theorem density_eq_avg4 {V : Set (ℝ × ℝ)} (hV : MeasurableSet V) (I J : DyadicInterval) :
    density V (I, J) = (density V (I.left, J.left) + density V (I.left, J.right)
      + density V (I.right, J.left) + density V (I.right, J.right)) / 4 := by
  rw [density_split_fst hV I J, density_split_snd hV I.left J, density_split_snd hV I.right J]
  ring

end SFBelow.TwoParameter
