import SFBelow.TwoParameter.Determinant
import SFBelow.TwoParameter.OneParameter
import SFBelow.TwoParameter.Trilinear

/-!
# Product sets and the best constant (paper, Section 5.5; blueprint, Chapter 7)

The trilinear identity (Lemma 5.12) is in `SFBelow.TwoParameter.Trilinear`.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

noncomputable section

namespace SFBelow.TwoParameter

/-- Corollary 5.13 (proved by the cubic telescope of `OneParameter`). -/
theorem one_param_identity {E : Set ℝ} (hE : MeasurableSet E) (hfin : volume E ≠ ∞) :
    volume E = 3 * ∫⁻ x in E, dyadicSqFunSq (E.indicator 1) x := by
  rw [OneParameter.lintegral_dyadicSqFunSq_eq_div_three hE hfin, ← ENNReal.ofReal_ofNat 3,
    ← ENNReal.ofReal_mul (by norm_num),
    show (3 : ℝ) * ((volume E).toReal / 3) = (volume E).toReal by ring, ENNReal.ofReal_toReal hfin]

/-- For a product set, the product Haar coefficients factor. -/
theorem coeff_prod (E F : Set ℝ) (I J : DyadicInterval) :
    coeff (E ×ˢ F) (I, J) = haarCoeff (E.indicator 1) I * haarCoeff (F.indicator 1) J := by
  have h : (fun p : ℝ × ℝ => (E ×ˢ F).indicator 1 p * haarR (I, J) p) =
      fun p => (E.indicator 1 p.1 * haar I p.1) * (F.indicator 1 p.2 * haar J p.2) := by
    funext p
    obtain ⟨x, y⟩ := p
    simp only [Set.indicator_prod_one, haarR]
    ring
  simp only [coeff]
  rw [h, Measure.volume_eq_prod, integral_prod_mul (fun x => E.indicator 1 x * haar I x)
    (fun y => F.indicator 1 y * haar J y)]
  rfl

/-- For a product set, the product square function factors. -/
theorem sqFunSq_prod (E F : Set ℝ) (x y : ℝ) :
    sqFunSq (E ×ˢ F) (x, y) = dyadicSqFunSq (E.indicator 1) x * dyadicSqFunSq (F.indicator 1) y := by
  simp only [sqFunSq, dyadicSqFunSq]
  rw [ENNReal.tsum_prod', ← ENNReal.tsum_mul_right]
  refine tsum_congr fun I => ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun J => ?_
  rw [coeff_prod]
  simp only [Rect.toSet, Rect.area, Set.indicator_prod_one]
  have hI := I.length_pos
  have hJ := J.length_pos
  rw [show (haarCoeff (E.indicator 1) I * haarCoeff (F.indicator 1) J) ^ 2 / (I.length * J.length)
      = (haarCoeff (E.indicator 1) I ^ 2 / I.length) * (haarCoeff (F.indicator 1) J ^ 2 / J.length)
      by field_simp,
    ENNReal.ofReal_mul (div_nonneg (sq_nonneg _) hI.le)]
  ring

theorem measurable_dyadicSqFunSq (f : ℝ → ℝ) : Measurable (dyadicSqFunSq f) :=
  Measurable.tsum fun I => (measurable_one.indicator I.measurableSet_toSet).const_mul _

/-- Proposition 5.15: product sets give exactly `1/9`. -/
theorem product_sets {E F : Set ℝ} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (hEf : volume E ≠ ∞) (hFf : volume F ≠ ∞) :
    ∫⁻ p in E ×ˢ F, sqFunSq (E ×ˢ F) p = volume (E ×ˢ F) / 9 := by
  calc ∫⁻ p in E ×ˢ F, sqFunSq (E ×ˢ F) p
      = ∫⁻ p, dyadicSqFunSq (E.indicator 1) p.1 * dyadicSqFunSq (F.indicator 1) p.2
          ∂((volume.restrict E).prod (volume.restrict F)) := by
        rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
        exact lintegral_congr fun p => by simpa using sqFunSq_prod E F p.1 p.2
    _ = (∫⁻ x in E, dyadicSqFunSq (E.indicator 1) x) * ∫⁻ y in F, dyadicSqFunSq (F.indicator 1) y :=
        lintegral_prod_mul (measurable_dyadicSqFunSq _).aemeasurable
          (measurable_dyadicSqFunSq _).aemeasurable
    _ = ENNReal.ofReal ((volume E).toReal / 3) * ENNReal.ofReal ((volume F).toReal / 3) := by
        rw [OneParameter.lintegral_dyadicSqFunSq_eq_div_three hE hEf,
          OneParameter.lintegral_dyadicSqFunSq_eq_div_three hF hFf]
    _ = volume (E ×ˢ F) / 9 := by
        rw [← ENNReal.ofReal_mul (by positivity),
          show (volume E).toReal / 3 * ((volume F).toReal / 3) =
            (volume E).toReal * (volume F).toReal / 9 by ring,
          ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_mul ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal hEf, ENNReal.ofReal_toReal hFf, ENNReal.ofReal_ofNat,
          Measure.volume_eq_prod, Measure.prod_prod]

/-- `G_J(x) = ∫ 1_V(x,y) h_J(y) dy`. -/
def sliceCoeff (V : Set (ℝ × ℝ)) (J : DyadicInterval) (x : ℝ) : ℝ :=
  ∫ y, V.indicator 1 (x, y) * haar J y

/-- `m_J(x) = |{y ∈ J : (x,y) ∈ V}| / |J|`. -/
def sliceDensity (V : Set (ℝ × ℝ)) (J : DyadicInterval) (x : ℝ) : ℝ :=
  (volume ({y | (x, y) ∈ V} ∩ J.toSet)).toReal / J.length

/-- The density of a vertical slice of `V` in `I` is measurable in the slice variable. -/
theorem measurable_density_slice {V : Set (ℝ × ℝ)} (hV : MeasurableSet V) (I : DyadicInterval) :
    Measurable fun x => DyadicInterval.density (Prod.mk x ⁻¹' V) I := by
  have h : ∀ x, Prod.mk x ⁻¹' V ∩ I.toSet = Prod.mk x ⁻¹' (V ∩ univ ×ˢ I.toSet) := fun x => by
    ext y
    simp
  unfold DyadicInterval.density
  simp_rw [h]
  exact ((measurable_measure_prodMk_left
    (hV.inter (MeasurableSet.univ.prod I.measurableSet_toSet))).ennreal_toReal).div_const _

theorem sliceCoeff_sq_mul_sliceDensity (V : Set (ℝ × ℝ)) (J : DyadicInterval) (x : ℝ) :
    sliceCoeff V J x ^ 2 * sliceDensity V J x = OneParameter.bq (Prod.mk x ⁻¹' V) J := rfl

theorem measurable_bq_slice {V : Set (ℝ × ℝ)} (hV : MeasurableSet V) (J : DyadicInterval) :
    Measurable fun x => OneParameter.bq (Prod.mk x ⁻¹' V) J := by
  have h : (fun x => OneParameter.bq (Prod.mk x ⁻¹' V) J) = fun x =>
      (Real.sqrt J.length * (DyadicInterval.density (Prod.mk x ⁻¹' V) J.left -
        DyadicInterval.density (Prod.mk x ⁻¹' V) J.right) / 2) ^ 2 *
        DyadicInterval.density (Prod.mk x ⁻¹' V) J := by
    funext x
    rw [OneParameter.bq, haarCoeff_indicator (measurable_prodMk_left hV)]
  rw [h]
  exact ((((measurable_density_slice hV J.left).sub (measurable_density_slice hV J.right)).const_mul
    _).div_const _).pow_const _ |>.mul (measurable_density_slice hV J)

/-- Proposition 5.16(a): slice the set and apply the one-parameter identity on each slice. -/
theorem paraproduct_a {V : Set (ℝ × ℝ)} (hV : MeasurableSet V) (hfin : volume V ≠ ∞) :
    ∑' J : DyadicInterval, ENNReal.ofReal (∫ x, sliceCoeff V J x ^ 2 * sliceDensity V J x) =
      volume V / 3 := by
  have hmeasV : Measurable fun x : ℝ => volume (Prod.mk x ⁻¹' V) :=
    measurable_measure_prodMk_left hV
  have hvol : ∫⁻ x, volume (Prod.mk x ⁻¹' V) = volume V := by
    rw [Measure.volume_eq_prod, Measure.prod_apply hV]
  have hae : ∀ᵐ x, volume (Prod.mk x ⁻¹' V) < ∞ :=
    ae_lt_top hmeasV (by rw [hvol]; exact hfin)
  have hslice : ∀ x, volume (Prod.mk x ⁻¹' V) < ∞ →
      ∑' J : DyadicInterval, ENNReal.ofReal (OneParameter.bq (Prod.mk x ⁻¹' V) J) =
        volume (Prod.mk x ⁻¹' V) / 3 := fun x hx => by
    have h := OneParameter.lintegral_dyadicSqFunSq_eq_div_three (measurable_prodMk_left hV) hx.ne
    rw [OneParameter.lintegral_dyadicSqFunSq_indicator] at h
    change ∑' J : DyadicInterval, ENNReal.ofReal (OneParameter.bq (Prod.mk x ⁻¹' V) J) = _ at h
    rw [h, ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_toReal hx.ne,
      ENNReal.ofReal_ofNat]
  have htot : ∑' J : DyadicInterval, ∫⁻ x, ENNReal.ofReal (OneParameter.bq (Prod.mk x ⁻¹' V) J) =
      volume V / 3 := by
    rw [← lintegral_tsum fun J => (measurable_bq_slice hV J).ennreal_ofReal.aemeasurable,
      lintegral_congr_ae (hae.mono hslice)]
    simp_rw [div_eq_mul_inv]
    rw [lintegral_mul_const _ hmeasV, hvol]
  have hne : ∀ J : DyadicInterval,
      ∫⁻ x, ENNReal.ofReal (OneParameter.bq (Prod.mk x ⁻¹' V) J) ≠ ∞ := fun J =>
    ne_top_of_le_ne_top (htot ▸ ENNReal.div_ne_top hfin (by norm_num))
      (ENNReal.le_tsum (f := fun J : DyadicInterval =>
        ∫⁻ x, ENNReal.ofReal (OneParameter.bq (Prod.mk x ⁻¹' V) J)) J)
  have hterm : ∀ J : DyadicInterval,
      ENNReal.ofReal (∫ x, sliceCoeff V J x ^ 2 * sliceDensity V J x) =
        ∫⁻ x, ENNReal.ofReal (OneParameter.bq (Prod.mk x ⁻¹' V) J) := fun J => by
    simp_rw [sliceCoeff_sq_mul_sliceDensity]
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => OneParameter.bq_nonneg _ _)
      (measurable_bq_slice hV J).aestronglyMeasurable, ENNReal.ofReal_toReal (hne J)]
  rw [tsum_congr hterm, htot]

/-- The best constant `c_*`. -/
def bestConstant : ℝ≥0∞ :=
  ⨅ (V : Set (ℝ × ℝ)) (_ : MeasurableSet V) (_ : volume V ≠ 0) (_ : volume V ≠ ∞),
    (∫⁻ p in V, sqFunSq V p) / volume V

/-- The lower bound `64/2025 ≤ c_*`, from Theorem 5.1. -/
theorem bestConstant_ge : ENNReal.ofReal (64 / 2025) ≤ bestConstant := by
  refine le_iInf fun V => le_iInf fun hV => le_iInf fun h0 => le_iInf fun hfin => ?_
  rw [ENNReal.le_div_iff_mul_le (Or.inl h0) (Or.inl hfin)]
  exact lower_bound hV hfin

theorem volume_example :
    volume ((Ico (3 : ℝ) 7 ×ˢ Ico (0 : ℝ) 2) ∪ (Ico (4 : ℝ) 6 ×ˢ Ico (3 : ℝ) 5)) = 12 := by
  have hdisj : Disjoint (Ico (3 : ℝ) 7 ×ˢ Ico (0 : ℝ) 2) (Ico (4 : ℝ) 6 ×ˢ Ico (3 : ℝ) 5) :=
    Set.disjoint_prod.mpr (Or.inr (Set.disjoint_left.mpr fun y hy1 hy2 => by
      simp only [mem_Ico] at hy1 hy2
      linarith [hy1.2, hy2.1]))
  rw [measure_union hdisj (measurableSet_Ico.prod measurableSet_Ico), Measure.volume_eq_prod,
    Measure.prod_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Ico, Real.volume_Ico,
    Real.volume_Ico]
  norm_num

/-! ### Example 5.19 -/

/-- The `2 × 2` minor `d(A₁, I_l) d(A₂, I_r) - d(A₂, I_l) d(A₁, I_r)`. -/
def minor (A₁ A₂ : Set ℝ) (I : DyadicInterval) : ℝ :=
  DyadicInterval.density A₁ I.left * DyadicInterval.density A₂ I.right -
    DyadicInterval.density A₂ I.left * DyadicInterval.density A₁ I.right

/-- For `V = A₁ × B₁ ∪ A₂ × B₂` with `B₁ ∩ B₂ = ∅`, densities factor through the sides. -/
theorem density_union_prod {A₁ B₁ A₂ B₂ : Set ℝ} (hA₂ : MeasurableSet A₂)
    (hB₂ : MeasurableSet B₂) (hB : Disjoint B₁ B₂) (I J : DyadicInterval) :
    density (A₁ ×ˢ B₁ ∪ A₂ ×ˢ B₂) (I, J) =
      DyadicInterval.density A₁ I * DyadicInterval.density B₁ J +
        DyadicInterval.density A₂ I * DyadicInterval.density B₂ J := by
  have hset : (A₁ ×ˢ B₁ ∪ A₂ ×ˢ B₂) ∩ Rect.toSet (I, J) =
      (A₁ ∩ I.toSet) ×ˢ (B₁ ∩ J.toSet) ∪ (A₂ ∩ I.toSet) ×ˢ (B₂ ∩ J.toSet) := by
    simp only [Rect.toSet, Set.union_inter_distrib_right, Set.prod_inter_prod]
  have hdisj : Disjoint ((A₁ ∩ I.toSet) ×ˢ (B₁ ∩ J.toSet)) ((A₂ ∩ I.toSet) ×ˢ (B₂ ∩ J.toSet)) :=
    Set.disjoint_prod.mpr (Or.inr (hB.mono inter_subset_left inter_subset_left))
  have hm : MeasurableSet ((A₂ ∩ I.toSet) ×ˢ (B₂ ∩ J.toSet)) :=
    (hA₂.inter I.measurableSet_toSet).prod (hB₂.inter J.measurableSet_toSet)
  have hI := I.length_pos.ne'
  have hJ := J.length_pos.ne'
  rw [density, hset, measure_union hdisj hm, Measure.volume_eq_prod, Measure.prod_prod,
    Measure.prod_prod, ENNReal.toReal_add
      (ENNReal.mul_ne_top (DyadicInterval.volume_inter_toSet_ne_top _ _)
        (DyadicInterval.volume_inter_toSet_ne_top _ _))
      (ENNReal.mul_ne_top (DyadicInterval.volume_inter_toSet_ne_top _ _)
        (DyadicInterval.volume_inter_toSet_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul]
  simp only [DyadicInterval.density, Rect.area]
  field_simp

/-- For two products, `det_{I×J}` is the product of the two side minors. -/
theorem det_union_prod {A₁ B₁ A₂ B₂ : Set ℝ} (hA₂ : MeasurableSet A₂) (hB₂ : MeasurableSet B₂)
    (hB : Disjoint B₁ B₂) (I J : DyadicInterval) :
    det (A₁ ×ˢ B₁ ∪ A₂ ×ˢ B₂) (I, J) = minor A₁ A₂ I * minor B₁ B₂ J := by
  simp only [det, density_union_prod hA₂ hB₂ hB, minor]
  ring

theorem minor_eq_zero_of_left {A₁ A₂ : Set ℝ} {I : DyadicInterval}
    (h₁ : Disjoint A₁ I.left.toSet) (h₂ : Disjoint A₂ I.left.toSet) : minor A₁ A₂ I = 0 := by
  rw [minor, DyadicInterval.density_eq_zero_of_disjoint h₁,
    DyadicInterval.density_eq_zero_of_disjoint h₂]
  ring

theorem minor_eq_zero_of_right {A₁ A₂ : Set ℝ} {I : DyadicInterval}
    (h₁ : Disjoint A₁ I.right.toSet) (h₂ : Disjoint A₂ I.right.toSet) : minor A₁ A₂ I = 0 := by
  rw [minor, DyadicInterval.density_eq_zero_of_disjoint h₁,
    DyadicInterval.density_eq_zero_of_disjoint h₂]
  ring

theorem minor_eq_zero_of_eq {A₁ A₂ : Set ℝ} {I : DyadicInterval}
    (h₁ : DyadicInterval.density A₁ I.left = DyadicInterval.density A₁ I.right)
    (h₂ : DyadicInterval.density A₂ I.left = DyadicInterval.density A₂ I.right) :
    minor A₁ A₂ I = 0 := by
  rw [minor, h₁, h₂]
  ring

theorem density_children_eq_of_int (a b : ℤ) {I : DyadicInterval} (hI : I.scale ≤ 0) :
    DyadicInterval.density (Ico (a : ℝ) b) I.left =
      DyadicInterval.density (Ico (a : ℝ) b) I.right := by
  rcases DyadicInterval.subset_or_disjoint_Ico_int hI a b with h | h
  · rw [DyadicInterval.density_eq_one_of_subset (I.left_subset.trans h),
      DyadicInterval.density_eq_one_of_subset (I.right_subset.trans h)]
  · rw [DyadicInterval.density_eq_zero_of_disjoint (h.mono_right I.left_subset),
      DyadicInterval.density_eq_zero_of_disjoint (h.mono_right I.right_subset)]

/-- In Example 5.19 the `x`-minor vanishes except on `[4,8)` and `[0,8)`. -/
theorem minor_x_eq_zero {I : DyadicInterval} (h₁ : I ≠ ⟨2, 1⟩) (h₂ : I ≠ ⟨3, 0⟩) :
    minor (Ico 3 7) (Ico 4 6) I = 0 := by
  rcases le_or_gt I.scale 0 with hs | hs
  · have e₁ := density_children_eq_of_int 3 7 hs
    have e₂ := density_children_eq_of_int 4 6 hs
    push_cast at e₁ e₂
    exact minor_eq_zero_of_eq e₁ e₂
  by_cases hlo : (I.right.pos : ℝ) * I.right.length ≤ 3
  · exact minor_eq_zero_of_left (DyadicInterval.disjoint_left_of_mid_le hlo)
      (DyadicInterval.disjoint_left_of_mid_le (by linarith))
  by_cases hhi : 7 ≤ (I.right.pos : ℝ) * I.right.length
  · exact minor_eq_zero_of_right (DyadicInterval.disjoint_right_of_le_mid hhi)
      (DyadicInterval.disjoint_right_of_le_mid (by linarith))
  rw [not_le] at hlo hhi
  obtain ⟨e, hse, hl, hh⟩ := DyadicInterval.mid_cases (lo := 3) (hi := 7) hs
    (by exact_mod_cast hlo) (by exact_mod_cast hhi)
  obtain ⟨s, p⟩ := I
  simp only at hse hl hh
  rcases Nat.lt_or_ge e 3 with he | he
  · interval_cases e
    · norm_num at hse hl hh
      obtain rfl : p = 2 := by omega
      subst hse
      norm_num [minor, DyadicInterval.density_Ico, DyadicInterval.left, DyadicInterval.right,
        DyadicInterval.length, max_def, min_def]
    · norm_num at hse hl hh
      obtain rfl : p = 1 := by omega
      subst hse
      exact absurd rfl h₁
    · norm_num at hse hl hh
      obtain rfl : p = 0 := by omega
      subst hse
      exact absurd rfl h₂
  · obtain ⟨f, rfl⟩ := Nat.exists_eq_add_of_le he
    have h8 : (2 * p + 1) * (2 : ℤ) ^ (3 + f) = 8 * ((2 * p + 1) * 2 ^ f) := by
      rw [pow_add]
      ring
    rw [h8] at hl hh
    omega

/-- In Example 5.19 the `y`-minor vanishes except on `[0,4)` and `[0,8)`. -/
theorem minor_y_eq_zero {J : DyadicInterval} (h₁ : J ≠ ⟨2, 0⟩) (h₂ : J ≠ ⟨3, 0⟩) :
    minor (Ico 0 2) (Ico 3 5) J = 0 := by
  rcases le_or_gt J.scale 0 with hs | hs
  · have e₁ := density_children_eq_of_int 0 2 hs
    have e₂ := density_children_eq_of_int 3 5 hs
    push_cast at e₁ e₂
    exact minor_eq_zero_of_eq e₁ e₂
  by_cases hlo : (J.right.pos : ℝ) * J.right.length ≤ 0
  · exact minor_eq_zero_of_left (DyadicInterval.disjoint_left_of_mid_le hlo)
      (DyadicInterval.disjoint_left_of_mid_le (by linarith))
  by_cases hhi : 5 ≤ (J.right.pos : ℝ) * J.right.length
  · exact minor_eq_zero_of_right (DyadicInterval.disjoint_right_of_le_mid (by linarith))
      (DyadicInterval.disjoint_right_of_le_mid hhi)
  rw [not_le] at hlo hhi
  obtain ⟨e, hse, hl, hh⟩ := DyadicInterval.mid_cases (lo := 0) (hi := 5) hs
    (by exact_mod_cast hlo) (by exact_mod_cast hhi)
  obtain ⟨s, p⟩ := J
  simp only at hse hl hh
  rcases Nat.lt_or_ge e 3 with he | he
  · interval_cases e
    · norm_num at hse hl hh
      subst hse
      obtain rfl | rfl : p = 0 ∨ p = 1 := by omega
      · norm_num [minor, DyadicInterval.density_Ico, DyadicInterval.left, DyadicInterval.right,
          DyadicInterval.length, max_def, min_def]
      · norm_num [minor, DyadicInterval.density_Ico, DyadicInterval.left, DyadicInterval.right,
          DyadicInterval.length, max_def, min_def]
    · norm_num at hse hl hh
      obtain rfl : p = 0 := by omega
      subst hse
      exact absurd rfl h₁
    · norm_num at hse hl hh
      obtain rfl : p = 0 := by omega
      subst hse
      exact absurd rfl h₂
  · obtain ⟨f, rfl⟩ := Nat.exists_eq_add_of_le he
    have h8 : (2 * p + 1) * (2 : ℤ) ^ (3 + f) = 8 * ((2 * p + 1) * 2 ^ f) := by
      rw [pow_add]
      ring
    rw [h8] at hl hh
    omega

/-- The set of Example 5.19. -/
def exampleSet : Set (ℝ × ℝ) := (Ico (3 : ℝ) 7 ×ˢ Ico (0 : ℝ) 2) ∪ (Ico (4 : ℝ) 6 ×ˢ Ico (3 : ℝ) 5)

/-- The four rectangles carrying a nonzero determinant term in Example 5.19. -/
def exampleRects : Finset Rect :=
  {(⟨2, 1⟩, ⟨2, 0⟩), (⟨2, 1⟩, ⟨3, 0⟩), (⟨3, 0⟩, ⟨2, 0⟩), (⟨3, 0⟩, ⟨3, 0⟩)}

theorem disjoint_example_y : Disjoint (Ico (0 : ℝ) 2) (Ico (3 : ℝ) 5) :=
  Set.disjoint_left.mpr fun y hy1 hy2 => by
    simp only [mem_Ico] at hy1 hy2
    linarith [hy1.2, hy2.1]

theorem example_det_support :
    ∀ R ∉ exampleRects, tR exampleSet R * det exampleSet R = 0 := by
  rintro ⟨I, J⟩ hR
  rw [exampleSet, det_union_prod measurableSet_Ico measurableSet_Ico disjoint_example_y]
  by_cases hI : I = ⟨2, 1⟩ ∨ I = ⟨3, 0⟩
  · by_cases hJ : J = ⟨2, 0⟩ ∨ J = ⟨3, 0⟩
    · exfalso
      apply hR
      rcases hI with rfl | rfl <;> rcases hJ with rfl | rfl <;> simp [exampleRects]
    · rw [not_or] at hJ
      rw [minor_y_eq_zero hJ.1 hJ.2, mul_zero, mul_zero]
  · rw [not_or] at hI
    rw [minor_x_eq_zero hI.1 hI.2, zero_mul, mul_zero]

theorem example_det_sum :
    ∑ R ∈ exampleRects, R.area * tR exampleSet R * det exampleSet R = -5 / 16 := by
  rw [exampleRects, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    Finset.sum_insert (by simp), Finset.sum_singleton]
  simp only [exampleSet, tR,
    det_union_prod measurableSet_Ico measurableSet_Ico disjoint_example_y,
    density_union_prod measurableSet_Ico measurableSet_Ico disjoint_example_y, minor, Rect.area]
  norm_num [DyadicInterval.density_Ico, DyadicInterval.left, DyadicInterval.right,
    DyadicInterval.length, max_def, min_def]

/-- Example 5.19: `∫_V (S 1_V)² = 41/32` for `V = [3,7) × [0,2) ∪ [4,6) × [3,5)`.  By the
determinant formula, `41/32 = 12/9 + (1/6)(-5/16)`. -/
theorem example_below :
    ∫⁻ p in (Ico (3 : ℝ) 7 ×ˢ Ico (0 : ℝ) 2) ∪ (Ico (4 : ℝ) 6 ×ˢ Ico (3 : ℝ) 5),
      sqFunSq ((Ico (3 : ℝ) 7 ×ˢ Ico (0 : ℝ) 2) ∪ (Ico (4 : ℝ) 6 ×ˢ Ico (3 : ℝ) 5)) p = 41 / 32 := by
  change ∫⁻ p in exampleSet, sqFunSq exampleSet p = 41 / 32
  have hV : MeasurableSet exampleSet :=
    (measurableSet_Ico.prod measurableSet_Ico).union (measurableSet_Ico.prod measurableSet_Ico)
  have hvol : volume exampleSet = 12 := volume_example
  have hfin : volume exampleSet ≠ ∞ := by
    rw [hvol]
    norm_num
  rw [lintegral_sqFunSq_of_det_finite hV hfin exampleRects example_det_support, example_det_sum,
    hvol, show ((12 : ℝ≥0∞).toReal / 9 + 1 / 6 * (-5 / 16) : ℝ) = 41 / 32 by norm_num,
    ENNReal.ofReal_div_of_pos (by norm_num)]
  norm_num

/-- The upper bound `c_* ≤ 41/384`, from Example 5.19. -/
theorem bestConstant_le : bestConstant ≤ ENNReal.ofReal (41 / 384) := by
  have hV : MeasurableSet ((Ico (3 : ℝ) 7 ×ˢ Ico (0 : ℝ) 2) ∪ (Ico (4 : ℝ) 6 ×ˢ Ico (3 : ℝ) 5)) :=
    (measurableSet_Ico.prod measurableSet_Ico).union (measurableSet_Ico.prod measurableSet_Ico)
  have h0 : volume ((Ico (3 : ℝ) 7 ×ˢ Ico (0 : ℝ) 2) ∪ (Ico (4 : ℝ) 6 ×ˢ Ico (3 : ℝ) 5)) ≠ 0 := by
    rw [volume_example]
    norm_num
  have hfin : volume ((Ico (3 : ℝ) 7 ×ˢ Ico (0 : ℝ) 2) ∪ (Ico (4 : ℝ) 6 ×ˢ Ico (3 : ℝ) 5)) ≠ ∞ := by
    rw [volume_example]
    norm_num
  unfold bestConstant
  refine iInf_le_of_le _ (iInf_le_of_le hV (iInf_le_of_le h0 (iInf_le_of_le hfin (le_of_eq ?_))))
  rw [example_below, volume_example, show (41 / 384 : ℝ) = 41 / 32 / 12 by norm_num,
    ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_div_of_pos (by norm_num)]
  norm_num

theorem bestConstant_bounds :
    ENNReal.ofReal (64 / 2025) ≤ bestConstant ∧ bestConstant ≤ ENNReal.ofReal (41 / 384) :=
  ⟨bestConstant_ge, bestConstant_le⟩

end SFBelow.TwoParameter
