import SFBelow.Martingale

/-!
# The weighted dyadic lower bound (paper, Section 3; blueprint, Chapter 4)
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

noncomputable section

namespace SFBelow

def haar (I : DyadicInterval) (x : ℝ) : ℝ :=
  (Real.sqrt I.length)⁻¹ * (I.left.toSet.indicator 1 x - I.right.toSet.indicator 1 x)

def haarCoeff (f : ℝ → ℝ) (I : DyadicInterval) : ℝ := ∫ x, f x * haar I x

/-- `(S_d f)²`, valued in `[0, ∞]`. -/
def dyadicSqFunSq (f : ℝ → ℝ) (x : ℝ) : ℝ≥0∞ :=
  ∑' I : DyadicInterval, ENNReal.ofReal (haarCoeff f I ^ 2 / I.length) * I.toSet.indicator 1 x

/-! ### Values and integrals of Haar functions -/

theorem haar_of_mem_left {I : DyadicInterval} {x : ℝ} (hx : x ∈ I.left.toSet) :
    haar I x = (Real.sqrt I.length)⁻¹ := by
  have hx' : x ∉ I.right.toSet := Set.disjoint_left.mp I.disjoint_left_right hx
  simp [haar, hx, hx']

theorem haar_of_mem_right {I : DyadicInterval} {x : ℝ} (hx : x ∈ I.right.toSet) :
    haar I x = -(Real.sqrt I.length)⁻¹ := by
  have hx' : x ∉ I.left.toSet := fun h => Set.disjoint_left.mp I.disjoint_left_right h hx
  simp [haar, hx, hx']

theorem haar_of_notMem {I : DyadicInterval} {x : ℝ} (hx : x ∉ I.toSet) : haar I x = 0 := by
  have h1 : x ∉ I.left.toSet := fun h => hx (I.left_subset h)
  have h2 : x ∉ I.right.toSet := fun h => hx (I.right_subset h)
  simp [haar, h1, h2]

theorem haar_mul_self (I : DyadicInterval) (x : ℝ) :
    haar I x * haar I x = (I.length)⁻¹ * I.toSet.indicator 1 x := by
  have hsq : Real.sqrt I.length * Real.sqrt I.length = I.length := Real.mul_self_sqrt I.length_pos.le
  by_cases hl : x ∈ I.left.toSet
  · rw [haar_of_mem_left hl, Set.indicator_of_mem (I.left_subset hl), Pi.one_apply, mul_one,
      ← mul_inv, hsq]
  · by_cases hr : x ∈ I.right.toSet
    · rw [haar_of_mem_right hr, Set.indicator_of_mem (I.right_subset hr), Pi.one_apply, mul_one,
        neg_mul_neg, ← mul_inv, hsq]
    · have hx : x ∉ I.toSet := by
        rw [I.toSet_eq_union]
        exact fun h => h.elim hl hr
      rw [haar_of_notMem hx, Set.indicator_of_notMem hx, mul_zero, mul_zero]

theorem integrable_indicator_one {s : Set ℝ} (hs : MeasurableSet s) (hfin : volume s ≠ ∞) :
    Integrable (s.indicator (1 : ℝ → ℝ)) :=
  (integrableOn_const hfin).integrable_indicator hs

theorem integral_indicator_toSet (I : DyadicInterval) :
    ∫ x, I.toSet.indicator (1 : ℝ → ℝ) x = I.length := by
  rw [integral_indicator_one I.measurableSet_toSet, measureReal_def, I.volume_toSet,
    ENNReal.toReal_ofReal I.length_pos.le]

theorem integral_haar (I : DyadicInterval) : ∫ x, haar I x = 0 := by
  have hl := integrable_indicator_one I.left.measurableSet_toSet
    (I.left.volume_toSet ▸ ENNReal.ofReal_ne_top)
  have hr := integrable_indicator_one I.right.measurableSet_toSet
    (I.right.volume_toSet ▸ ENNReal.ofReal_ne_top)
  simp only [haar]
  rw [integral_const_mul, integral_sub hl hr, integral_indicator_toSet, integral_indicator_toSet,
    I.length_left, I.length_right, sub_self, mul_zero]

theorem integral_haar_mul_self (I : DyadicInterval) : ∫ x, haar I x * haar I x = 1 := by
  simp_rw [haar_mul_self]
  rw [integral_const_mul, integral_indicator_toSet, inv_mul_cancel₀ I.length_pos.ne']

/-- Haar functions of different dyadic intervals are orthogonal. -/
theorem integral_haar_mul_haar_of_scale_le {I J : DyadicInterval} (hne : I ≠ J)
    (h : I.scale ≤ J.scale) : ∫ x, haar I x * haar J x = 0 := by
  rcases DyadicInterval.disjoint_or_subset I J h with hd | hsub
  · -- disjoint supports
    have hzero : (fun x => haar I x * haar J x) = fun _ => 0 := by
      funext x
      by_cases hx : x ∈ I.toSet
      · rw [haar_of_notMem (Set.disjoint_left.mp hd hx), mul_zero]
      · rw [haar_of_notMem hx, zero_mul]
    rw [hzero, integral_zero]
  · -- `I` lies in a half of `J`, where `h_J` is constant
    have hlt : I.scale < J.scale :=
      lt_of_le_of_ne h fun heq => hne (DyadicInterval.eq_of_subset_of_scale_eq heq hsub)
    rcases DyadicInterval.subset_left_or_right hsub hlt with hl | hr
    · have hc : (fun x => haar I x * haar J x) = fun x => (Real.sqrt J.length)⁻¹ * haar I x := by
        funext x
        by_cases hx : x ∈ I.toSet
        · rw [haar_of_mem_left (hl hx), mul_comm]
        · rw [haar_of_notMem hx, zero_mul, mul_zero]
      rw [hc, integral_const_mul, integral_haar, mul_zero]
    · have hc : (fun x => haar I x * haar J x) = fun x => -(Real.sqrt J.length)⁻¹ * haar I x := by
        funext x
        by_cases hx : x ∈ I.toSet
        · rw [haar_of_mem_right (hr hx), mul_comm]
        · rw [haar_of_notMem hx, zero_mul, mul_zero]
      rw [hc, integral_const_mul, integral_haar, mul_zero]

theorem haarCoeff_indicator {V : Set ℝ} (hV : MeasurableSet V)
    (I : DyadicInterval) :
    haarCoeff (V.indicator 1) I =
      Real.sqrt I.length * (DyadicInterval.density V I.left - DyadicInterval.density V I.right) / 2 := by
  have hpt : ∀ x, V.indicator 1 x * haar I x = (Real.sqrt I.length)⁻¹ *
      ((V ∩ I.left.toSet).indicator 1 x - (V ∩ I.right.toSet).indicator 1 x) := by
    intro x
    simp only [haar, Set.inter_indicator_one, Pi.mul_apply]
    ring
  have hl := integrable_indicator_one (hV.inter I.left.measurableSet_toSet)
    (DyadicInterval.volume_inter_toSet_ne_top V I.left)
  have hr := integrable_indicator_one (hV.inter I.right.measurableSet_toSet)
    (DyadicInterval.volume_inter_toSet_ne_top V I.right)
  simp only [haarCoeff]
  simp_rw [hpt]
  rw [integral_const_mul, integral_sub hl hr,
    integral_indicator_one (hV.inter I.left.measurableSet_toSet),
    integral_indicator_one (hV.inter I.right.measurableSet_toSet), measureReal_def,
    measureReal_def, ← DyadicInterval.density_mul_length, ← DyadicInterval.density_mul_length,
    I.length_left, I.length_right]
  have h := I.length_pos
  have hc : (Real.sqrt I.length)⁻¹ = Real.sqrt I.length / I.length := by
    field_simp
    nlinarith [Real.sq_sqrt h.le, Real.mul_self_sqrt h.le]
  rw [hc]
  field_simp

/-! ### The local square function -/

/-- `d_k² = |⟨1_V, h_J⟩|² / |J|` on the atom `J` of scale `I.scale - k` containing `x`. -/
theorem local_d_sq_eq (I : DyadicInterval) {V : Set ℝ} (hV : MeasurableSet V)
    (_hfin : volume V ≠ ∞) (k : ℕ) :
    ∀ᵐ x ∂(localMeasure I), Martingale.d (localMeasure I) (localFiltration I) V k x ^ 2 =
      haarCoeff (V.indicator 1) (DyadicInterval.containing (I.scale - k) x) ^ 2 /
        (DyadicInterval.containing (I.scale - k) x).length := by
  filter_upwards [local_f_eq I hV (k + 1), local_f_eq I hV k] with x h1 h0
  obtain ⟨J, hJ⟩ : ∃ J, J = DyadicInterval.containing (I.scale - k) x := ⟨_, rfl⟩
  have hxJ : x ∈ J.toSet := hJ ▸ DyadicInterval.mem_containing _ x
  have hJs : J.scale = I.scale - k := by rw [hJ]; rfl
  have e1 : I.scale - ((k + 1 : ℕ) : ℤ) = J.scale - 1 := by
    rw [hJs]
    push_cast
    ring
  simp only [Martingale.d]
  rw [h1, h0, e1, ← hJ, haarCoeff_indicator hV, DyadicInterval.density_eq_avg_children hV J]
  have hL := J.length_pos
  have hsq : Real.sqrt J.length ^ 2 = J.length := Real.sq_sqrt hL.le
  rw [J.toSet_eq_union] at hxJ
  rcases hxJ with hl | hr
  · rw [show J.scale - 1 = J.left.scale from rfl, DyadicInterval.containing_eq_of_mem hl,
      div_pow, mul_pow, hsq]
    field_simp
    ring
  · rw [show J.scale - 1 = J.right.scale from rfl, DyadicInterval.containing_eq_of_mem hr,
      div_pow, mul_pow, hsq]
    field_simp
    ring

/-- `Q_I ≤ (S_d 1_V)²` almost everywhere (paper, (3.3)). -/
theorem local_diffSqFun_le (I : DyadicInterval) {V : Set ℝ} (hV : MeasurableSet V)
    (hfin : volume V ≠ ∞) :
    ∀ᵐ x ∂(localMeasure I),
      Martingale.diffSqFun (localMeasure I) (localFiltration I) V x ≤ dyadicSqFunSq (V.indicator 1) x := by
  filter_upwards [ae_all_iff.mpr fun k => local_d_sq_eq I hV hfin k] with x hx
  have hinj : Function.Injective fun k : ℕ => DyadicInterval.containing (I.scale - k) x := by
    intro a b hab
    have : I.scale - (a : ℤ) = I.scale - (b : ℤ) := congrArg DyadicInterval.scale hab
    omega
  simp only [Martingale.diffSqFun, dyadicSqFunSq]
  calc ∑' k : ℕ, ENNReal.ofReal (Martingale.d (localMeasure I) (localFiltration I) V k x ^ 2)
      = ∑' k : ℕ, (fun J : DyadicInterval =>
          ENNReal.ofReal (haarCoeff (V.indicator 1) J ^ 2 / J.length) * J.toSet.indicator 1 x)
            (DyadicInterval.containing (I.scale - (k : ℤ)) x) := by
        refine tsum_congr fun k => ?_
        simp only
        rw [hx k, Set.indicator_of_mem (DyadicInterval.mem_containing _ x), Pi.one_apply, mul_one]
    _ ≤ _ := ENNReal.tsum_comp_le_tsum_of_injective hinj (fun J : DyadicInterval =>
          ENNReal.ofReal (haarCoeff (V.indicator 1) J ^ 2 / J.length) * J.toSet.indicator 1 x)

theorem measurable_diffSqFun (I : DyadicInterval) (V : Set ℝ) :
    Measurable (Martingale.diffSqFun (localMeasure I) (localFiltration I) V) :=
  Measurable.tsum fun n => ((Martingale.measurable_d _ _ _ n).pow_const 2).ennreal_ofReal

/-! ### Stopping intervals -/

/-- Stopping intervals: maximal dyadic intervals of density `> 1/4`. -/
def IsStopping (V : Set ℝ) (I : DyadicInterval) : Prop :=
  DyadicInterval.IsMaximal (fun J => 1 / 4 < DyadicInterval.density V J) I

/-- Intervals of density `> 1/4` have bounded scales. -/
theorem scale_bound {V : Set ℝ} (hfin : volume V ≠ ∞) :
    ∃ M : ℤ, ∀ J : DyadicInterval, 1 / 4 < DyadicInterval.density V J → J.scale ≤ M := by
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (4 * (volume V).toReal) (one_lt_two : (1 : ℝ) < 2)
  refine ⟨N, fun J hJ => ?_⟩
  by_contra h
  rw [not_le] at h
  have h1 : (2 : ℝ) ^ (N : ℤ) ≤ (2 : ℝ) ^ J.scale := zpow_le_zpow_right₀ one_le_two h.le
  rw [zpow_natCast] at h1
  have h2 := DyadicInterval.density_le_div hfin J
  have hpos : (0 : ℝ) < (2 : ℝ) ^ J.scale := zpow_pos two_pos _
  have h3 : (volume V).toReal / J.length < 1 / 4 := by
    change (volume V).toReal / (2 : ℝ) ^ J.scale < 1 / 4
    rw [div_lt_iff₀ hpos]
    linarith
  linarith

theorem stopping_density {V : Set ℝ} (_hV : MeasurableSet V) (_hfin : volume V ≠ ∞)
    {I : DyadicInterval} (hI : IsStopping V I) :
    1 / 4 < DyadicInterval.density V I ∧ DyadicInterval.density V I ≤ 1 / 2 := by
  refine ⟨hI.1, ?_⟩
  have hP : DyadicInterval.density V (I.ancestor 1) ≤ 1 / 4 := not_lt.mp (hI.2 1 one_pos)
  have hsub := DyadicInterval.toSet_subset_ancestor I 1
  have hlen : (I.ancestor 1).length = 2 * I.length := by
    change (2 : ℝ) ^ (I.scale + ((1 : ℕ) : ℤ)) = 2 * (2 : ℝ) ^ I.scale
    rw [Nat.cast_one, zpow_add_one₀ two_ne_zero]
    ring
  have hmono : (volume (V ∩ I.toSet)).toReal ≤ (volume (V ∩ (I.ancestor 1).toSet)).toReal :=
    ENNReal.toReal_mono (DyadicInterval.volume_inter_toSet_ne_top _ _)
      (measure_mono (inter_subset_inter_right _ hsub))
  simp only [DyadicInterval.density] at hP ⊢
  rw [hlen, div_le_iff₀ (mul_pos two_pos I.length_pos)] at hP
  rw [div_le_iff₀ I.length_pos]
  linarith

theorem stopping_disjoint {V : Set ℝ} (_hV : MeasurableSet V) (hfin : volume V ≠ ∞)
    {I J : DyadicInterval} (hI : IsStopping V I) (hJ : IsStopping V J) (hIJ : I ≠ J) :
    Disjoint I.toSet J.toSet :=
  (DyadicInterval.maximal_cover_disjoint _ (scale_bound hfin)).2 I J hI hJ hIJ

theorem stopping_cover {V : Set ℝ} (hV : MeasurableSet V) (hfin : volume V ≠ ∞) :
    volume (V \ ⋃ (I : DyadicInterval) (_ : IsStopping V I), I.toSet) = 0 := by
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [ae_tendsto_density_indicator hV] with x hx
  rintro ⟨hxV, hxU⟩
  rw [Set.indicator_of_mem hxV, Pi.one_apply] at hx
  obtain ⟨m, hm⟩ := ((tendsto_order.1 hx).1 (1 / 4) (by norm_num)).exists
  obtain ⟨J, hJ, hsub⟩ := (DyadicInterval.maximal_cover_disjoint _ (scale_bound hfin)).1 _ hm
  exact hxU (mem_iUnion₂.mpr ⟨J, hJ, hsub (DyadicInterval.mem_containing m x)⟩)

/-! ### First and second moments, and the level set -/

theorem cubic_poly_bound {q : ℝ} (hq : q ∈ Icc (1 / 4 : ℝ) (1 / 2)) : 1 / 16 ≤ (q - q ^ 3) / 3 := by
  have h1 : 0 ≤ q - 1 / 4 := by linarith [hq.1]
  have h2 : 0 ≤ 15 / 16 - q / 4 - q ^ 2 := by nlinarith [hq.1, hq.2]
  nlinarith [mul_nonneg h1 h2]

/-- `E_I(1_V Q_I) = (q_I - q_I³)/3 ≥ 1/16` (paper, (3.2)). -/
theorem local_first_moment {V : Set ℝ} (hV : MeasurableSet V) (hfin : volume V ≠ ∞)
    {I : DyadicInterval} (hI : IsStopping V I) :
    (1 / 16 : ℝ≥0∞) ≤
      ∫⁻ x in V, Martingale.diffSqFun (localMeasure I) (localFiltration I) V x ∂(localMeasure I) := by
  rw [Martingale.core_identity _ _ _ hV (local_thirdMomentsVanish I hV) (local_tendsto I hV)]
  have hq := stopping_density hV hfin hI
  have hμV : (localMeasure I).real V = DyadicInterval.density V I := by
    rw [measureReal_def, localMeasure, Measure.smul_apply, Measure.restrict_apply hV, smul_eq_mul,
      ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal I.length_pos.le,
      DyadicInterval.density]
    ring
  have hf0 : ∫ x, Martingale.f (localMeasure I) (localFiltration I) V 0 x ^ 3 ∂(localMeasure I) =
      DyadicInterval.density V I ^ 3 := by
    rw [integral_congr_ae ((local_f_zero I hV).mono fun x hx => by rw [hx])]
    simp
  have h16 : (1 / 16 : ℝ≥0∞) = ENNReal.ofReal (1 / 16) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    simp
  rw [hμV, hf0, h16]
  exact ENNReal.ofReal_le_ofReal (cubic_poly_bound ⟨hq.1.le, hq.2⟩)

/-- The level set `E_I = {x ∈ V ∩ I : Q_I(x) ≥ 1/32}` has `|E_I| ≥ |I|/384`. -/
theorem level_set {V : Set ℝ} (hV : MeasurableSet V) (hfin : volume V ≠ ∞)
    {I : DyadicInterval} (hI : IsStopping V I) :
    volume I.toSet / 384 ≤ volume {x | x ∈ V ∩ I.toSet ∧
      (1 / 32 : ℝ≥0∞) ≤ Martingale.diffSqFun (localMeasure I) (localFiltration I) V x} := by
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = Martingale.diffSqFun (localMeasure I) (localFiltration I) V :=
    ⟨_, rfl⟩
  rw [← hQ]
  obtain ⟨E, hE⟩ : ∃ E : Set ℝ, E = {x | x ∈ V ∩ I.toSet ∧ (1 / 32 : ℝ≥0∞) ≤ Q x} := ⟨_, rfl⟩
  rw [← hE]
  have hQm : Measurable Q := hQ ▸ measurable_diffSqFun I V
  have hEm : MeasurableSet E :=
    hE ▸ (hV.inter I.measurableSet_toSet).inter (measurableSet_le measurable_const hQm)
  have hEV : E ⊆ V := fun x hx => (hE ▸ hx).1.1
  have hEI : E ⊆ I.toSet := fun x hx => (hE ▸ hx).1.2
  have h1 : (1 / 16 : ℝ≥0∞) ≤ ∫⁻ x in V, Q x ∂(localMeasure I) := hQ ▸ local_first_moment hV hfin hI
  -- the part of `V` outside `E` contributes at most `1/32`
  have hsplit : ∫⁻ x in V, Q x ∂(localMeasure I) ≤
      ∫⁻ x in E, Q x ∂(localMeasure I) + 1 / 32 := by
    rw [← lintegral_inter_add_sdiff Q V hEm, inter_eq_right.mpr hEV]
    gcongr
    calc ∫⁻ x in V \ E, Q x ∂(localMeasure I)
        ≤ ∫⁻ x in V \ E, (1 / 32 : ℝ≥0∞) ∂(localMeasure I) := by
          refine setLIntegral_mono_ae' (hV.diff hEm) ?_
          filter_upwards [ae_mem_localMeasure I] with x hxI hx
          by_contra hlt
          exact hx.2 (hE ▸ ⟨⟨hx.1, hxI⟩, (not_le.mp hlt).le⟩)
      _ = 1 / 32 * localMeasure I (V \ E) := setLIntegral_const _ _
      _ ≤ 1 / 32 * 1 := by gcongr; exact prob_le_one
      _ = 1 / 32 := mul_one _
  -- Cauchy–Schwarz with the second moment
  have hCS : (∫⁻ x in E, Q x ∂(localMeasure I)) ^ 2 ≤
      localMeasure I E * ENNReal.ofReal (3 / 8) := by
    have h := lintegral_mul_sq_le (μ := localMeasure I) (f := E.indicator 1) (g := Q)
      (measurable_one.indicator hEm).aemeasurable hQm.aemeasurable
    have e1 : ∫⁻ x, E.indicator 1 x * Q x ∂(localMeasure I) = ∫⁻ x in E, Q x ∂(localMeasure I) := by
      rw [← lintegral_indicator hEm]
      refine lintegral_congr fun x => ?_
      by_cases hx : x ∈ E <;> simp [hx]
    have e2 : ∫⁻ x, (E.indicator (1 : ℝ → ℝ≥0∞) x) ^ 2 ∂(localMeasure I) = localMeasure I E := by
      rw [show (fun x => (E.indicator (1 : ℝ → ℝ≥0∞) x) ^ 2) = E.indicator 1 from
        funext fun x => by by_cases hx : x ∈ E <;> simp [hx], lintegral_indicator_one hEm]
    rw [e1, e2] at h
    exact h.trans (mul_le_mul_right (hQ ▸ Martingale.lintegral_diffSqFun_sq_le _ _ _ hV) _)
  -- pass to real numbers
  have hEfin : localMeasure I E * ENNReal.ofReal (3 / 8) ≠ ∞ :=
    ENNReal.mul_ne_top (measure_ne_top _ E) ENNReal.ofReal_ne_top
  have hafin : ∫⁻ x in E, Q x ∂(localMeasure I) ≠ ∞ := fun h => by
    rw [h, ENNReal.top_pow two_ne_zero] at hCS
    exact hEfin (top_le_iff.mp hCS)
  have h32 : (1 / 32 : ℝ≥0∞) ≠ ∞ := by norm_num
  have r1 := ENNReal.toReal_mono (ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hafin, h32⟩)
    hsplit) h1
  have r2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hafin, h32⟩) hsplit
  have r3 := ENNReal.toReal_mono hEfin hCS
  rw [ENNReal.toReal_add hafin h32] at r2
  rw [ENNReal.toReal_pow, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)] at r3
  norm_num at r1 r2
  have ha0 := (ENNReal.toReal_nonneg : 0 ≤ (∫⁻ x in E, Q x ∂(localMeasure I)).toReal)
  have he : 1 / 384 ≤ (localMeasure I E).toReal := by nlinarith
  -- convert back to Lebesgue measure
  have hμE : localMeasure I E = (ENNReal.ofReal I.length)⁻¹ * volume E := by
    rw [localMeasure, Measure.smul_apply, Measure.restrict_apply hEm, inter_eq_left.mpr hEI,
      smul_eq_mul]
  have hL0 : ENNReal.ofReal I.length ≠ 0 := (ENNReal.ofReal_pos.mpr I.length_pos).ne'
  have hvolE : volume E = ENNReal.ofReal I.length * localMeasure I E := by
    rw [hμE, ← mul_assoc, ENNReal.mul_inv_cancel hL0 ENNReal.ofReal_ne_top, one_mul]
  have he' : ENNReal.ofReal (1 / 384) ≤ localMeasure I E :=
    (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ E)).mpr he
  rw [hvolE, I.volume_toSet]
  calc ENNReal.ofReal I.length / 384 = ENNReal.ofReal I.length * ENNReal.ofReal (1 / 384) := by
        rw [div_eq_mul_inv, ENNReal.ofReal_div_of_pos (by norm_num)]
        simp
    _ ≤ ENNReal.ofReal I.length * localMeasure I E := by gcongr

/-! ### The weighted estimate -/

theorem weighted_local (w : ℝ → ℝ≥0∞) (hw : Measurable w) (h0 : ∀ᵐ x, w x ≠ 0)
    (htop : ∀ᵐ x, w x ≠ ∞) {V : Set ℝ} (hV : MeasurableSet V) (hfin : volume V ≠ ∞)
    {I : DyadicInterval} (hI : IsStopping V I) :
    ∫⁻ x in I.toSet, w x ≤
      32 * 384 ^ 2 * A2Dyadic w * ∫⁻ x in V ∩ I.toSet, dyadicSqFunSq (V.indicator 1) x * w x := by
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = Martingale.diffSqFun (localMeasure I) (localFiltration I) V :=
    ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : Set ℝ, E = {x | x ∈ V ∩ I.toSet ∧ (1 / 32 : ℝ≥0∞) ≤ Q x} := ⟨_, rfl⟩
  have hQm : Measurable Q := hQ ▸ measurable_diffSqFun I V
  have hEm : MeasurableSet E :=
    hE ▸ (hV.inter I.measurableSet_toSet).inter (measurableSet_le measurable_const hQm)
  have hEI : E ⊆ I.toSet := fun x hx => (hE ▸ hx).1.2
  have hEVI : E ⊆ V ∩ I.toSet := fun x hx => (hE ▸ hx).1
  have hlev : volume I.toSet / 384 ≤ volume E := by
    rw [hE, hQ]
    exact level_set hV hfin hI
  have htr := A2Dyadic_transfer w hw h0 htop I hEm hEI
  -- Chebyshev and `Q_I ≤ (S_d 1_V)²`
  have hcheb : ∫⁻ x in E, w x ≤
      32 * ∫⁻ x in V ∩ I.toSet, dyadicSqFunSq (V.indicator 1) x * w x := by
    calc ∫⁻ x in E, w x ≤ ∫⁻ x in E, 32 * (Q x * w x) := by
          refine setLIntegral_mono' hEm fun x hx => ?_
          have hQx : (1 / 32 : ℝ≥0∞) ≤ Q x := (hE ▸ hx).2
          have h1 : (1 : ℝ≥0∞) ≤ 32 * Q x := by
            calc (1 : ℝ≥0∞) = 32 * (1 / 32) := by
                  rw [one_div, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
              _ ≤ 32 * Q x := by gcongr
          calc w x = 1 * w x := (one_mul _).symm
            _ ≤ 32 * Q x * w x := by gcongr
            _ = 32 * (Q x * w x) := mul_assoc _ _ _
      _ = 32 * ∫⁻ x in E, Q x * w x := lintegral_const_mul' _ _ (by norm_num)
      _ ≤ 32 * ∫⁻ x in V ∩ I.toSet, Q x * w x := by gcongr
      _ ≤ 32 * ∫⁻ x in V ∩ I.toSet, dyadicSqFunSq (V.indicator 1) x * w x := by
          gcongr 32 * ?_
          refine lintegral_mono_ae ?_
          have hle := (ae_localMeasure_iff I).mp (local_diffSqFun_le I hV hfin)
          filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_right hle] with x hx
          exact mul_le_mul_left (hQ ▸ hx) _
  have hL : volume I.toSet ≠ 0 := by
    rw [I.volume_toSet]
    exact (ENNReal.ofReal_pos.mpr I.length_pos).ne'
  have hLt : volume I.toSet ≠ ∞ := by
    rw [I.volume_toSet]
    exact ENNReal.ofReal_ne_top
  have key : volume I.toSet ^ 2 * ((384 ^ 2)⁻¹ * ∫⁻ x in I.toSet, w x) ≤
      volume I.toSet ^ 2 * (A2Dyadic w *
        (32 * ∫⁻ x in V ∩ I.toSet, dyadicSqFunSq (V.indicator 1) x * w x)) := by
    calc volume I.toSet ^ 2 * ((384 ^ 2)⁻¹ * ∫⁻ x in I.toSet, w x)
        = (volume I.toSet / 384) ^ 2 * ∫⁻ x in I.toSet, w x := by
          rw [div_eq_mul_inv, mul_pow, ← ENNReal.inv_pow]
          ring
      _ ≤ volume E ^ 2 * ∫⁻ x in I.toSet, w x := by gcongr
      _ ≤ A2Dyadic w * volume I.toSet ^ 2 * ∫⁻ y in E, w y := htr
      _ ≤ A2Dyadic w * volume I.toSet ^ 2 *
            (32 * ∫⁻ x in V ∩ I.toSet, dyadicSqFunSq (V.indicator 1) x * w x) := by gcongr
      _ = _ := by ring
  have key2 := (ENNReal.mul_le_mul_iff_right (pow_ne_zero 2 hL) (ENNReal.pow_ne_top hLt)).mp key
  rw [ENNReal.inv_mul_le_iff (by norm_num) (ENNReal.pow_ne_top (by norm_num))] at key2
  calc ∫⁻ x in I.toSet, w x ≤ 384 ^ 2 * (A2Dyadic w *
        (32 * ∫⁻ x in V ∩ I.toSet, dyadicSqFunSq (V.indicator 1) x * w x)) := key2
    _ = _ := by ring

/-- Theorem 3.1 (with `c = 1/(32·384²)`), division-free. -/
theorem weighted_dyadic (w : ℝ → ℝ≥0∞) (hw : Measurable w) (h0 : ∀ᵐ x, w x ≠ 0)
    (htop : ∀ᵐ x, w x ≠ ∞) (_hA : A2Dyadic w ≠ ∞) {V : Set ℝ} (hV : MeasurableSet V)
    (hVf : volume V ≠ ∞) :
    ∫⁻ x in V, w x ≤ 32 * 384 ^ 2 * A2Dyadic w * ∫⁻ x in V, dyadicSqFunSq (V.indicator 1) x * w x := by
  have hdisj : Pairwise (Function.onFun Disjoint fun I : {I : DyadicInterval // IsStopping V I} =>
      I.1.toSet) :=
    fun I J hIJ => stopping_disjoint hV hVf I.2 J.2 (fun h => hIJ (Subtype.ext h))
  have hdisj' : Pairwise (Function.onFun Disjoint
      fun I : {I : DyadicInterval // IsStopping V I} => V ∩ I.1.toSet) :=
    fun I J hIJ => (hdisj hIJ).mono inter_subset_right inter_subset_right
  have hU : (⋃ I : {I : DyadicInterval // IsStopping V I}, I.1.toSet) =
      ⋃ (I : DyadicInterval) (_ : IsStopping V I), I.toSet := by
    ext x
    simp
  have hUm : MeasurableSet (⋃ I : {I : DyadicInterval // IsStopping V I}, I.1.toSet) :=
    MeasurableSet.iUnion fun I => I.1.measurableSet_toSet
  have hnull : volume (V \ ⋃ I : {I : DyadicInterval // IsStopping V I}, I.1.toSet) = 0 := by
    rw [hU]
    exact stopping_cover hV hVf
  calc ∫⁻ x in V, w x
      = ∫⁻ x in V ∩ ⋃ I : {I : DyadicInterval // IsStopping V I}, I.1.toSet, w x := by
        rw [← lintegral_inter_add_sdiff w V hUm, setLIntegral_measure_zero _ _ hnull, add_zero]
    _ ≤ ∫⁻ x in ⋃ I : {I : DyadicInterval // IsStopping V I}, I.1.toSet, w x :=
        lintegral_mono_set inter_subset_right
    _ = ∑' I : {I : DyadicInterval // IsStopping V I}, ∫⁻ x in I.1.toSet, w x :=
        lintegral_iUnion (fun I => I.1.measurableSet_toSet) hdisj w
    _ ≤ ∑' I : {I : DyadicInterval // IsStopping V I}, 32 * 384 ^ 2 * A2Dyadic w *
          ∫⁻ x in V ∩ I.1.toSet, dyadicSqFunSq (V.indicator 1) x * w x :=
        ENNReal.tsum_le_tsum fun I => weighted_local w hw h0 htop hV hVf I.2
    _ = 32 * 384 ^ 2 * A2Dyadic w * ∑' I : {I : DyadicInterval // IsStopping V I},
          ∫⁻ x in V ∩ I.1.toSet, dyadicSqFunSq (V.indicator 1) x * w x := ENNReal.tsum_mul_left
    _ = 32 * 384 ^ 2 * A2Dyadic w * ∫⁻ x in ⋃ I : {I : DyadicInterval // IsStopping V I},
          V ∩ I.1.toSet, dyadicSqFunSq (V.indicator 1) x * w x := by
        rw [lintegral_iUnion (fun I => hV.inter I.1.measurableSet_toSet) hdisj']
    _ ≤ 32 * 384 ^ 2 * A2Dyadic w * ∫⁻ x in V, dyadicSqFunSq (V.indicator 1) x * w x := by
        gcongr
        exact iUnion_subset fun I => inter_subset_left

end SFBelow
