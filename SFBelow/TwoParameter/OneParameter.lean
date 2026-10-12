import SFBelow.WeightedDyadic

/-!
# The one-parameter cubic identity (paper, Corollary 5.13; blueprint, Chapter 7)

For measurable `E ⊆ ℝ` of finite measure, `∫_E (S_d 1_E)² = |E| / 3`.  The proof telescopes
`Φ₃(k) = ∫ (E^{(k)} 1_E)³` over the dyadic scales: passing from scale `k` to scale `k - 1` adds
exactly `3 ∑_{|I| = 2^k} b_I² q_I`, where `b_I = ⟨1_E, h_I⟩` and `q_I = |E ∩ I| / |I|`.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

noncomputable section

namespace SFBelow.OneParameter

/-! ### The tiling by dyadic intervals of fixed length -/

/-- The dyadic intervals of length `2^k`. -/
abbrev Tile1 (k : ℤ) := {I : DyadicInterval // I.scale = k}

theorem tile1_disjoint (k : ℤ) : Pairwise (Function.onFun Disjoint fun I : Tile1 k => I.1.toSet) :=
  fun I J hne => DyadicInterval.disjoint_of_scale_eq (I.2.trans J.2.symm) fun h => hne (Subtype.ext h)

theorem iUnion_tile1 (k : ℤ) : ⋃ I : Tile1 k, I.1.toSet = univ :=
  eq_univ_of_forall fun x => mem_iUnion.mpr
    ⟨⟨DyadicInterval.containing k x, rfl⟩, DyadicInterval.mem_containing k x⟩

/-! ### Dyadic averages -/

/-- `E^{(k)} 1_E`: the density of `E` in the dyadic interval of length `2^k` containing `x`. -/
def avg1 (E : Set ℝ) (k : ℤ) (x : ℝ) : ℝ := DyadicInterval.density E (DyadicInterval.containing k x)

/-- `Φ₃(k) = ∫ (E^{(k)} 1_E)³`. -/
def Phi3 (E : Set ℝ) (k : ℤ) : ℝ := ∫ x, avg1 E k x ^ 3

theorem avg1_eq_of_mem (E : Set ℝ) {I : DyadicInterval} {x : ℝ} (hx : x ∈ I.toSet) :
    avg1 E I.scale x = DyadicInterval.density E I := by
  simp only [avg1, DyadicInterval.containing_eq_of_mem hx]

theorem avg1_nonneg (E : Set ℝ) (k : ℤ) (x : ℝ) : 0 ≤ avg1 E k x :=
  DyadicInterval.density_nonneg _ _

theorem avg1_le_one (E : Set ℝ) (k : ℤ) (x : ℝ) : avg1 E k x ≤ 1 :=
  DyadicInterval.density_le_one _ _

theorem avg1_le {E : Set ℝ} (hfin : volume E ≠ ∞) (k : ℤ) (x : ℝ) :
    avg1 E k x ≤ (volume E).toReal / (2 : ℝ) ^ k :=
  DyadicInterval.density_le_div hfin _

theorem avg1_eq_toReal_div (E : Set ℝ) (k : ℤ) (x : ℝ) :
    avg1 E k x = (volume (E ∩ (DyadicInterval.containing k x).toSet) /
      volume (DyadicInterval.containing k x).toSet).toReal := by
  rw [ENNReal.toReal_div, DyadicInterval.volume_toSet,
    ENNReal.toReal_ofReal (DyadicInterval.length_pos _).le]
  rfl

theorem measurable_avg1 (E : Set ℝ) (k : ℤ) : Measurable (avg1 E k) := by
  have heq : avg1 E k = (fun j : ℤ => DyadicInterval.density E ⟨k, j⟩) ∘
      fun x : ℝ => ⌊x / (2 : ℝ) ^ k⌋ := by
    funext x
    simp only [avg1, DyadicInterval.containing, Function.comp]
  rw [heq]
  exact (measurable_of_countable _).comp (Int.measurable_floor.comp (measurable_id.div_const _))

/-- `∫ E^{(k)} 1_E = |E|`. -/
theorem lintegral_avg1 {E : Set ℝ} (hE : MeasurableSet E) (k : ℤ) :
    ∫⁻ x, ENNReal.ofReal (avg1 E k x) = volume E := by
  have htile : ∀ I : Tile1 k,
      ∫⁻ x in I.1.toSet, ENNReal.ofReal (avg1 E k x) = volume (E ∩ I.1.toSet) := by
    rintro ⟨I, hk⟩
    subst hk
    rw [setLIntegral_congr_fun I.measurableSet_toSet (fun x hx => by rw [avg1_eq_of_mem E hx]),
      setLIntegral_const, I.volume_toSet, ← ENNReal.ofReal_mul (DyadicInterval.density_nonneg E I),
      DyadicInterval.density_mul_length,
      ENNReal.ofReal_toReal (DyadicInterval.volume_inter_toSet_ne_top E I)]
  rw [← setLIntegral_univ, ← iUnion_tile1 k,
    lintegral_iUnion (fun I => I.1.measurableSet_toSet) (tile1_disjoint k)]
  simp_rw [htile]
  rw [← measure_iUnion (fun I J h => (tile1_disjoint k h).mono inter_subset_right
    inter_subset_right) (fun I => hE.inter I.1.measurableSet_toSet), ← inter_iUnion,
    iUnion_tile1, inter_univ]

theorem integrable_avg1 {E : Set ℝ} (hE : MeasurableSet E) (hfin : volume E ≠ ∞) (k : ℤ) :
    Integrable (avg1 E k) := by
  refine ⟨(measurable_avg1 E k).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall (avg1_nonneg E k)), lintegral_avg1 hE]
  exact hfin.lt_top

theorem integral_avg1 {E : Set ℝ} (hE : MeasurableSet E) (k : ℤ) :
    ∫ x, avg1 E k x = (volume E).toReal := by
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (avg1_nonneg E k))
    (measurable_avg1 E k).aestronglyMeasurable, lintegral_avg1 hE]

theorem integrable_avg1_cube {E : Set ℝ} (hE : MeasurableSet E) (hfin : volume E ≠ ∞) (k : ℤ) :
    Integrable fun x => avg1 E k x ^ 3 := by
  refine (integrable_avg1 hE hfin k).mono'
    ((measurable_avg1 E k).pow_const 3).aestronglyMeasurable ?_
  refine Eventually.of_forall fun x => ?_
  rw [Real.norm_of_nonneg (pow_nonneg (avg1_nonneg E k x) 3)]
  exact pow_le_of_le_one (avg1_nonneg E k x) (avg1_le_one E k x) (by norm_num)

/-! ### Integrals over a single dyadic interval -/

theorem setIntegral_interval_of_eqOn {f : ℝ → ℝ} {I : DyadicInterval} {c : ℝ}
    (h : ∀ x ∈ I.toSet, f x = c) : ∫ x in I.toSet, f x = I.length * c := by
  rw [setIntegral_congr_fun I.measurableSet_toSet h, setIntegral_const, smul_eq_mul,
    measureReal_def, I.volume_toSet, ENNReal.toReal_ofReal I.length_pos.le]

theorem setIntegral_interval_split {f : ℝ → ℝ} (hf : Integrable f) (I : DyadicInterval) :
    ∫ x in I.toSet, f x = (∫ x in I.left.toSet, f x) + ∫ x in I.right.toSet, f x := by
  rw [I.toSet_eq_union]
  exact setIntegral_union I.disjoint_left_right I.right.measurableSet_toSet hf.integrableOn
    hf.integrableOn

theorem cube_avg1_eq_of_mem (E : Set ℝ) {I : DyadicInterval} {x : ℝ} (hx : x ∈ I.toSet) {k : ℤ}
    (hk : I.scale = k) : avg1 E k x ^ 3 = DyadicInterval.density E I ^ 3 := by
  subst hk
  rw [avg1_eq_of_mem E hx]

/-- One scale of the cubic telescope: `∫_I (E^{(k-1)}1_E)³ - ∫_I (E^{(k)}1_E)³ = 3 b_I² q_I`. -/
theorem integral_interval_step {E : Set ℝ} (hE : MeasurableSet E) (hfin : volume E ≠ ∞)
    (I : DyadicInterval) :
    (∫ x in I.toSet, avg1 E (I.scale - 1) x ^ 3) - (∫ x in I.toSet, avg1 E I.scale x ^ 3) =
      3 * (haarCoeff (E.indicator 1) I ^ 2 * DyadicInterval.density E I) := by
  let f := fun x => avg1 E (I.scale - 1) x ^ 3
  have hsq : Real.sqrt I.length ^ 2 = I.length := Real.sq_sqrt I.length_pos.le
  rw [setIntegral_interval_split (f := f) (integrable_avg1_cube hE hfin _) I,
    setIntegral_interval_of_eqOn (f := f) (I := I.left)
      (c := DyadicInterval.density E I.left ^ 3) (fun x hx => cube_avg1_eq_of_mem E hx rfl),
    setIntegral_interval_of_eqOn (f := f) (I := I.right)
      (c := DyadicInterval.density E I.right ^ 3) (fun x hx => cube_avg1_eq_of_mem E hx rfl),
    setIntegral_interval_of_eqOn (I := I) (c := DyadicInterval.density E I ^ 3)
      (fun x hx => cube_avg1_eq_of_mem E hx rfl),
    haarCoeff_indicator hE, DyadicInterval.density_eq_avg_children hE I, I.length_left,
    I.length_right]
  simp only [div_pow, mul_pow, hsq]
  ring

/-- The tile-wise sum of `3 b_I² q_I` over the intervals of length `2^k`. -/
theorem hasSum_tile1 {E : Set ℝ} (hE : MeasurableSet E) (hfin : volume E ≠ ∞) (k : ℤ) :
    HasSum (fun I : Tile1 k =>
        3 * (haarCoeff (E.indicator 1) I.1 ^ 2 * DyadicInterval.density E I.1))
      (Phi3 E (k - 1) - Phi3 E k) := by
  have hasSum_Phi3 : ∀ k' : ℤ,
      HasSum (fun I : Tile1 k => ∫ x in I.1.toSet, avg1 E k' x ^ 3) (Phi3 E k') := by
    intro k'
    have h := hasSum_integral_iUnion (fun I : Tile1 k => I.1.measurableSet_toSet)
      (tile1_disjoint k) (integrable_avg1_cube hE hfin k').integrableOn
    rwa [iUnion_tile1, Measure.restrict_univ] at h
  have key : ∀ I : Tile1 k,
      3 * (haarCoeff (E.indicator 1) I.1 ^ 2 * DyadicInterval.density E I.1) =
        (∫ x in I.1.toSet, avg1 E (k - 1) x ^ 3) - ∫ x in I.1.toSet, avg1 E k x ^ 3 := by
    rintro ⟨I, hk⟩
    subst hk
    exact (integral_interval_step hE hfin I).symm
  rw [show (fun I : Tile1 k => 3 * (haarCoeff (E.indicator 1) I.1 ^ 2 *
      DyadicInterval.density E I.1)) = _ from funext key]
  exact (hasSum_Phi3 (k - 1)).sub (hasSum_Phi3 k)

/-! ### Bounds and limits of `Φ₃` -/

theorem Phi3_nonneg (E : Set ℝ) (k : ℤ) : 0 ≤ Phi3 E k :=
  integral_nonneg fun x => pow_nonneg (avg1_nonneg E k x) 3

theorem Phi3_le {E : Set ℝ} (hE : MeasurableSet E) (hfin : volume E ≠ ∞) (k : ℤ) :
    Phi3 E k ≤ (volume E).toReal := by
  rw [← integral_avg1 hE k]
  exact integral_mono (integrable_avg1_cube hE hfin k) (integrable_avg1 hE hfin k)
    fun x => pow_le_of_le_one (avg1_nonneg E k x) (avg1_le_one E k x) (by norm_num)

theorem Phi3_le_nat {E : Set ℝ} (hE : MeasurableSet E) (hfin : volume E ≠ ∞) (n : ℕ) :
    Phi3 E n ≤ ((volume E).toReal * (1 / 2 : ℝ) ^ n) ^ 2 * (volume E).toReal := by
  have hM : ∀ x, avg1 E n x ≤ (volume E).toReal * (1 / 2 : ℝ) ^ n := fun x =>
    calc avg1 E n x ≤ (volume E).toReal / (2 : ℝ) ^ (n : ℤ) := avg1_le hfin n x
      _ = (volume E).toReal * (1 / 2 : ℝ) ^ n := by
        rw [zpow_natCast, one_div, inv_pow, div_eq_mul_inv]
  calc Phi3 E n ≤ ∫ x, ((volume E).toReal * (1 / 2 : ℝ) ^ n) ^ 2 * avg1 E n x :=
        integral_mono (integrable_avg1_cube hE hfin n) ((integrable_avg1 hE hfin n).const_mul _)
          fun x => by
            have h0 := avg1_nonneg E n x
            have h1 := hM x
            nlinarith [mul_nonneg (mul_nonneg h0 (sub_nonneg.2 h1)) (add_nonneg (h0.trans h1) h0)]
    _ = ((volume E).toReal * (1 / 2 : ℝ) ^ n) ^ 2 * (volume E).toReal := by
        rw [integral_const_mul, integral_avg1 hE]

theorem tendsto_Phi3_nat {E : Set ℝ} (hE : MeasurableSet E) (hfin : volume E ≠ ∞) :
    Tendsto (fun n : ℕ => Phi3 E n) atTop (𝓝 0) := by
  have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)
  have h2 : Tendsto (fun n : ℕ => ((volume E).toReal * (1 / 2 : ℝ) ^ n) ^ 2 * (volume E).toReal)
      atTop (𝓝 (((volume E).toReal * 0) ^ 2 * (volume E).toReal)) :=
    ((tendsto_const_nhds.mul h1).pow 2).mul tendsto_const_nhds
  rw [mul_zero, zero_pow two_ne_zero, zero_mul] at h2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2
    (fun n => Phi3_nonneg E n) (fun n => Phi3_le_nat hE hfin n)

theorem tendsto_Phi3_neg {E : Set ℝ} (hE : MeasurableSet E) (hfin : volume E ≠ ∞) :
    Tendsto (fun n : ℕ => Phi3 E (-n)) atTop (𝓝 (volume E).toReal) := by
  have : IsFiniteMeasure (volume.restrict E) := isFiniteMeasure_restrict.mpr hfin
  -- dominated convergence on `E`, using dyadic differentiation
  have hlim : Tendsto (fun n : ℕ => ∫ x in E, avg1 E (-n) x ^ 3) atTop
      (𝓝 (∫ _ in E, (1 : ℝ) ^ 3)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun n => ((measurable_avg1 E _).pow_const 3).aestronglyMeasurable)
      (integrable_const 1) (fun n => Eventually.of_forall fun x => ?_) ?_
    · rw [Real.norm_of_nonneg (pow_nonneg (avg1_nonneg E _ x) 3)]
      exact (pow_le_of_le_one (avg1_nonneg E _ x) (avg1_le_one E _ x) (by norm_num)).trans
        (avg1_le_one E _ x)
    · filter_upwards [DyadicInterval.ae_tendsto_density E] with x hx
      have h1 := hx.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
      have h2 := (((ENNReal.tendsto_toReal ENNReal.one_ne_top).comp h1).pow 3)
      refine h2.congr fun n => ?_
      simp only [Function.comp]
      rw [avg1_eq_toReal_div]
  have hconst : ∫ _ in E, (1 : ℝ) ^ 3 = (volume E).toReal := by
    simp [measureReal_def]
  rw [hconst] at hlim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlim tendsto_const_nhds
    (fun n => setIntegral_le_integral (integrable_avg1_cube hE hfin _)
      (Eventually.of_forall fun x => pow_nonneg (avg1_nonneg E _ x) 3))
    (fun n => Phi3_le hE hfin _)

/-- The scale increments `Φ₃(k) - Φ₃(k+1)` sum to `|E|` over `k ∈ ℤ`. -/
theorem hasSum_Phi3_diff {E : Set ℝ} (hE : MeasurableSet E) (hfin : volume E ≠ ∞) :
    HasSum (fun k : ℤ => Phi3 E k - Phi3 E (k + 1)) (volume E).toReal := by
  have hnn : ∀ k : ℤ, 0 ≤ Phi3 E k - Phi3 E (k + 1) := fun k => by
    have h := hasSum_tile1 hE hfin (k + 1)
    rw [add_sub_cancel_right] at h
    exact h.nonneg fun I =>
      mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) (DyadicInterval.density_nonneg _ _))
  -- nonnegative indices
  have h1 : HasSum (fun n : ℕ => Phi3 E n - Phi3 E (n + 1)) (Phi3 E 0) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun n => hnn n)]
    have hpart : (fun M : ℕ => ∑ n ∈ Finset.range M, (Phi3 E n - Phi3 E (n + 1))) =
        fun M : ℕ => Phi3 E 0 - Phi3 E M := by
      funext M
      have h := Finset.sum_range_sub' (fun n : ℕ => Phi3 E n) M
      simpa using h
    rw [hpart]
    simpa using (tendsto_const_nhds (x := Phi3 E 0)).sub (tendsto_Phi3_nat hE hfin)
  -- negative indices
  have h2 : HasSum (fun n : ℕ => Phi3 E (-((n : ℤ) + 1)) - Phi3 E (-((n : ℤ) + 1) + 1))
      ((volume E).toReal - Phi3 E 0) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun n => hnn _)]
    have hpart : (fun M : ℕ => ∑ n ∈ Finset.range M,
        (Phi3 E (-((n : ℤ) + 1)) - Phi3 E (-((n : ℤ) + 1) + 1))) =
        fun M : ℕ => Phi3 E (-(M : ℤ)) - Phi3 E 0 := by
      funext M
      have h := Finset.sum_range_sub (fun n : ℕ => Phi3 E (-(n : ℤ))) M
      have hterm : ∀ n : ℕ, Phi3 E (-((n : ℤ) + 1)) - Phi3 E (-((n : ℤ) + 1) + 1) =
          Phi3 E (-((n + 1 : ℕ) : ℤ)) - Phi3 E (-(n : ℤ)) := fun n => by
        congr 2
        ring
      rw [Finset.sum_congr rfl fun n _ => hterm n, h]
      simp
    rw [hpart]
    exact (tendsto_Phi3_neg hE hfin).sub tendsto_const_nhds
  have h := HasSum.of_nat_of_neg_add_one (f := fun k : ℤ => Phi3 E k - Phi3 E (k + 1)) h1 h2
  rwa [add_sub_cancel] at h

/-! ### The identity -/

/-- `∫_E (S_d 1_E)² = ∑_I b_I² q_I`. -/
theorem lintegral_dyadicSqFunSq_indicator (E : Set ℝ) :
    ∫⁻ x in E, dyadicSqFunSq (E.indicator 1) x =
      ∑' I : DyadicInterval,
        ENNReal.ofReal (haarCoeff (E.indicator 1) I ^ 2 * DyadicInterval.density E I) := by
  simp only [dyadicSqFunSq]
  rw [lintegral_tsum fun I =>
    ((measurable_one.indicator I.measurableSet_toSet).const_mul _).aemeasurable]
  congr 1
  funext I
  rw [lintegral_const_mul _ (measurable_one.indicator I.measurableSet_toSet),
    lintegral_indicator_one I.measurableSet_toSet, Measure.restrict_apply I.measurableSet_toSet,
    Set.inter_comm, ← ENNReal.ofReal_toReal (DyadicInterval.volume_inter_toSet_ne_top E I),
    ← DyadicInterval.density_mul_length,
    ← ENNReal.ofReal_mul (div_nonneg (sq_nonneg _) I.length_pos.le)]
  congr 1
  field_simp [I.length_pos.ne']

/-- `b_I² q_I` for `E`. -/
def bq (E : Set ℝ) (I : DyadicInterval) : ℝ :=
  haarCoeff (E.indicator 1) I ^ 2 * DyadicInterval.density E I

theorem bq_nonneg (E : Set ℝ) (I : DyadicInterval) : 0 ≤ bq E I :=
  mul_nonneg (sq_nonneg _) (DyadicInterval.density_nonneg _ _)

theorem hasSum_tile1_bq {E : Set ℝ} (hE : MeasurableSet E) (hfin : volume E ≠ ∞) (k : ℤ) :
    HasSum (fun I : Tile1 k => bq E I.1) ((Phi3 E (k - 1) - Phi3 E k) / 3) := by
  have h := (hasSum_tile1 hE hfin k).div_const 3
  have heq : (fun I : Tile1 k => 3 * (haarCoeff (E.indicator 1) I.1 ^ 2 *
      DyadicInterval.density E I.1) / 3) = fun I => bq E I.1 := by
    funext I
    simp only [bq]
    ring
  rwa [heq] at h

/-- Regrouping `∑_I` by scales. -/
theorem tsum_bq_eq_tsum_scales (E : Set ℝ) :
    ∑' I : DyadicInterval, ENNReal.ofReal (bq E I) =
      ∑' k : ℤ, ∑' I : Tile1 (k + 1), ENNReal.ofReal (bq E I.1) := by
  calc ∑' I : DyadicInterval, ENNReal.ofReal (bq E I)
      = ∑' x : (Σ k : ℤ, Tile1 k), ENNReal.ofReal (bq E x.2.1) :=
        ((Equiv.sigmaFiberEquiv DyadicInterval.scale).tsum_eq fun I => ENNReal.ofReal (bq E I)).symm
    _ = ∑' k : ℤ, ∑' I : Tile1 k, ENNReal.ofReal (bq E I.1) := ENNReal.tsum_sigma' _
    _ = ∑' k : ℤ, ∑' I : Tile1 (k + 1), ENNReal.ofReal (bq E I.1) :=
        ((Equiv.addRight (1 : ℤ)).tsum_eq fun k => ∑' I : Tile1 k, ENNReal.ofReal (bq E I.1)).symm

/-- **Corollary 5.13**, in the form `∫_E (S_d 1_E)² = |E| / 3`. -/
theorem lintegral_dyadicSqFunSq_eq_div_three {E : Set ℝ} (hE : MeasurableSet E)
    (hfin : volume E ≠ ∞) :
    ∫⁻ x in E, dyadicSqFunSq (E.indicator 1) x = ENNReal.ofReal ((volume E).toReal / 3) := by
  -- (the nonnegativity facts are stated separately: passing the lambda inline to
  -- `HasSum.nonneg` makes elaboration time out)
  have hnnT : ∀ (k : ℤ) (I : Tile1 (k + 1)), 0 ≤ bq E I.1 := fun k I => bq_nonneg E I.1
  have htile : ∀ k : ℤ,
      HasSum (fun I : Tile1 (k + 1) => bq E I.1) ((Phi3 E k - Phi3 E (k + 1)) / 3) := fun k => by
    have h := hasSum_tile1_bq hE hfin (k + 1)
    rwa [add_sub_cancel_right] at h
  have hdiff := (hasSum_Phi3_diff hE hfin).div_const 3
  have hdnn : ∀ k : ℤ, 0 ≤ (Phi3 E k - Phi3 E (k + 1)) / 3 := fun k => (htile k).nonneg (hnnT k)
  have hscale : ∀ k : ℤ, ∑' I : Tile1 (k + 1), ENNReal.ofReal (bq E I.1) =
      ENNReal.ofReal ((Phi3 E k - Phi3 E (k + 1)) / 3) := fun k => by
    rw [← (htile k).tsum_eq, ENNReal.ofReal_tsum_of_nonneg (hnnT k) (htile k).summable]
  rw [lintegral_dyadicSqFunSq_indicator]
  change ∑' I : DyadicInterval, ENNReal.ofReal (bq E I) = _
  rw [tsum_bq_eq_tsum_scales, tsum_congr hscale,
    ← ENNReal.ofReal_tsum_of_nonneg hdnn hdiff.summable, hdiff.tsum_eq]

end SFBelow.OneParameter
