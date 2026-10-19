import SFBelow.Heat.Semigroup

/-!
# Limits of `Φ(s, t) = ∫ Ψ(u)` (Section 6)

`Φ → 0` as a heat time tends to infinity, `u → 1_V` in `L¹`, and `Φ → Ψ(1) |V|` as both heat
times tend to `0`.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal Real

noncomputable section

namespace SFBelow
namespace Heat

theorem h3_heat_tail_pointwise {s δ : ℝ} (hs : 0 < s) (hδ : 0 ≤ δ) {z : ℝ} (hz : δ ≤ |z|) :
    heat s z ≤ Real.sqrt 2 * Real.exp (-(δ ^ 2) / (8 * s)) * heat (2 * s) z := by
  rw [heat_eq hs, heat_eq (by positivity)]
  have h1 : (4 * π * (2 * s)) ^ (-(1 / 2 : ℝ)) = (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (4 * π * s) ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.mul_rpow (by norm_num) (by positivity)]
    congr 1; ring
  have h2 : Real.sqrt 2 * (2 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by norm_num)]
    norm_num
  have h3 : Real.exp (-(z ^ 2) / (4 * s)) ≤ Real.exp (-(δ ^ 2) / (8 * s)) * Real.exp (-(z ^ 2) / (8 * s)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have : δ ^ 2 ≤ z ^ 2 := by
      calc δ ^ 2 ≤ |z| ^ 2 := pow_le_pow_left₀ hδ hz 2
        _ = z ^ 2 := sq_abs z
    rw [← add_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  rw [h1]
  have h4 : 0 ≤ (4 * π * s) ^ (-(1 / 2 : ℝ)) := by positivity
  calc (4 * π * s) ^ (-(1 / 2 : ℝ)) * Real.exp (-(z ^ 2) / (4 * s))
      ≤ (4 * π * s) ^ (-(1 / 2 : ℝ)) * (Real.exp (-(δ ^ 2) / (8 * s)) * Real.exp (-(z ^ 2) / (8 * s))) :=
        mul_le_mul_of_nonneg_left h3 h4
    _ = (Real.sqrt 2 * (2 : ℝ) ^ (-(1 / 2 : ℝ))) * ((4 * π * s) ^ (-(1 / 2 : ℝ)) *
          (Real.exp (-(δ ^ 2) / (8 * s)) * Real.exp (-(z ^ 2) / (8 * s)))) := by rw [h2, one_mul]
    _ = _ := by ring_nf

theorem h3_measurableSet_tail (δ : ℝ) : MeasurableSet {z : ℝ | δ ≤ |z|} :=
  measurableSet_le measurable_const measurable_abs

/-- The Gaussian mass outside `[-δ, δ]`. -/
theorem h3_heat_tail {s δ : ℝ} (hs : 0 < s) (hδ : 0 ≤ δ) :
    ∫⁻ z, {z : ℝ | δ ≤ |z|}.indicator (fun z => ENNReal.ofReal (heat s z)) z ≤
      ENNReal.ofReal (Real.sqrt 2 * Real.exp (-(δ ^ 2) / (8 * s))) := by
  have hint : Integrable (fun z => Real.sqrt 2 * Real.exp (-(δ ^ 2) / (8 * s)) * heat (2 * s) z) :=
    (integrable_heatD 0 (by positivity)).const_mul _
  calc ∫⁻ z, {z : ℝ | δ ≤ |z|}.indicator (fun z => ENNReal.ofReal (heat s z)) z
      ≤ ∫⁻ z, ENNReal.ofReal (Real.sqrt 2 * Real.exp (-(δ ^ 2) / (8 * s)) * heat (2 * s) z) := by
        refine lintegral_mono fun z => ?_
        by_cases hz : δ ≤ |z|
        · rw [indicator_of_mem (show z ∈ {z : ℝ | δ ≤ |z|} from hz)]
          exact ENNReal.ofReal_le_ofReal (h3_heat_tail_pointwise hs hδ hz)
        · rw [indicator_of_notMem (show z ∉ {z : ℝ | δ ≤ |z|} from hz)]
          exact zero_le
    _ = ENNReal.ofReal (∫ z, Real.sqrt 2 * Real.exp (-(δ ^ 2) / (8 * s)) * heat (2 * s) z) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint]
        exact Eventually.of_forall fun z => by
          have := heat_pos (by positivity : 0 < 2 * s) z
          positivity
    _ = _ := by rw [integral_const_mul, integral_heat (by positivity), mul_one]

/-- The tail mass tends to `0` as `s → 0⁺`. -/
theorem h3_tendsto_tail {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun s : ℝ => Real.sqrt 2 * Real.exp (-(δ ^ 2) / (8 * s))) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun s : ℝ => -(δ ^ 2) / (8 * s)) (𝓝[>] 0) atBot := by
    have h2 : Tendsto (fun s : ℝ => (8 * s)⁻¹) (𝓝[>] 0) atTop := by
      refine tendsto_inv_nhdsGT_zero.comp ?_
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have := ((by fun_prop : Continuous fun s : ℝ => 8 * s).tendsto (0 : ℝ)).mono_left
          (nhdsWithin_le_nhds (s := Ioi 0))
        simpa using this
      · filter_upwards [self_mem_nhdsWithin] with s hs
        exact mul_pos (by norm_num : (0:ℝ) < 8) hs
    have h3 := h2.const_mul_atTop (by positivity : (0 : ℝ) < δ ^ 2)
    have h4 := tendsto_neg_atTop_atBot.comp h3
    refine h4.congr fun s => ?_
    simp only [Function.comp]
    ring
  have := (Real.tendsto_exp_atBot.comp h1).const_mul (Real.sqrt 2)
  simpa using this


variable {V : Set (ℝ × ℝ)} (hV : MeasurableSet V) (hfin : volume V ≠ ∞)
include hV hfin


theorem h3_integrable_indicator : Integrable (V.indicator (1 : ℝ × ℝ → ℝ)) :=
  (integrable_indicator_iff hV).2 (integrableOn_const (by simpa using hfin))

omit hV hfin in
theorem h3_enorm_sub_le (a b c : ℝ) : ‖a - c‖ₑ ≤ ‖a - b‖ₑ + ‖b - c‖ₑ := by
  rw [← edist_eq_enorm_sub, ← edist_eq_enorm_sub, ← edist_eq_enorm_sub]
  exact edist_triangle a b c

/-- Continuity of translation in `L¹` at `0`, for `1_V`. -/
theorem h3_translate_small {η : ℝ} (hη : 0 < η) : ∃ δ > 0, ∀ z : ℝ × ℝ, ‖z‖ < δ →
    ∫⁻ x, ‖V.indicator (1 : ℝ × ℝ → ℝ) (x - z) - V.indicator 1 x‖ₑ ≤ ENNReal.ofReal η := by
  set f : ℝ × ℝ → ℝ := V.indicator 1 with hfdef
  have hf : Integrable f := h3_integrable_indicator hV hfin
  have hfm : Measurable f := measurable_const.indicator hV
  obtain ⟨g, hgs, hfg, hgc, hgi⟩ := hf.exists_hasCompactSupport_integral_sub_le
    (show (0 : ℝ) < η / 4 by positivity)
  have hgm : Measurable g := hgc.measurable
  set S := Metric.cthickening 1 (tsupport g) with hSdef
  have hSc : IsCompact S := (hgs : IsCompact (tsupport g)).cthickening
  have hSfin : volume S ≠ ∞ := hSc.measure_lt_top.ne
  set ε' : ℝ := η / (2 * ((volume S).toReal + 1)) with hε'
  have hε'pos : 0 < ε' := by positivity
  obtain ⟨δ₀, hδ₀, hunif⟩ := Metric.uniformContinuous_iff.1
    (hgs.uniformContinuous_of_continuous hgc) ε' hε'pos
  refine ⟨min δ₀ 1, lt_min hδ₀ one_pos, fun z hz => ?_⟩
  have hzδ : ‖z‖ < δ₀ := hz.trans_le (min_le_left _ _)
  have hz1 : ‖z‖ ≤ 1 := (hz.trans_le (min_le_right _ _)).le
  -- the three pieces
  have hA : ∫⁻ x, ‖f (x - z) - g (x - z)‖ₑ ≤ ENNReal.ofReal (η / 4) := by
    rw [lintegral_sub_right_eq_self (fun x => ‖f x - g x‖ₑ) z]
    have := ofReal_integral_norm_eq_lintegral_enorm (hf.sub hgi)
    simp only [Pi.sub_apply] at this
    rw [← this]
    exact ENNReal.ofReal_le_ofReal hfg
  have hC : ∫⁻ x, ‖g x - f x‖ₑ ≤ ENNReal.ofReal (η / 4) := by
    simp_rw [← enorm_neg (g _ - f _), neg_sub]
    have := ofReal_integral_norm_eq_lintegral_enorm (hf.sub hgi)
    simp only [Pi.sub_apply] at this
    rw [← this]
    exact ENNReal.ofReal_le_ofReal hfg
  have hB : ∫⁻ x, ‖g (x - z) - g x‖ₑ ≤ ENNReal.ofReal (η / 2) := by
    calc ∫⁻ x, ‖g (x - z) - g x‖ₑ ≤ ∫⁻ x, S.indicator (fun _ => ENNReal.ofReal ε') x := by
          refine lintegral_mono fun x => ?_
          by_cases hx : x ∈ S
          · rw [indicator_of_mem hx, Real.enorm_eq_ofReal_abs]
            refine ENNReal.ofReal_le_ofReal ?_
            have := hunif (a := x - z) (b := x) (by simpa [dist_eq_norm] using hzδ)
            rw [Real.dist_eq] at this
            exact this.le
          · rw [indicator_of_notMem hx]
            have h1 : g x = 0 := by
              apply image_eq_zero_of_notMem_tsupport
              exact fun h => hx (Metric.self_subset_cthickening _ h)
            have h2 : g (x - z) = 0 := by
              apply image_eq_zero_of_notMem_tsupport
              intro h
              apply hx
              refine Metric.mem_cthickening_of_dist_le x (x - z) 1 _ h ?_
              simpa [dist_eq_norm] using hz1
            simp [h1, h2]
      _ = ENNReal.ofReal ε' * volume S := by
          rw [lintegral_indicator_const hSc.measurableSet]
      _ ≤ ENNReal.ofReal (η / 2) := by
          rw [← ENNReal.ofReal_toReal hSfin, ← ENNReal.ofReal_mul hε'pos.le]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [hε', div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          have : 0 ≤ (volume S).toReal := ENNReal.toReal_nonneg
          nlinarith
  calc ∫⁻ x, ‖f (x - z) - f x‖ₑ
      ≤ ∫⁻ x, (‖f (x - z) - g (x - z)‖ₑ + ‖g (x - z) - g x‖ₑ + ‖g x - f x‖ₑ) := by
        refine lintegral_mono fun x => ?_
        calc ‖f (x - z) - f x‖ₑ ≤ ‖f (x - z) - g x‖ₑ + ‖g x - f x‖ₑ := h3_enorm_sub_le _ _ _
          _ ≤ ‖f (x - z) - g (x - z)‖ₑ + ‖g (x - z) - g x‖ₑ + ‖g x - f x‖ₑ :=
            add_le_add (h3_enorm_sub_le (f (x - z)) (g (x - z)) (g x)) le_rfl
    _ = (∫⁻ x, ‖f (x - z) - g (x - z)‖ₑ) + (∫⁻ x, ‖g (x - z) - g x‖ₑ) + ∫⁻ x, ‖g x - f x‖ₑ := by
        have hm1 : Measurable fun x : ℝ × ℝ => ‖f (x - z) - g (x - z)‖ₑ :=
          ((hfm.comp (measurable_id.sub_const z)).sub (hgm.comp (measurable_id.sub_const z))).enorm
        have hm2 : Measurable fun x : ℝ × ℝ => ‖g (x - z) - g x‖ₑ :=
          ((hgm.comp (measurable_id.sub_const z)).sub hgm).enorm
        rw [lintegral_add_left (f := fun x => ‖f (x - z) - g (x - z)‖ₑ + ‖g (x - z) - g x‖ₑ)
          (hm1.add hm2), lintegral_add_left hm1]
    _ ≤ ENNReal.ofReal (η / 4) + ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 4) :=
        add_le_add (add_le_add hA hB) hC
    _ = ENNReal.ofReal η := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring



/-- The two-dimensional heat kernel. -/
def h3_K (s t : ℝ) (z : ℝ × ℝ) : ℝ := heat s z.1 * heat t z.2

omit hV hfin in
theorem h3_K_nonneg {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (z : ℝ × ℝ) : 0 ≤ h3_K s t z :=
  mul_nonneg (heat_pos hs _).le (heat_pos ht _).le

omit hV hfin in
theorem h3_K_measurable {s t : ℝ} (hs : 0 < s) (ht : 0 < t) : Measurable (h3_K s t) :=
  ((continuous_heatD 0 hs).comp continuous_fst).measurable.mul
    ((continuous_heatD 0 ht).comp continuous_snd).measurable

omit hV hfin in
theorem h3_K_integrable {s t : ℝ} (hs : 0 < s) (ht : 0 < t) : Integrable (h3_K s t) :=
  (integrable_heatD 0 hs).mul_prod (integrable_heatD 0 ht)

omit hV hfin in
theorem h3_integral_K {s t : ℝ} (hs : 0 < s) (ht : 0 < t) : ∫ z, h3_K s t z = 1 := by
  have := integral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)) (heat s) (heat t)
  refine this.trans ?_
  rw [integral_heat hs, integral_heat ht, one_mul]

omit hV hfin in
theorem h3_lintegral_K {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    ∫⁻ z, ENNReal.ofReal (h3_K s t z) = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal (h3_K_integrable hs ht)
    (Eventually.of_forall (h3_K_nonneg hs ht)), h3_integral_K hs ht, ENNReal.ofReal_one]

omit hV hfin in
theorem h3_abs_indicator_le (x : ℝ × ℝ) : ‖V.indicator (1 : ℝ × ℝ → ℝ) x‖ ≤ 1 := by
  refine (norm_indicator_le_norm_self _ _).trans ?_
  simp

omit hfin in
/-- `u(x) - 1_V(x) = ∫ K(z) (1_V(x - z) - 1_V(x)) dz`. -/
theorem h3_D_sub {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x : ℝ × ℝ) :
    D V 0 0 s t x - V.indicator 1 x =
      ∫ z, h3_K s t z * (V.indicator (1 : ℝ × ℝ → ℝ) (x - z) - V.indicator 1 x) := by
  have hfm : Measurable (V.indicator (1 : ℝ × ℝ → ℝ)) := measurable_const.indicator hV
  have h1 : D V 0 0 s t x = ∫ z, h3_K s t z * V.indicator (1 : ℝ × ℝ → ℝ) (x - z) := by
    rw [← integral_sub_left_eq_self (fun z => h3_K s t z * V.indicator (1 : ℝ × ℝ → ℝ) (x - z))
      volume x]
    simp only [D, h3_K, Prod.fst_sub, Prod.snd_sub, sub_sub_cancel]
  have hi1 : Integrable (fun z => h3_K s t z * V.indicator (1 : ℝ × ℝ → ℝ) (x - z)) := by
    refine (h3_K_integrable hs ht).mono' ((h3_K_measurable hs ht).mul
      (hfm.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    rw [norm_mul, Real.norm_of_nonneg (h3_K_nonneg hs ht z)]
    exact mul_le_of_le_one_right (h3_K_nonneg hs ht z) (h3_abs_indicator_le _)
  have hi2 : Integrable (fun z => h3_K s t z * V.indicator (1 : ℝ × ℝ → ℝ) x) :=
    (h3_K_integrable hs ht).mul_const _
  rw [h1, ← sub_eq_zero]
  have : (∫ z, h3_K s t z * (V.indicator (1 : ℝ × ℝ → ℝ) (x - z) - V.indicator 1 x)) =
      (∫ z, h3_K s t z * V.indicator (1 : ℝ × ℝ → ℝ) (x - z)) -
        ∫ z, h3_K s t z * V.indicator (1 : ℝ × ℝ → ℝ) x := by
    rw [← integral_sub hi1 hi2]
    congr 1; ext z; ring
  rw [this, integral_mul_const, h3_integral_K hs ht, one_mul]
  ring

omit hfin in
theorem h3_enorm_D_sub {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x : ℝ × ℝ) :
    ‖D V 0 0 s t x - V.indicator 1 x‖ₑ ≤
      ∫⁻ z, ENNReal.ofReal (h3_K s t z) *
        ‖V.indicator (1 : ℝ × ℝ → ℝ) (x - z) - V.indicator 1 x‖ₑ := by
  rw [h3_D_sub hV hs ht x]
  refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
  congr 1; ext z
  rw [enorm_mul, Real.enorm_of_nonneg (h3_K_nonneg hs ht z)]

/-- The translation modulus `T(z) = ∫ |1_V(x - z) - 1_V(x)| dx`. -/
def h3_T (V : Set (ℝ × ℝ)) (z : ℝ × ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ‖V.indicator (1 : ℝ × ℝ → ℝ) (x - z) - V.indicator 1 x‖ₑ

omit hfin in
theorem h3_lintegral_le {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    ∫⁻ x, ‖D V 0 0 s t x - V.indicator 1 x‖ₑ ≤ ∫⁻ z, ENNReal.ofReal (h3_K s t z) * h3_T V z := by
  have hfm : Measurable (V.indicator (1 : ℝ × ℝ → ℝ)) := measurable_const.indicator hV
  refine (lintegral_mono fun x => h3_enorm_D_sub hV hs ht x).trans (le_of_eq ?_)
  have hm : Measurable (Function.uncurry fun (x z : ℝ × ℝ) => ENNReal.ofReal (h3_K s t z) *
      ‖V.indicator (1 : ℝ × ℝ → ℝ) (x - z) - V.indicator 1 x‖ₑ) :=
    ((h3_K_measurable hs ht).comp measurable_snd).ennreal_ofReal.mul
      ((hfm.comp (measurable_fst.sub measurable_snd)).sub (hfm.comp measurable_fst)).enorm
  rw [lintegral_lintegral_swap hm.aemeasurable]
  congr 1; ext z
  rw [h3_T, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

omit hfin in
theorem h3_lintegral_enorm_indicator : ∫⁻ x, ‖V.indicator (1 : ℝ × ℝ → ℝ) x‖ₑ = volume V := by
  have : ∀ x, ‖V.indicator (1 : ℝ × ℝ → ℝ) x‖ₑ = V.indicator (fun _ => (1 : ℝ≥0∞)) x := by
    intro x
    by_cases hx : x ∈ V <;> simp [hx]
  simp_rw [this]
  rw [lintegral_indicator_const hV, one_mul]

omit hfin in
theorem h3_T_le (z : ℝ × ℝ) : h3_T V z ≤ 2 * volume V := by
  have hfm : Measurable (V.indicator (1 : ℝ × ℝ → ℝ)) := measurable_const.indicator hV
  calc h3_T V z ≤ ∫⁻ x, (‖V.indicator (1 : ℝ × ℝ → ℝ) (x - z)‖ₑ + ‖V.indicator (1 : ℝ × ℝ → ℝ) x‖ₑ) :=
        lintegral_mono fun x => enorm_sub_le
    _ = (∫⁻ x, ‖V.indicator (1 : ℝ × ℝ → ℝ) (x - z)‖ₑ) + ∫⁻ x, ‖V.indicator (1 : ℝ × ℝ → ℝ) x‖ₑ :=
        lintegral_add_left (hfm.comp (measurable_id.sub_const z)).enorm _
    _ = 2 * volume V := by
        rw [lintegral_sub_right_eq_self (fun x => ‖V.indicator (1 : ℝ × ℝ → ℝ) x‖ₑ) z,
          h3_lintegral_enorm_indicator hV, two_mul]



omit hV hfin in
theorem h3_lintegral_K_one {s : ℝ} (hs : 0 < s) : ∫⁻ w, ENNReal.ofReal (heat s w) = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_heatD 0 hs)
    (Eventually.of_forall fun w => (heat_pos hs w).le), integral_heat hs, ENNReal.ofReal_one]

omit hV hfin in
/-- The mass of `K_{s,t}` where `δ ≤ |z₁|`. -/
theorem h3_tail_prod_1 {s t δ : ℝ} (hs : 0 < s) (ht : 0 < t) (hδ : 0 ≤ δ) :
    ∫⁻ z : ℝ × ℝ, ENNReal.ofReal (h3_K s t z) * {w : ℝ | δ ≤ |w|}.indicator (fun _ => (1 : ℝ≥0∞)) z.1 ≤
      ENNReal.ofReal (Real.sqrt 2 * Real.exp (-(δ ^ 2) / (8 * s))) := by
  have hpt : ∀ z : ℝ × ℝ, ENNReal.ofReal (h3_K s t z) *
      {w : ℝ | δ ≤ |w|}.indicator (fun _ => (1 : ℝ≥0∞)) z.1 =
      {w : ℝ | δ ≤ |w|}.indicator (fun w => ENNReal.ofReal (heat s w)) z.1 *
        ENNReal.ofReal (heat t z.2) := by
    intro z
    by_cases hz : z.1 ∈ {w : ℝ | δ ≤ |w|}
    · rw [indicator_of_mem hz, indicator_of_mem hz, mul_one, h3_K,
        ENNReal.ofReal_mul (heat_pos hs _).le]
    · rw [indicator_of_notMem hz, indicator_of_notMem hz, mul_zero, zero_mul]
  simp_rw [hpt]
  have := lintegral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    (f := {w : ℝ | δ ≤ |w|}.indicator (fun w => ENNReal.ofReal (heat s w)))
    (g := fun w => ENNReal.ofReal (heat t w))
    ((continuous_heatD 0 hs).measurable.ennreal_ofReal.indicator (h3_measurableSet_tail δ)).aemeasurable
    (continuous_heatD 0 ht).measurable.ennreal_ofReal.aemeasurable
  refine this.trans_le ?_
  rw [h3_lintegral_K_one ht, mul_one]
  exact h3_heat_tail hs hδ

omit hV hfin in
theorem h3_tail_prod_2 {s t δ : ℝ} (hs : 0 < s) (ht : 0 < t) (hδ : 0 ≤ δ) :
    ∫⁻ z : ℝ × ℝ, ENNReal.ofReal (h3_K s t z) * {w : ℝ | δ ≤ |w|}.indicator (fun _ => (1 : ℝ≥0∞)) z.2 ≤
      ENNReal.ofReal (Real.sqrt 2 * Real.exp (-(δ ^ 2) / (8 * t))) := by
  have hpt : ∀ z : ℝ × ℝ, ENNReal.ofReal (h3_K s t z) *
      {w : ℝ | δ ≤ |w|}.indicator (fun _ => (1 : ℝ≥0∞)) z.2 =
      ENNReal.ofReal (heat s z.1) *
        {w : ℝ | δ ≤ |w|}.indicator (fun w => ENNReal.ofReal (heat t w)) z.2 := by
    intro z
    by_cases hz : z.2 ∈ {w : ℝ | δ ≤ |w|}
    · rw [indicator_of_mem hz, indicator_of_mem hz, mul_one, h3_K,
        ENNReal.ofReal_mul (heat_pos hs _).le]
    · rw [indicator_of_notMem hz, indicator_of_notMem hz, mul_zero, mul_zero]
  simp_rw [hpt]
  have := lintegral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    (f := fun w => ENNReal.ofReal (heat s w))
    (g := {w : ℝ | δ ≤ |w|}.indicator (fun w => ENNReal.ofReal (heat t w)))
    (continuous_heatD 0 hs).measurable.ennreal_ofReal.aemeasurable
    ((continuous_heatD 0 ht).measurable.ennreal_ofReal.indicator (h3_measurableSet_tail δ)).aemeasurable
  refine this.trans_le ?_
  rw [h3_lintegral_K_one hs, one_mul]
  exact h3_heat_tail ht hδ

/-- The main estimate: `∫ |u - 1_V| ≤ η + 2|V| (tail(s) + tail(t))` if `T ≤ η` on `‖z‖ < δ`. -/
theorem h3_main_bound {s t : ℝ} (hs : 0 < s) (ht : 0 < t) {δ η : ℝ} (hδ : 0 < δ)
    (hT : ∀ z : ℝ × ℝ, ‖z‖ < δ → h3_T V z ≤ ENNReal.ofReal η) :
    ∫⁻ x, ‖D V 0 0 s t x - V.indicator 1 x‖ₑ ≤
      ENNReal.ofReal η + 2 * volume V * (ENNReal.ofReal (Real.sqrt 2 * Real.exp (-(δ ^ 2) / (8 * s))) +
        ENNReal.ofReal (Real.sqrt 2 * Real.exp (-(δ ^ 2) / (8 * t)))) := by
  set I : ℝ → ℝ≥0∞ := {w : ℝ | δ ≤ |w|}.indicator (fun _ => (1 : ℝ≥0∞)) with hI
  have hIm : Measurable I := measurable_const.indicator (h3_measurableSet_tail δ)
  have hKm : Measurable fun z => ENNReal.ofReal (h3_K s t z) := (h3_K_measurable hs ht).ennreal_ofReal
  have hpt : ∀ z : ℝ × ℝ, h3_T V z ≤ ENNReal.ofReal η + 2 * volume V * (I z.1 + I z.2) := by
    intro z
    by_cases hz : ‖z‖ < δ
    · exact (hT z hz).trans le_self_add
    · have h1 : 1 ≤ I z.1 + I z.2 := by
        rw [not_lt, Prod.norm_def, le_max_iff] at hz
        rcases hz with hz | hz
        · rw [hI, indicator_of_mem (show z.1 ∈ {w : ℝ | δ ≤ |w|} from hz)]
          exact le_self_add
        · rw [hI, indicator_of_mem (show z.2 ∈ {w : ℝ | δ ≤ |w|} from hz)]
          exact le_add_self
      calc h3_T V z ≤ 2 * volume V := h3_T_le hV z
        _ = 2 * volume V * 1 := (mul_one _).symm
        _ ≤ 2 * volume V * (I z.1 + I z.2) := mul_le_mul' le_rfl h1
        _ ≤ _ := le_add_self
  have hTm : Measurable (h3_T V) := by
    have hfm : Measurable (V.indicator (1 : ℝ × ℝ → ℝ)) := measurable_const.indicator hV
    exact Measurable.lintegral_prod_right'
      (f := fun p : (ℝ × ℝ) × (ℝ × ℝ) => ‖V.indicator (1 : ℝ × ℝ → ℝ) (p.2 - p.1) - V.indicator 1 p.2‖ₑ)
      ((hfm.comp (measurable_snd.sub measurable_fst)).sub (hfm.comp measurable_snd)).enorm
  calc ∫⁻ x, ‖D V 0 0 s t x - V.indicator 1 x‖ₑ
      ≤ ∫⁻ z, ENNReal.ofReal (h3_K s t z) * h3_T V z := h3_lintegral_le hV hs ht
    _ ≤ ∫⁻ z, (ENNReal.ofReal η * ENNReal.ofReal (h3_K s t z) +
          2 * volume V * (ENNReal.ofReal (h3_K s t z) * I z.1 + ENNReal.ofReal (h3_K s t z) * I z.2)) := by
        refine lintegral_mono fun z => ?_
        calc ENNReal.ofReal (h3_K s t z) * h3_T V z
            ≤ ENNReal.ofReal (h3_K s t z) * (ENNReal.ofReal η + 2 * volume V * (I z.1 + I z.2)) :=
              mul_le_mul' le_rfl (hpt z)
          _ = _ := by ring
    _ = ENNReal.ofReal η * (∫⁻ z, ENNReal.ofReal (h3_K s t z)) +
          2 * volume V * ((∫⁻ z, ENNReal.ofReal (h3_K s t z) * I z.1) +
            ∫⁻ z, ENNReal.ofReal (h3_K s t z) * I z.2) := by
        have h2V : 2 * volume V ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofNat_ne_top hfin
        rw [lintegral_add_left (f := fun z => ENNReal.ofReal η * ENNReal.ofReal (h3_K s t z))
          (hKm.const_mul _),
          lintegral_const_mul' _ (fun z => ENNReal.ofReal (h3_K s t z)) ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ (fun z => ENNReal.ofReal (h3_K s t z) * I z.1 +
            ENNReal.ofReal (h3_K s t z) * I z.2) h2V,
          lintegral_add_left (f := fun z => ENNReal.ofReal (h3_K s t z) * I z.1)
            (hKm.mul (hIm.comp measurable_fst))]
    _ ≤ _ := by
        rw [h3_lintegral_K hs ht, mul_one]
        exact add_le_add le_rfl (mul_le_mul' le_rfl (add_le_add (h3_tail_prod_1 hs ht hδ.le)
          (h3_tail_prod_2 hs ht hδ.le)))

theorem h3_integral_abs_eq {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    ∫ x, |D V 0 0 s t x - V.indicator 1 x| = (∫⁻ x, ‖D V 0 0 s t x - V.indicator 1 x‖ₑ).toReal := by
  have hfm : Measurable (V.indicator (1 : ℝ × ℝ → ℝ)) := measurable_const.indicator hV
  rw [integral_eq_lintegral_of_nonneg_ae (f := fun x => |D V 0 0 s t x - V.indicator 1 x|)
    (Eventually.of_forall fun x => abs_nonneg _)
    ((continuous_D hV hfin 0 0 hs ht).measurable.sub hfm).abs.aestronglyMeasurable]
  simp_rw [← Real.enorm_eq_ofReal_abs]

theorem h3_integral_abs_le {s t : ℝ} (hs : 0 < s) (ht : 0 < t) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 ≤ η)
    (hT : ∀ z : ℝ × ℝ, ‖z‖ < δ → h3_T V z ≤ ENNReal.ofReal η) :
    ∫ x, |D V 0 0 s t x - V.indicator 1 x| ≤
      η + 2 * (volume V).toReal * (Real.sqrt 2 * Real.exp (-(δ ^ 2) / (8 * s)) +
        Real.sqrt 2 * Real.exp (-(δ ^ 2) / (8 * t))) := by
  rw [h3_integral_abs_eq hV hfin hs ht]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  refine (h3_main_bound hV hfin hs ht hδ hT).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_add hη (by positivity),
    ENNReal.ofReal_mul (p := 2 * (volume V).toReal) (by positivity),
    ENNReal.ofReal_mul (p := 2) zero_le_two, ENNReal.ofReal_toReal hfin, ENNReal.ofReal_ofNat,
    ENNReal.ofReal_add (by positivity) (by positivity)]

theorem tendsto_D_zero_L1 :
    Tendsto (fun p : ℝ × ℝ => ∫ x, |D V 0 0 p.1 p.2 x - V.indicator 1 x|)
      (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hT⟩ := h3_translate_small hV hfin (show (0 : ℝ) < ε / 2 by positivity)
  set c : ℝ := ε / (8 * ((volume V).toReal + 1)) with hc
  have hcpos : 0 < c := by positivity
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s ∧ Real.sqrt 2 * Real.exp (-(δ ^ 2) / (8 * s)) < c :=
    (eventually_mem_nhdsWithin (s := Ioi (0 : ℝ))).and
      ((h3_tendsto_tail hδ).eventually (gt_mem_nhds hcpos))
  filter_upwards [hev.prod_mk hev] with p hp
  obtain ⟨⟨hs, hs'⟩, ⟨ht, ht'⟩⟩ := hp
  have hle := h3_integral_abs_le hV hfin hs ht hδ (by positivity) hT
  have h0 : 0 ≤ ∫ x, |D V 0 0 p.1 p.2 x - V.indicator 1 x| := integral_nonneg fun _ => abs_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]
  have hv : 0 ≤ (volume V).toReal := ENNReal.toReal_nonneg
  have hkey : 2 * (volume V).toReal * (Real.sqrt 2 * Real.exp (-(δ ^ 2) / (8 * p.1)) +
      Real.sqrt 2 * Real.exp (-(δ ^ 2) / (8 * p.2))) ≤ 4 * (volume V).toReal * c := by
    nlinarith
  have hc2 : 4 * (volume V).toReal * c < ε / 2 := by
    rw [hc, mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  linarith



/-! ### Limits of `Φ` at infinity -/

variable {Ψ : ℝ → ℝ}

theorem h3_continuous_Psi_D (hcont : ContinuousOn Ψ (Icc 0 1)) {s t : ℝ} (hs : 0 < s)
    (ht : 0 < t) : Continuous (fun x => Ψ (D V 0 0 s t x)) :=
  hcont.comp_continuous (continuous_D hV hfin 0 0 hs ht) fun x =>
    ⟨D_zero_nonneg hV hfin hs ht x, D_zero_le_one hV hfin hs ht x⟩

theorem h3_integrable_Psi_D (hΨ0 : ∀ y ∈ Icc (0 : ℝ) 1, 0 ≤ Ψ y)
    (hΨ : ∀ M ∈ Ioc (0 : ℝ) 1, ∀ y ∈ Icc 0 M, Ψ y ≤ Ψ M / M * y) (hcont : ContinuousOn Ψ (Icc 0 1))
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) : Integrable (fun x => Ψ (D V 0 0 s t x)) := by
  refine ((integrable_D hV hfin 0 0 hs ht).const_mul (Ψ 1 / 1)).mono'
    (h3_continuous_Psi_D hV hfin hcont hs ht).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  have hx : D V 0 0 s t x ∈ Icc (0 : ℝ) 1 :=
    ⟨D_zero_nonneg hV hfin hs ht x, D_zero_le_one hV hfin hs ht x⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (hΨ0 _ hx)]
  exact hΨ 1 ⟨one_pos, le_rfl⟩ _ hx

/-- `0 ≤ Φ(s,t) ≤ Ψ(M)/M · |V|` whenever `u ≤ M ≤ 1`. -/
theorem h3_Phi_le (hΨ0 : ∀ y ∈ Icc (0 : ℝ) 1, 0 ≤ Ψ y)
    (hΨ : ∀ M ∈ Ioc (0 : ℝ) 1, ∀ y ∈ Icc 0 M, Ψ y ≤ Ψ M / M * y) (hcont : ContinuousOn Ψ (Icc 0 1))
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) {M : ℝ} (hM : M ∈ Ioc (0 : ℝ) 1)
    (hle : (4 * π * s) ^ (-(1 / 2 : ℝ)) * (4 * π * t) ^ (-(1 / 2 : ℝ)) * (volume V).toReal ≤ M) :
    0 ≤ Phi Ψ V s t ∧ Phi Ψ V s t ≤ Ψ M / M * (volume V).toReal := by
  constructor
  · exact integral_nonneg fun x => hΨ0 _ ⟨D_zero_nonneg hV hfin hs ht x, D_zero_le_one hV hfin hs ht x⟩
  · unfold Phi
    rw [← integral_D_zero hV hfin hs ht, ← integral_const_mul]
    refine integral_mono (h3_integrable_Psi_D hV hfin hΨ0 hΨ hcont hs ht)
      ((integrable_D hV hfin 0 0 hs ht).const_mul _) fun x => ?_
    exact hΨ M hM _ ⟨D_zero_nonneg hV hfin hs ht x, (D_zero_le hV hfin hs ht x).trans hle⟩

theorem h3_tendsto_aux (hΨ0 : ∀ y ∈ Icc (0 : ℝ) 1, 0 ≤ Ψ y)
    (hΨ : ∀ M ∈ Ioc (0 : ℝ) 1, ∀ y ∈ Icc 0 M, Ψ y ≤ Ψ M / M * y)
    (hlim : Tendsto (fun M => Ψ M / M) (𝓝[>] 0) (𝓝 0)) (hcont : ContinuousOn Ψ (Icc 0 1))
    {ι : Type*} {l : Filter ι} {s t : ι → ℝ} (hs : ∀ᶠ i in l, 0 < s i) (ht : ∀ᶠ i in l, 0 < t i)
    {M : ι → ℝ} (hM0 : ∀ᶠ i in l, 0 < M i) (hMlim : Tendsto M l (𝓝 0))
    (hle : ∀ᶠ i in l, (4 * π * s i) ^ (-(1 / 2 : ℝ)) * (4 * π * t i) ^ (-(1 / 2 : ℝ)) *
      (volume V).toReal ≤ M i) :
    Tendsto (fun i => Phi Ψ V (s i) (t i)) l (𝓝 0) := by
  have hM1 : ∀ᶠ i in l, M i ≤ 1 := (hMlim.eventually_lt_const one_pos).mono fun i h => h.le
  have h1 : Tendsto (fun i => Ψ (M i) / M i * (volume V).toReal) l (𝓝 0) := by
    have := (hlim.comp (tendsto_nhdsWithin_iff.2 ⟨hMlim, hM0⟩)).mul_const (volume V).toReal
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
  · filter_upwards [hs, ht, hM0, hM1, hle] with i hs ht hM0 hM1 hle
    exact (h3_Phi_le hV hfin hΨ0 hΨ hcont hs ht ⟨hM0, hM1⟩ hle).1
  · filter_upwards [hs, ht, hM0, hM1, hle] with i hs ht hM0 hM1 hle
    exact (h3_Phi_le hV hfin hΨ0 hΨ hcont hs ht ⟨hM0, hM1⟩ hle).2

omit hV hfin in
theorem h3_tendsto_rpow (c : ℝ) :
    Tendsto (fun s : ℝ => (4 * π * s) ^ (-(1 / 2 : ℝ)) * c) atTop (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop (y := (1 / 2 : ℝ)) (by norm_num)).comp
    (tendsto_id.const_mul_atTop (by positivity : (0 : ℝ) < 4 * π))
  simpa using h.mul_const c

theorem tendsto_Phi_atTop_s (hΨ0 : ∀ y ∈ Icc (0 : ℝ) 1, 0 ≤ Ψ y)
    (hΨ : ∀ M ∈ Ioc (0 : ℝ) 1, ∀ y ∈ Icc 0 M, Ψ y ≤ Ψ M / M * y)
    (hlim : Tendsto (fun M => Ψ M / M) (𝓝[>] 0) (𝓝 0)) (hcont : ContinuousOn Ψ (Icc 0 1))
    {t : ℝ} (ht : 0 < t) : Tendsto (fun s => Phi Ψ V s t) atTop (𝓝 0) := by
  refine h3_tendsto_aux hV hfin hΨ0 hΨ hlim hcont (eventually_gt_atTop 0) (Eventually.of_forall fun _ => ht)
    (M := fun s => (4 * π * s) ^ (-(1 / 2 : ℝ)) * ((4 * π * t) ^ (-(1 / 2 : ℝ)) * (volume V).toReal + 1))
    ?_ (h3_tendsto_rpow _) ?_
  · filter_upwards [eventually_gt_atTop 0] with s hs
    positivity
  · filter_upwards [eventually_gt_atTop 0] with s hs
    have : 0 ≤ (4 * π * s) ^ (-(1 / 2 : ℝ)) := by positivity
    nlinarith

theorem tendsto_Phi_atTop_t (hΨ0 : ∀ y ∈ Icc (0 : ℝ) 1, 0 ≤ Ψ y)
    (hΨ : ∀ M ∈ Ioc (0 : ℝ) 1, ∀ y ∈ Icc 0 M, Ψ y ≤ Ψ M / M * y)
    (hlim : Tendsto (fun M => Ψ M / M) (𝓝[>] 0) (𝓝 0)) (hcont : ContinuousOn Ψ (Icc 0 1))
    {s : ℝ} (hs : 0 < s) : Tendsto (fun t => Phi Ψ V s t) atTop (𝓝 0) := by
  refine h3_tendsto_aux hV hfin hΨ0 hΨ hlim hcont (Eventually.of_forall fun _ => hs) (eventually_gt_atTop 0)
    (M := fun t => (4 * π * t) ^ (-(1 / 2 : ℝ)) * ((4 * π * s) ^ (-(1 / 2 : ℝ)) * (volume V).toReal + 1))
    ?_ (h3_tendsto_rpow _) ?_
  · filter_upwards [eventually_gt_atTop 0] with t ht
    positivity
  · filter_upwards [eventually_gt_atTop 0] with t ht
    have : 0 ≤ (4 * π * t) ^ (-(1 / 2 : ℝ)) := by positivity
    nlinarith



/-! ### `Φ(a, c) → Ψ(1) |V|` as `a, c → 0` -/

omit hV hfin in
theorem h3_L_nonneg {L : ℝ} (hΨ : ∀ y ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (0 : ℝ) 1,
    |Ψ y - Ψ z| ≤ L * |y - z|) : 0 ≤ L := by
  have := hΨ 0 ⟨le_rfl, zero_le_one⟩ 1 ⟨zero_le_one, le_rfl⟩
  simp at this
  exact (abs_nonneg _).trans this

omit hV hfin in
theorem h3_continuousOn_of_lip {L : ℝ} (hΨ : ∀ y ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (0 : ℝ) 1,
    |Ψ y - Ψ z| ≤ L * |y - z|) : ContinuousOn Ψ (Icc 0 1) := by
  have hL := h3_L_nonneg hΨ
  refine (LipschitzOnWith.of_dist_le_mul (K := ⟨L, hL⟩) fun y hy z hz => ?_).continuousOn
  rw [Real.dist_eq, Real.dist_eq]
  exact hΨ y hy z hz

omit hfin in
theorem h3_integral_Psi_indicator (h0 : Ψ 0 = 0) :
    ∫ x, Ψ (V.indicator 1 x) = Ψ 1 * (volume V).toReal := by
  have : ∀ x, Ψ (V.indicator (1 : ℝ × ℝ → ℝ) x) = Ψ 1 * V.indicator 1 x := by
    intro x
    by_cases hx : x ∈ V <;> simp [hx, h0]
  simp_rw [this]
  rw [integral_const_mul, integral_indicator_one hV, measureReal_def]

theorem h3_integrable_Psi_D_lip {L : ℝ} (hΨ : ∀ y ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (0 : ℝ) 1,
    |Ψ y - Ψ z| ≤ L * |y - z|) (h0 : Ψ 0 = 0) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    Integrable (fun x => Ψ (D V 0 0 s t x)) := by
  refine ((integrable_D hV hfin 0 0 hs ht).const_mul L).mono'
    (h3_continuous_Psi_D hV hfin (h3_continuousOn_of_lip hΨ) hs ht).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  have hx : D V 0 0 s t x ∈ Icc (0 : ℝ) 1 :=
    ⟨D_zero_nonneg hV hfin hs ht x, D_zero_le_one hV hfin hs ht x⟩
  have := hΨ _ hx 0 ⟨le_rfl, zero_le_one⟩
  rw [h0, sub_zero, sub_zero, abs_of_nonneg hx.1] at this
  rwa [Real.norm_eq_abs]

theorem h3_Phi_sub_le {L : ℝ} (hΨ : ∀ y ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (0 : ℝ) 1,
    |Ψ y - Ψ z| ≤ L * |y - z|) (h0 : Ψ 0 = 0) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    |Phi Ψ V s t - Ψ 1 * (volume V).toReal| ≤ L * ∫ x, |D V 0 0 s t x - V.indicator 1 x| := by
  have hfm : Measurable (V.indicator (1 : ℝ × ℝ → ℝ)) := measurable_const.indicator hV
  have hi1 := h3_integrable_Psi_D_lip hV hfin hΨ h0 hs ht
  have hi2 : Integrable (fun x => Ψ (V.indicator (1 : ℝ × ℝ → ℝ) x)) := by
    have : ∀ x, Ψ (V.indicator (1 : ℝ × ℝ → ℝ) x) = Ψ 1 * V.indicator 1 x := by
      intro x
      by_cases hx : x ∈ V <;> simp [hx, h0]
    simp_rw [this]
    exact (h3_integrable_indicator hV hfin).const_mul _
  have hi3 : Integrable (fun x => |D V 0 0 s t x - V.indicator (1 : ℝ × ℝ → ℝ) x|) :=
    ((integrable_D hV hfin 0 0 hs ht).sub (h3_integrable_indicator hV hfin)).abs
  rw [← h3_integral_Psi_indicator hV h0, Phi, ← integral_sub hi1 hi2, ← integral_const_mul]
  refine (abs_integral_le_integral_abs).trans (integral_mono (hi1.sub hi2).abs (hi3.const_mul L)
    fun x => ?_)
  have hx : D V 0 0 s t x ∈ Icc (0 : ℝ) 1 :=
    ⟨D_zero_nonneg hV hfin hs ht x, D_zero_le_one hV hfin hs ht x⟩
  have hfx : V.indicator (1 : ℝ × ℝ → ℝ) x ∈ Icc (0 : ℝ) 1 := by
    by_cases h : x ∈ V <;> simp [h]
  exact hΨ _ hx _ hfx

theorem tendsto_Phi_zero {L : ℝ} (hΨ : ∀ y ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (0 : ℝ) 1,
    |Ψ y - Ψ z| ≤ L * |y - z|) (h0 : Ψ 0 = 0) :
    Tendsto (fun p : ℝ × ℝ => Phi Ψ V p.1 p.2) (𝓝[>] 0 ×ˢ 𝓝[>] 0)
      (𝓝 (Ψ 1 * (volume V).toReal)) := by
  rw [← tendsto_sub_nhds_zero_iff]
  have hlim := (tendsto_D_zero_L1 hV hfin).const_mul L
  rw [mul_zero] at hlim
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [(eventually_mem_nhdsWithin (s := Ioi (0 : ℝ))).prod_mk
    (eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)))] with p hp
  rw [Real.norm_eq_abs]
  exact h3_Phi_sub_le hV hfin hΨ h0 hp.1 hp.2

/-! ### `Φ → 0` as both times go to infinity -/

theorem tendsto_Phi_atTop_prod (hΨ0 : ∀ y ∈ Icc (0 : ℝ) 1, 0 ≤ Ψ y)
    (hΨ : ∀ M ∈ Ioc (0 : ℝ) 1, ∀ y ∈ Icc 0 M, Ψ y ≤ Ψ M / M * y)
    (hlim : Tendsto (fun M => Ψ M / M) (𝓝[>] 0) (𝓝 0)) (hcont : ContinuousOn Ψ (Icc 0 1)) :
    Tendsto (fun p : ℝ × ℝ => Phi Ψ V p.1 p.2) (atTop ×ˢ atTop) (𝓝 0) := by
  have hpos : ∀ᶠ p : ℝ × ℝ in atTop ×ˢ atTop, 0 < p.1 ∧ 0 < p.2 :=
    (eventually_gt_atTop 0).prod_mk (eventually_gt_atTop 0)
  have h1 : Tendsto (fun p : ℝ × ℝ => (4 * π * p.1) ^ (-(1 / 2 : ℝ))) (atTop ×ˢ atTop) (𝓝 0) := by
    have := (h3_tendsto_rpow 1).comp (tendsto_fst (f := (atTop : Filter ℝ)) (g := (atTop : Filter ℝ)))
    simpa [Function.comp_def] using this
  have h2 : Tendsto (fun p : ℝ × ℝ => (4 * π * p.2) ^ (-(1 / 2 : ℝ))) (atTop ×ˢ atTop) (𝓝 0) := by
    have := (h3_tendsto_rpow 1).comp (tendsto_snd (f := (atTop : Filter ℝ)) (g := (atTop : Filter ℝ)))
    simpa [Function.comp_def] using this
  refine h3_tendsto_aux hV hfin hΨ0 hΨ hlim hcont (s := Prod.fst) (t := Prod.snd)
    (hpos.mono fun p hp => hp.1) (hpos.mono fun p hp => hp.2)
    (M := fun p => (4 * π * p.1) ^ (-(1 / 2 : ℝ)) * (4 * π * p.2) ^ (-(1 / 2 : ℝ)) *
      (volume V).toReal + (4 * π * p.1) ^ (-(1 / 2 : ℝ))) ?_ ?_ ?_
  · filter_upwards [hpos] with p hp
    have ha : 0 < (4 * π * p.1) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_pos_of_pos (mul_pos (by positivity) hp.1) _
    have hb : 0 < (4 * π * p.2) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_pos_of_pos (mul_pos (by positivity) hp.2) _
    have := mul_nonneg (mul_nonneg ha.le hb.le) (ENNReal.toReal_nonneg (a := volume V))
    linarith
  · have := ((h1.mul h2).mul_const (volume V).toReal).add h1
    simpa using this
  · filter_upwards [hpos] with p hp
    have ha : 0 < (4 * π * p.1) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_pos_of_pos (mul_pos (by positivity) hp.1) _
    linarith

end Heat
end SFBelow
