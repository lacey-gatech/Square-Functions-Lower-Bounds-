import SFBelow.Heat.Main

/-!
# The one-parameter identity (paper, Lemma 6.6)

On `ℝ` (`n = 1`).  For a measurable `E ⊆ ℝ` of finite measure let `v(y; s) = (h_s * 1_E)(y)`;
`D1 E a s = ∂^a v(·; s)`.  Lemma 6.6 states
`∫₀^∞ ∫ v |v'|² = |E|/6` and `∫₀^∞ ∫ |v'|² = |E|/2`, and, for the one-parameter area
function `(A₁ f)² = 2 ∫₀^∞ h_s * |∂(h_s * f)|² ds`, `∫ (A₁ 1_E)² = |E|` and
`∫_E (A₁ 1_E)² = |E|/3`.

The proofs mirror `SFBelow.Heat.Semigroup`, `SFBelow.Heat.Limits` and `SFBelow.Heat.Main`
in one variable, with `Ψ(y) = y²` and `Ψ(y) = y³`.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal Real Convolution

noncomputable section

namespace SFBelow
namespace Heat

/-- `∂^a (h_s * 1_E)` on `ℝ`. -/
def D1 (E : Set ℝ) (a : ℕ) (s x : ℝ) : ℝ := ∫ y, heatD a s (x - y) * E.indicator 1 y

/-- `∫ v(y; s)^k dy`. -/
def Phi1 (E : Set ℝ) (k : ℕ) (s : ℝ) : ℝ := ∫ x, D1 E 0 s x ^ k

/-- `(A₁ 1_E)²(x) = 2 ∫₀^∞ (h_s * (∂ v)²)(x) ds`. -/
def areaFun1Sq (E : Set ℝ) (x : ℝ) : ℝ≥0∞ :=
  2 * ∫⁻ s in Ioi 0, ENNReal.ofReal (∫ y, heat s (x - y) * D1 E 1 s y ^ 2)

variable {E : Set ℝ} (hE : MeasurableSet E) (hfin : volume E ≠ ∞)
include hE hfin

/-! ### The semigroup `v` and its derivatives -/

theorem o1_integrable_ind : Integrable (E.indicator (1 : ℝ → ℝ)) :=
  (integrableOn_const hfin).integrable_indicator hE

omit hE hfin in
theorem o1_ind_nonneg (y : ℝ) : 0 ≤ E.indicator (1 : ℝ → ℝ) y :=
  Set.indicator_nonneg (fun _ _ => zero_le_one) y

omit hE hfin in
theorem o1_ind_le_one (y : ℝ) : E.indicator (1 : ℝ → ℝ) y ≤ 1 := by
  by_cases hy : y ∈ E <;> simp [hy]

omit hE hfin in
theorem o1_abs_mul_ind_le {p A : ℝ} (hp : |p| ≤ A) (y : ℝ) :
    |p * E.indicator 1 y| ≤ A * E.indicator 1 y := by
  rw [abs_mul, abs_of_nonneg (o1_ind_nonneg y)]
  exact mul_le_mul_of_nonneg_right hp (o1_ind_nonneg y)

theorem o1_integrable (a : ℕ) {s : ℝ} (hs : 0 < s) (x : ℝ) :
    Integrable (fun y : ℝ => heatD a s (x - y) * E.indicator 1 y) :=
  ((integrable_heatD a hs).comp_sub_left x).mul_bdd (c := 1)
    (o1_integrable_ind hE hfin).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => by
      simp only [Real.norm_eq_abs]
      by_cases hy : y ∈ E <;> simp [hy])

set_option linter.unusedSectionVars false in
theorem o1_D1_eq_conv (a : ℕ) (s : ℝ) :
    D1 E a s = (E.indicator (1 : ℝ → ℝ) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] heatD a s) := by
  funext x
  simp only [D1, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  congr 1; funext y; ring

theorem integrable_D1 (a : ℕ) {s : ℝ} (hs : 0 < s) : Integrable (D1 E a s) := by
  rw [o1_D1_eq_conv hE hfin]
  exact (o1_integrable_ind hE hfin).integrable_convolution _ (integrable_heatD a hs)

theorem o1_integrable_const_ind (c : ℝ) :
    Integrable (fun y : ℝ => c * E.indicator 1 y) :=
  (o1_integrable_ind hE hfin).const_mul c

set_option linter.unusedSectionVars false in
theorem o1_integral_const_ind (c : ℝ) :
    ∫ y : ℝ, c * E.indicator 1 y = c * (volume E).toReal := by
  rw [integral_const_mul, integral_indicator_one hE, measureReal_def]

set_option linter.unusedSectionVars false in
theorem D1_zero_nonneg {s : ℝ} (hs : 0 < s) (x : ℝ) : 0 ≤ D1 E 0 s x :=
  integral_nonneg fun y => mul_nonneg (heat_pos hs _).le (o1_ind_nonneg y)

omit hE hfin in
theorem o1_integral_kernel {s : ℝ} (hs : 0 < s) (x : ℝ) :
    ∫ y : ℝ, heat s (x - y) = 1 := by
  rw [integral_sub_left_eq_self, integral_heat hs]

theorem D1_zero_le_one {s : ℝ} (hs : 0 < s) (x : ℝ) : D1 E 0 s x ≤ 1 := by
  rw [← o1_integral_kernel hs x]
  exact integral_mono (o1_integrable hE hfin 0 hs x) ((integrable_heatD 0 hs).comp_sub_left x)
    fun y => mul_le_of_le_one_right (heat_pos hs _).le (o1_ind_le_one y)

theorem integral_D1_zero {s : ℝ} (hs : 0 < s) : ∫ x, D1 E 0 s x = (volume E).toReal := by
  rw [o1_D1_eq_conv hE hfin, integral_convolution (μ := volume) (ν := volume)
    (ContinuousLinearMap.lsmul ℝ ℝ) (o1_integrable_ind hE hfin) (integrable_heatD 0 hs)]
  rw [integral_heat hs, integral_indicator_one hE]
  simp [measureReal_def]

theorem abs_D1_le (a : ℕ) : ∃ C : ℝ, ∀ s : ℝ, 0 < s → ∀ x,
    |D1 E a s x| ≤ C * s ^ (-((a : ℝ) + 1) / 2) := by
  obtain ⟨C₁, hC₁, h₁⟩ := heatD_bound a
  refine ⟨C₁ * (8 * π) ^ (-(1 / 2 : ℝ)) * (volume E).toReal, fun s hs x => ?_⟩
  have hs2 : 0 < 2 * s := by positivity
  have key : |D1 E a s x| ≤ ∫ y : ℝ,
      (C₁ * s ^ (-(a : ℝ) / 2) * (4 * π * (2 * s)) ^ (-(1 / 2 : ℝ))) * E.indicator 1 y := by
    unfold D1
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (o1_integrable_const_ind hE hfin _)
      (Filter.Eventually.of_forall fun y => ?_)
    simp only [Real.norm_eq_abs]
    refine o1_abs_mul_ind_le ?_ y
    exact (h₁ s hs _).trans (mul_le_mul_of_nonneg_left (heat_le hs2 _) (by positivity))
  rw [o1_integral_const_ind hE hfin] at key
  refine key.trans (le_of_eq ?_)
  rw [mul_assoc C₁, h2_pow_split hs]
  ring

theorem D1_dominated (a : ℕ) {s₀ s₁ : ℝ} (hs₀ : 0 < s₀) (hs : s₀ ≤ s₁) :
    ∃ C : ℝ, ∀ s ∈ Icc s₀ s₁, ∀ x, |D1 E a s x| ≤ C * D1 E 0 (2 * s₁) x := by
  obtain ⟨C₁, hC₁, h₁⟩ := h2_heatD_unif a hs₀ hs
  refine ⟨C₁, fun s hs' x => ?_⟩
  have hs1 : 0 < 2 * s₁ := by linarith
  unfold D1
  rw [← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((o1_integrable hE hfin 0 hs1 x).const_mul _)
    (Filter.Eventually.of_forall fun y => ?_)
  simp only [Real.norm_eq_abs]
  refine (o1_abs_mul_ind_le (h₁ s hs' _) y).trans (le_of_eq ?_)
  ring

theorem hasDerivAt_D1_x (a : ℕ) {s : ℝ} (hs : 0 < s) (x : ℝ) :
    HasDerivAt (D1 E a s) (D1 E (a + 1) s x) x := by
  obtain ⟨C₁, hC₁, h₁⟩ := h2_heatD_shift (a + 1) hs
  have hs4 : 0 < 4 * s := by positivity
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (s := Metric.ball x 1)
    (F := fun x y => heatD a s (x - y) * E.indicator 1 y)
    (F' := fun x y => heatD (a + 1) s (x - y) * E.indicator 1 y)
    (bound := fun y => C₁ * (heat (4 * s) (x - y) * E.indicator 1 y))
    (Metric.ball_mem_nhds x one_pos) ?_ ?_ ?_ ?_ ?_ ?_
  · exact key.2
  · exact Filter.Eventually.of_forall fun x' => (o1_integrable hE hfin a hs x').aestronglyMeasurable
  · exact o1_integrable hE hfin a hs x
  · exact (o1_integrable hE hfin (a + 1) hs x).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun y x' hx' => ?_
    simp only [Real.norm_eq_abs]
    have hd : |x' - x| ≤ 1 := by
      rw [Metric.mem_ball, Real.dist_eq] at hx'; exact hx'.le
    have e1 : x' - y = (x - y) + (x' - x) := by ring
    have hA : |heatD (a + 1) s (x' - y)| ≤ C₁ * heat (4 * s) (x - y) := by
      rw [e1]; exact h₁ _ _ hd
    refine (o1_abs_mul_ind_le hA y).trans (le_of_eq ?_)
    ring
  · exact (o1_integrable hE hfin 0 hs4 x).const_mul _
  · refine Filter.Eventually.of_forall fun y x' _ => ?_
    exact ((hasDerivAt_heatD_x a hs _).comp x' ((hasDerivAt_id x').sub_const y)).mul_const _
      |>.congr_deriv (by simp)

theorem continuous_D1 (a : ℕ) {s : ℝ} (hs : 0 < s) : Continuous (D1 E a s) :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_D1_x hE hfin a hs x).continuousAt

theorem hasDerivAt_D1_s (a : ℕ) {s : ℝ} (hs : 0 < s) (x : ℝ) :
    HasDerivAt (fun s => D1 E a s x) (D1 E (a + 2) s x) s := by
  obtain ⟨C₁, hC₁, h₁⟩ := h2_heatD_unif (a + 2) (half_pos hs) (by linarith : s / 2 ≤ 2 * s)
  have hs4 : 0 < 2 * (2 * s) := by positivity
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (s := Metric.ball s (s / 2))
    (F := fun σ y => heatD a σ (x - y) * E.indicator 1 y)
    (F' := fun σ y => heatD (a + 2) σ (x - y) * E.indicator 1 y)
    (bound := fun y => C₁ * (heat (2 * (2 * s)) (x - y) * E.indicator 1 y))
    (Metric.ball_mem_nhds s (half_pos hs)) ?_ ?_ ?_ ?_ ?_ ?_
  · exact key.2
  · exact (eventually_gt_nhds hs).mono fun σ hσ =>
      (o1_integrable hE hfin a hσ x).aestronglyMeasurable
  · exact o1_integrable hE hfin a hs x
  · exact (o1_integrable hE hfin (a + 2) hs x).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun y σ hσ => ?_
    simp only [Real.norm_eq_abs]
    refine (o1_abs_mul_ind_le (h₁ σ (h2_ball_subset hs hσ) _) y).trans (le_of_eq ?_)
    ring
  · exact (o1_integrable hE hfin 0 hs4 x).const_mul _
  · refine Filter.Eventually.of_forall fun y σ hσ => ?_
    have hσpos : 0 < σ := (half_pos hs).trans_le (h2_ball_subset hs hσ).1
    exact (hasDerivAt_heatD_s a hσpos _).mul_const _

omit hfin in
theorem measurable_D1_st (a : ℕ) : Measurable (fun p : ℝ × ℝ => D1 E a p.1 p.2) := by
  unfold D1
  have h : Measurable (fun q : (ℝ × ℝ) × ℝ =>
      heatD a q.1.1 (q.1.2 - q.2) * E.indicator 1 q.2) := by
    refine Measurable.mul ?_ ?_
    · exact (measurable_heatD_st a).comp (measurable_fst.fst.prodMk (measurable_fst.snd.sub measurable_snd))
    · exact (measurable_const.indicator hE).comp measurable_snd
  exact h.stronglyMeasurable.integral_prod_right'.measurable

theorem integrable_D1_pow_mul_sq (k : ℕ) {s : ℝ} (hs : 0 < s) :
    Integrable (fun x => D1 E 0 s x ^ k * D1 E 1 s x ^ 2) := by
  obtain ⟨C, hC⟩ := abs_D1_le hE hfin 1
  have h1 : Integrable (fun x => D1 E 1 s x ^ 2) := by
    refine (integrable_D1 hE hfin 1 hs).mul_bdd (c := C * s ^ (-(((1:ℕ):ℝ) + 1) / 2))
      (continuous_D1 hE hfin 1 hs).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_) |>.congr (Eventually.of_forall fun x => by simp [sq])
    rw [Real.norm_eq_abs]
    exact hC s hs x
  refine h1.bdd_mul (c := 1) ((continuous_D1 hE hfin 0 hs).pow k).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_pow, abs_of_nonneg (D1_zero_nonneg hE hfin hs x)]
  exact pow_le_one₀ (D1_zero_nonneg hE hfin hs x) (D1_zero_le_one hE hfin hs x)

/-! ### Limits of the moments `Phi1` -/

theorem o2_integrable_indicator : Integrable (E.indicator (1 : ℝ → ℝ)) :=
  (integrable_indicator_iff hE).2 (integrableOn_const (by simpa using hfin))

/-- Continuity of translation in `L¹` at `0`, for `1_E`. -/
theorem o2_translate_small {η : ℝ} (hη : 0 < η) : ∃ δ > 0, ∀ z : ℝ, ‖z‖ < δ →
    ∫⁻ x, ‖E.indicator (1 : ℝ → ℝ) (x - z) - E.indicator 1 x‖ₑ ≤ ENNReal.ofReal η := by
  set f : ℝ → ℝ := E.indicator 1 with hfdef
  have hf : Integrable f := o2_integrable_indicator hE hfin
  have hfm : Measurable f := measurable_const.indicator hE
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
        have hm1 : Measurable fun x : ℝ => ‖f (x - z) - g (x - z)‖ₑ :=
          ((hfm.comp (measurable_id.sub_const z)).sub (hgm.comp (measurable_id.sub_const z))).enorm
        have hm2 : Measurable fun x : ℝ => ‖g (x - z) - g x‖ₑ :=
          ((hgm.comp (measurable_id.sub_const z)).sub hgm).enorm
        rw [lintegral_add_left (f := fun x => ‖f (x - z) - g (x - z)‖ₑ + ‖g (x - z) - g x‖ₑ)
          (hm1.add hm2), lintegral_add_left hm1]
    _ ≤ ENNReal.ofReal (η / 4) + ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 4) :=
        add_le_add (add_le_add hA hB) hC
    _ = ENNReal.ofReal η := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

omit hE hfin in
theorem o2_abs_indicator_le (x : ℝ) : ‖E.indicator (1 : ℝ → ℝ) x‖ ≤ 1 := by
  refine (norm_indicator_le_norm_self _ _).trans ?_
  simp

omit hfin in
theorem o2_D1_sub {s : ℝ} (hs : 0 < s) (x : ℝ) :
    D1 E 0 s x - E.indicator 1 x =
      ∫ z, heat s z * (E.indicator (1 : ℝ → ℝ) (x - z) - E.indicator 1 x) := by
  have hfm : Measurable (E.indicator (1 : ℝ → ℝ)) := measurable_const.indicator hE
  have h1 : D1 E 0 s x = ∫ z, heat s z * E.indicator (1 : ℝ → ℝ) (x - z) := by
    rw [← integral_sub_left_eq_self (fun z => heat s z * E.indicator (1 : ℝ → ℝ) (x - z))
      volume x]
    simp only [D1, sub_sub_cancel]
  have hi1 : Integrable (fun z => heat s z * E.indicator (1 : ℝ → ℝ) (x - z)) := by
    refine (integrable_heatD 0 hs).mono' ((continuous_heatD 0 hs).measurable.mul
      (hfm.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    rw [norm_mul, Real.norm_of_nonneg (heat_pos hs z).le]
    exact mul_le_of_le_one_right (heat_pos hs z).le (o2_abs_indicator_le _)
  have hi2 : Integrable (fun z => heat s z * E.indicator (1 : ℝ → ℝ) x) :=
    (integrable_heatD 0 hs).mul_const _
  rw [h1, ← sub_eq_zero]
  have : (∫ z, heat s z * (E.indicator (1 : ℝ → ℝ) (x - z) - E.indicator 1 x)) =
      (∫ z, heat s z * E.indicator (1 : ℝ → ℝ) (x - z)) -
        ∫ z, heat s z * E.indicator (1 : ℝ → ℝ) x := by
    rw [← integral_sub hi1 hi2]
    congr 1; ext z; ring
  rw [this, integral_mul_const, integral_heat hs, one_mul]
  ring

omit hfin in
theorem o2_enorm_D1_sub {s : ℝ} (hs : 0 < s) (x : ℝ) :
    ‖D1 E 0 s x - E.indicator 1 x‖ₑ ≤
      ∫⁻ z, ENNReal.ofReal (heat s z) *
        ‖E.indicator (1 : ℝ → ℝ) (x - z) - E.indicator 1 x‖ₑ := by
  rw [o2_D1_sub hE hs x]
  refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
  congr 1; ext z
  rw [enorm_mul, Real.enorm_of_nonneg (heat_pos hs z).le]

/-- The translation modulus `T(z) = ∫ |1_E(x - z) - 1_E(x)| dx`. -/
def o2_T (E : Set ℝ) (z : ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ‖E.indicator (1 : ℝ → ℝ) (x - z) - E.indicator 1 x‖ₑ

omit hfin in
theorem o2_lintegral_le {s : ℝ} (hs : 0 < s) :
    ∫⁻ x, ‖D1 E 0 s x - E.indicator 1 x‖ₑ ≤ ∫⁻ z, ENNReal.ofReal (heat s z) * o2_T E z := by
  have hfm : Measurable (E.indicator (1 : ℝ → ℝ)) := measurable_const.indicator hE
  refine (lintegral_mono fun x => o2_enorm_D1_sub hE hs x).trans (le_of_eq ?_)
  have hm : Measurable (Function.uncurry fun (x z : ℝ) => ENNReal.ofReal (heat s z) *
      ‖E.indicator (1 : ℝ → ℝ) (x - z) - E.indicator 1 x‖ₑ) :=
    ((continuous_heatD 0 hs).measurable.comp measurable_snd).ennreal_ofReal.mul
      ((hfm.comp (measurable_fst.sub measurable_snd)).sub (hfm.comp measurable_fst)).enorm
  rw [lintegral_lintegral_swap hm.aemeasurable]
  congr 1; ext z
  rw [o2_T, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

omit hfin in
theorem o2_lintegral_enorm_indicator : ∫⁻ x, ‖E.indicator (1 : ℝ → ℝ) x‖ₑ = volume E := by
  have : ∀ x, ‖E.indicator (1 : ℝ → ℝ) x‖ₑ = E.indicator (fun _ => (1 : ℝ≥0∞)) x := by
    intro x
    by_cases hx : x ∈ E <;> simp [hx]
  simp_rw [this]
  rw [lintegral_indicator_const hE, one_mul]

omit hfin in
theorem o2_T_le (z : ℝ) : o2_T E z ≤ 2 * volume E := by
  have hfm : Measurable (E.indicator (1 : ℝ → ℝ)) := measurable_const.indicator hE
  calc o2_T E z ≤ ∫⁻ x, (‖E.indicator (1 : ℝ → ℝ) (x - z)‖ₑ + ‖E.indicator (1 : ℝ → ℝ) x‖ₑ) :=
        lintegral_mono fun x => enorm_sub_le
    _ = (∫⁻ x, ‖E.indicator (1 : ℝ → ℝ) (x - z)‖ₑ) + ∫⁻ x, ‖E.indicator (1 : ℝ → ℝ) x‖ₑ :=
        lintegral_add_left (hfm.comp (measurable_id.sub_const z)).enorm _
    _ = 2 * volume E := by
        rw [lintegral_sub_right_eq_self (fun x => ‖E.indicator (1 : ℝ → ℝ) x‖ₑ) z,
          o2_lintegral_enorm_indicator hE, two_mul]

/-- The main estimate: `∫ |v - 1_E| ≤ η + 2|E| tail(s)` if `T ≤ η` on `|z| < δ`. -/
theorem o2_main_bound {s : ℝ} (hs : 0 < s) {δ η : ℝ} (hδ : 0 < δ)
    (hT : ∀ z : ℝ, ‖z‖ < δ → o2_T E z ≤ ENNReal.ofReal η) :
    ∫⁻ x, ‖D1 E 0 s x - E.indicator 1 x‖ₑ ≤
      ENNReal.ofReal η + 2 * volume E * ENNReal.ofReal (Real.sqrt 2 * Real.exp (-(δ ^ 2) / (8 * s))) := by
  set I : ℝ → ℝ≥0∞ := {w : ℝ | δ ≤ |w|}.indicator (fun _ => (1 : ℝ≥0∞)) with hI
  have hIm : Measurable I := measurable_const.indicator (h3_measurableSet_tail δ)
  have hKm : Measurable fun z => ENNReal.ofReal (heat s z) :=
    (continuous_heatD 0 hs).measurable.ennreal_ofReal
  have hpt : ∀ z : ℝ, o2_T E z ≤ ENNReal.ofReal η + 2 * volume E * I z := by
    intro z
    by_cases hz : ‖z‖ < δ
    · exact (hT z hz).trans le_self_add
    · have h1 : I z = 1 := by
        rw [not_lt, Real.norm_eq_abs] at hz
        rw [hI, indicator_of_mem (show z ∈ {w : ℝ | δ ≤ |w|} from hz)]
      calc o2_T E z ≤ 2 * volume E := o2_T_le hE z
        _ = 2 * volume E * I z := by rw [h1, mul_one]
        _ ≤ _ := le_add_self
  have hind : ∀ z, ENNReal.ofReal (heat s z) * I z =
      {w : ℝ | δ ≤ |w|}.indicator (fun z => ENNReal.ofReal (heat s z)) z := by
    intro z
    by_cases hz : z ∈ {w : ℝ | δ ≤ |w|}
    · rw [hI, indicator_of_mem hz, indicator_of_mem hz, mul_one]
    · rw [hI, indicator_of_notMem hz, indicator_of_notMem hz, mul_zero]
  calc ∫⁻ x, ‖D1 E 0 s x - E.indicator 1 x‖ₑ
      ≤ ∫⁻ z, ENNReal.ofReal (heat s z) * o2_T E z := o2_lintegral_le hE hs
    _ ≤ ∫⁻ z, (ENNReal.ofReal η * ENNReal.ofReal (heat s z) +
          2 * volume E * (ENNReal.ofReal (heat s z) * I z)) := by
        refine lintegral_mono fun z => ?_
        calc ENNReal.ofReal (heat s z) * o2_T E z
            ≤ ENNReal.ofReal (heat s z) * (ENNReal.ofReal η + 2 * volume E * I z) :=
              mul_le_mul' le_rfl (hpt z)
          _ = _ := by ring
    _ = ENNReal.ofReal η * (∫⁻ z, ENNReal.ofReal (heat s z)) +
          2 * volume E * ∫⁻ z, ENNReal.ofReal (heat s z) * I z := by
        have h2V : 2 * volume E ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofNat_ne_top hfin
        rw [lintegral_add_left (f := fun z => ENNReal.ofReal η * ENNReal.ofReal (heat s z))
          (hKm.const_mul _),
          lintegral_const_mul' _ (fun z => ENNReal.ofReal (heat s z)) ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ (fun z => ENNReal.ofReal (heat s z) * I z) h2V]
    _ ≤ _ := by
        rw [h3_lintegral_K_one hs, mul_one]
        refine add_le_add le_rfl (mul_le_mul' le_rfl ?_)
        simp_rw [hind]
        exact h3_heat_tail hs hδ.le

theorem o2_integral_abs_eq {s : ℝ} (hs : 0 < s) :
    ∫ x, |D1 E 0 s x - E.indicator 1 x| = (∫⁻ x, ‖D1 E 0 s x - E.indicator 1 x‖ₑ).toReal := by
  have hfm : Measurable (E.indicator (1 : ℝ → ℝ)) := measurable_const.indicator hE
  rw [integral_eq_lintegral_of_nonneg_ae (f := fun x => |D1 E 0 s x - E.indicator 1 x|)
    (Eventually.of_forall fun x => abs_nonneg _)
    ((continuous_D1 hE hfin 0 hs).measurable.sub hfm).abs.aestronglyMeasurable]
  simp_rw [← Real.enorm_eq_ofReal_abs]

theorem o2_integral_abs_le {s : ℝ} (hs : 0 < s) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 ≤ η)
    (hT : ∀ z : ℝ, ‖z‖ < δ → o2_T E z ≤ ENNReal.ofReal η) :
    ∫ x, |D1 E 0 s x - E.indicator 1 x| ≤
      η + 2 * (volume E).toReal * (Real.sqrt 2 * Real.exp (-(δ ^ 2) / (8 * s))) := by
  rw [o2_integral_abs_eq hE hfin hs]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  refine (o2_main_bound hE hfin hs hδ hT).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_add hη (by positivity),
    ENNReal.ofReal_mul (p := 2 * (volume E).toReal) (by positivity),
    ENNReal.ofReal_mul (p := 2) zero_le_two, ENNReal.ofReal_toReal hfin, ENNReal.ofReal_ofNat]

theorem tendsto_D1_zero_L1 :
    Tendsto (fun s => ∫ x, |D1 E 0 s x - E.indicator 1 x|) (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hT⟩ := o2_translate_small hE hfin (show (0 : ℝ) < ε / 2 by positivity)
  set c : ℝ := ε / (8 * ((volume E).toReal + 1)) with hc
  have hcpos : 0 < c := by positivity
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s ∧ Real.sqrt 2 * Real.exp (-(δ ^ 2) / (8 * s)) < c :=
    (eventually_mem_nhdsWithin (s := Ioi (0 : ℝ))).and
      ((h3_tendsto_tail hδ).eventually (gt_mem_nhds hcpos))
  filter_upwards [hev] with s hp
  obtain ⟨hs, hs'⟩ := hp
  have hle := o2_integral_abs_le hE hfin hs hδ (by positivity) hT
  have h0 : 0 ≤ ∫ x, |D1 E 0 s x - E.indicator 1 x| := integral_nonneg fun _ => abs_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]
  have hv : 0 ≤ (volume E).toReal := ENNReal.toReal_nonneg
  have hkey : 2 * (volume E).toReal * (Real.sqrt 2 * Real.exp (-(δ ^ 2) / (8 * s))) ≤
      2 * (volume E).toReal * c := by nlinarith
  have hc2 : 2 * (volume E).toReal * c < ε / 2 := by
    rw [hc, mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

/-! ### Limits of `Phi1` -/

omit hE hfin in
theorem o2_abs_pow_sub_pow_le (k : ℕ) {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    |a ^ k - b ^ k| ≤ (k : ℝ) * |a - b| := by
  refine (abs_pow_sub_pow_le a b k).trans ?_
  have hmax : max |a| |b| ≤ 1 := by
    rw [abs_of_nonneg ha.1, abs_of_nonneg hb.1]
    exact max_le ha.2 hb.2
  have hmax0 : 0 ≤ max |a| |b| := le_max_of_le_left (abs_nonneg a)
  have : max |a| |b| ^ (k - 1) ≤ 1 := pow_le_one₀ hmax0 hmax
  calc |a - b| * k * max |a| |b| ^ (k - 1) ≤ |a - b| * k * 1 :=
        mul_le_mul_of_nonneg_left this (by positivity)
    _ = k * |a - b| := by ring

theorem o2_integrable_D1_pow (k : ℕ) (hk : 1 ≤ k) {s : ℝ} (hs : 0 < s) :
    Integrable (fun x => D1 E 0 s x ^ k) := by
  refine (integrable_D1 hE hfin 0 hs).mono' ((continuous_D1 hE hfin 0 hs).pow k).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  have h0 := D1_zero_nonneg hE hfin hs x
  have h1 := D1_zero_le_one hE hfin hs x
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg h0 k)]
  exact pow_le_of_le_one h0 h1 (by omega)

omit hfin in
theorem o2_integral_indicator_pow (k : ℕ) (hk : 1 ≤ k) :
    ∫ x, E.indicator (1 : ℝ → ℝ) x ^ k = (volume E).toReal := by
  have : ∀ x, E.indicator (1 : ℝ → ℝ) x ^ k = E.indicator 1 x := by
    intro x
    by_cases hx : x ∈ E
    · simp [hx]
    · simp [hx, zero_pow (by omega : k ≠ 0)]
  simp_rw [this]
  rw [integral_indicator_one hE, measureReal_def]

theorem o2_Phi1_sub_le (k : ℕ) (hk : 1 ≤ k) {s : ℝ} (hs : 0 < s) :
    |Phi1 E k s - (volume E).toReal| ≤ k * ∫ x, |D1 E 0 s x - E.indicator 1 x| := by
  have hfm : Measurable (E.indicator (1 : ℝ → ℝ)) := measurable_const.indicator hE
  have hi1 := o2_integrable_D1_pow hE hfin k hk hs
  have hi2 : Integrable (fun x => E.indicator (1 : ℝ → ℝ) x ^ k) := by
    have : ∀ x, E.indicator (1 : ℝ → ℝ) x ^ k = E.indicator 1 x := by
      intro x
      by_cases hx : x ∈ E
      · simp [hx]
      · simp [hx, zero_pow (by omega : k ≠ 0)]
    simp_rw [this]
    exact o2_integrable_indicator hE hfin
  have hi3 : Integrable (fun x => |D1 E 0 s x - E.indicator (1 : ℝ → ℝ) x|) :=
    ((integrable_D1 hE hfin 0 hs).sub (o2_integrable_indicator hE hfin)).abs
  rw [← o2_integral_indicator_pow hE k hk, Phi1, ← integral_sub hi1 hi2, ← integral_const_mul]
  refine (abs_integral_le_integral_abs).trans (integral_mono (hi1.sub hi2).abs (hi3.const_mul _)
    fun x => ?_)
  have hx : D1 E 0 s x ∈ Icc (0 : ℝ) 1 :=
    ⟨D1_zero_nonneg hE hfin hs x, D1_zero_le_one hE hfin hs x⟩
  have hfx : E.indicator (1 : ℝ → ℝ) x ∈ Icc (0 : ℝ) 1 := by
    by_cases h : x ∈ E <;> simp [h]
  exact o2_abs_pow_sub_pow_le k hx hfx

theorem tendsto_Phi1_zero (k : ℕ) (hk : 1 ≤ k) :
    Tendsto (Phi1 E k) (𝓝[>] 0) (𝓝 (volume E).toReal) := by
  rw [← tendsto_sub_nhds_zero_iff]
  have hlim := (tendsto_D1_zero_L1 hE hfin).const_mul (k : ℝ)
  rw [mul_zero] at hlim
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_mem_nhdsWithin (s := Ioi (0 : ℝ))] with s hs
  rw [Real.norm_eq_abs]
  exact o2_Phi1_sub_le hE hfin k hk hs

theorem o2_Phi1_nonneg (k : ℕ) {s : ℝ} (hs : 0 < s) : 0 ≤ Phi1 E k s :=
  integral_nonneg fun x => pow_nonneg (D1_zero_nonneg hE hfin hs x) k

theorem o2_Phi1_le (k : ℕ) (hk : 2 ≤ k) {C : ℝ}
    (hC : ∀ s : ℝ, 0 < s → ∀ x, |D1 E 0 s x| ≤ C * s ^ (-(1 / 2 : ℝ)))
    {s : ℝ} (hs : 0 < s) :
    Phi1 E k s ≤ (C * s ^ (-(1 / 2 : ℝ))) ^ (k - 1) * (volume E).toReal := by
  have hM : 0 ≤ C * s ^ (-(1 / 2 : ℝ)) := (abs_nonneg _).trans (hC s hs 0)
  rw [← integral_D1_zero hE hfin hs, ← integral_const_mul]
  refine integral_mono (o2_integrable_D1_pow hE hfin k (by omega) hs)
    ((integrable_D1 hE hfin 0 hs).const_mul _) fun x => ?_
  have h0 := D1_zero_nonneg hE hfin hs x
  have h1 : D1 E 0 s x ≤ C * s ^ (-(1 / 2 : ℝ)) := (le_abs_self _).trans (hC s hs x)
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [pow_succ]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 h1 j) h0

theorem tendsto_Phi1_atTop (k : ℕ) (hk : 2 ≤ k) : Tendsto (Phi1 E k) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := abs_D1_le hE hfin 0
  have hC' : ∀ s : ℝ, 0 < s → ∀ x, |D1 E 0 s x| ≤ C * s ^ (-(1 / 2 : ℝ)) := by
    intro s hs x
    have := hC s hs x
    have he : -(((0 : ℕ) : ℝ) + 1) / 2 = -(1 / 2 : ℝ) := by norm_num
    rwa [he] at this
  have hlim : Tendsto (fun s : ℝ => (C * s ^ (-(1 / 2 : ℝ))) ^ (k - 1) * (volume E).toReal)
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ => C * s ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
      have := (tendsto_rpow_neg_atTop (y := (1 / 2 : ℝ)) (by norm_num)).const_mul C
      simpa using this
    have h2 := (h1.pow (k - 1)).mul_const (volume E).toReal
    rwa [zero_pow (by omega), zero_mul] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with s hs
    exact o2_Phi1_nonneg hE hfin k hs
  · filter_upwards [eventually_gt_atTop 0] with s hs
    exact o2_Phi1_le hE hfin k hk hC' hs

/-! ### The derivative of the moments -/

theorem o3_abs_pow_le_one {s : ℝ} (hs : 0 < s) (k : ℕ) (x : ℝ) :
    |D1 E 0 s x ^ k| ≤ 1 := by
  rw [abs_pow]
  exact pow_le_one₀ (abs_nonneg _)
    (abs_le.2 ⟨by linarith [D1_zero_nonneg hE hfin hs x], D1_zero_le_one hE hfin hs x⟩)

theorem o3_integrable_pow_mul (k a : ℕ) {s : ℝ} (hs : 0 < s) :
    Integrable (fun x => D1 E 0 s x ^ k * D1 E a s x) :=
  (integrable_D1 hE hfin a hs).bdd_mul ((continuous_D1 hE hfin 0 hs).pow k).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]; exact o3_abs_pow_le_one hE hfin hs k x)

/-- Integration by parts: `∫ v^{k+1} v'' = -(k+1) ∫ v^k v'^2`. -/
theorem o3_ibp (k : ℕ) {s : ℝ} (hs : 0 < s) :
    ∫ x, D1 E 0 s x ^ (k + 1) * D1 E 2 s x =
      -(((k : ℝ) + 1) * ∫ x, D1 E 0 s x ^ k * D1 E 1 s x ^ 2) := by
  have hu : ∀ x, HasDerivAt (fun x => D1 E 0 s x ^ (k + 1))
      (((k : ℝ) + 1) * D1 E 0 s x ^ k * D1 E 1 s x) x := fun x => by
    exact ((hasDerivAt_D1_x hE hfin 0 hs x).pow (k + 1)).congr_deriv (by simp)
  have h1 : Integrable ((fun x => D1 E 0 s x ^ (k + 1)) * D1 E 2 s) :=
    o3_integrable_pow_mul hE hfin (k + 1) 2 hs
  have h2 : Integrable ((fun x => ((k : ℝ) + 1) * D1 E 0 s x ^ k * D1 E 1 s x) * D1 E 1 s) := by
    have := (integrable_D1_pow_mul_sq hE hfin k hs).const_mul ((k : ℝ) + 1)
    refine this.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [Pi.mul_apply]; ring
  have h3 : Integrable ((fun x => D1 E 0 s x ^ (k + 1)) * D1 E 1 s) :=
    o3_integrable_pow_mul hE hfin (k + 1) 1 hs
  have := integral_mul_deriv_eq_deriv_mul_of_integrable (fun x _ => hu x)
    (fun x _ => hasDerivAt_D1_x hE hfin 1 hs x) h1 h2 h3
  rw [this, ← integral_const_mul]
  exact congrArg Neg.neg (integral_congr_ae (Filter.Eventually.of_forall fun x => by ring))

theorem hasDerivAt_Phi1 (k : ℕ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (Phi1 E (k + 2))
      (-(((k : ℝ) + 2) * ((k : ℝ) + 1)) * ∫ x, D1 E 0 s x ^ k * D1 E 1 s x ^ 2) s := by
  set S := Icc (s / 2) (2 * s) with hS
  have hsS : s ∈ S := ⟨by linarith, by linarith⟩
  have hSpos : ∀ s' ∈ S, 0 < s' := fun s' hs' => by linarith [hs'.1]
  set g := D1 E 0 (2 * (2 * s)) with hg
  have hgi : Integrable g := integrable_D1 hE hfin 0 (by linarith)
  obtain ⟨C, hC⟩ := D1_dominated hE hfin 2 (half_pos hs) (by linarith : s / 2 ≤ 2 * s)
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (x₀ := s)
    (F := fun s' x => D1 E 0 s' x ^ (k + 2))
    (F' := fun s' x => ((k : ℝ) + 2) * D1 E 0 s' x ^ (k + 1) * D1 E 2 s' x)
    (bound := fun x => ((k : ℝ) + 2) * (C * g x)) (Icc_mem_nhds (half_lt_self hs) (by linarith : s < 2 * s))
    (by
      filter_upwards [Ioi_mem_nhds hs] with s' hs'
      exact ((continuous_D1 hE hfin 0 hs').pow (k + 2)).aestronglyMeasurable)
    ((integrable_D1 hE hfin 0 hs).bdd_mul
      ((continuous_D1 hE hfin 0 hs).pow (k + 1)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]; exact o3_abs_pow_le_one hE hfin hs (k + 1) x) |>.congr
      (Filter.Eventually.of_forall fun x => by simp [pow_succ]))
    ((((continuous_D1 hE hfin 0 hs).pow (k + 1)).const_mul _ |>.mul
      (continuous_D1 hE hfin 2 hs)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x s' hs' => by
      have hs'0 := hSpos s' hs'
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 2),
        mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have h2 := hC s' hs' x
      calc |D1 E 0 s' x ^ (k + 1)| * |D1 E 2 s' x| ≤ 1 * (C * g x) :=
            mul_le_mul (o3_abs_pow_le_one hE hfin hs'0 (k + 1) x) h2 (abs_nonneg _) zero_le_one
        _ = C * g x := one_mul _)
    ((hgi.const_mul C).const_mul _)
    (Filter.Eventually.of_forall fun x s' hs' => by
      have hs'0 := hSpos s' hs'
      exact ((hasDerivAt_D1_s hE hfin 0 hs'0 x).pow (k + 2)).congr_deriv (by simp))
  refine key.2.congr_deriv ?_
  have e : ∫ x, ((k : ℝ) + 2) * D1 E 0 s x ^ (k + 1) * D1 E 2 s x =
      ((k : ℝ) + 2) * ∫ x, D1 E 0 s x ^ (k + 1) * D1 E 2 s x := by
    rw [← integral_const_mul]; congr 1; funext x; ring
  rw [e, o3_ibp hE hfin k hs]; ring

theorem continuousOn_integral_D1_pow_mul_sq (k : ℕ) :
    ContinuousOn (fun s => ∫ x, D1 E 0 s x ^ k * D1 E 1 s x ^ 2) (Ioi 0) := by
  intro s hs
  have hs : 0 < s := hs
  refine ContinuousAt.continuousWithinAt ?_
  set S := Icc (s / 2) (2 * s) with hS
  have hSn : S ∈ 𝓝 s := Icc_mem_nhds (by linarith) (by linarith)
  have hSpos : ∀ s' ∈ S, 0 < s' := fun s' hs' => by linarith [hs'.1]
  set g := D1 E 0 (2 * (2 * s)) with hg
  have hgi : Integrable g := integrable_D1 hE hfin 0 (by linarith)
  have hg0 : ∀ x, 0 ≤ g x := fun x => D1_zero_nonneg hE hfin (by linarith) x
  have hg1 : ∀ x, g x ≤ 1 := fun x => D1_zero_le_one hE hfin (by linarith) x
  obtain ⟨C, hC⟩ := D1_dominated hE hfin 1 (half_pos hs) (by linarith : s / 2 ≤ 2 * s)
  refine continuousAt_of_dominated (bound := fun x => C ^ 2 * g x) ?_ ?_ (hgi.const_mul _) ?_
  · filter_upwards [hSn] with s' hs'
    exact (((continuous_D1 hE hfin 0 (hSpos s' hs')).pow k).mul
      ((continuous_D1 hE hfin 1 (hSpos s' hs')).pow 2)).aestronglyMeasurable
  · filter_upwards [hSn] with s' hs'
    refine Filter.Eventually.of_forall fun x => ?_
    have hs'0 := hSpos s' hs'
    have h1 := hC s' hs' x
    have hCg : 0 ≤ C * g x := (abs_nonneg _).trans h1
    rw [Real.norm_eq_abs, abs_mul]
    calc |D1 E 0 s' x ^ k| * |D1 E 1 s' x ^ 2| ≤ 1 * (C * g x) ^ 2 := by
          refine mul_le_mul (o3_abs_pow_le_one hE hfin hs'0 k x) ?_ (abs_nonneg _) zero_le_one
          rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ = C ^ 2 * (g x * g x) := by ring
      _ ≤ C ^ 2 * (g x * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hg1 x) (hg0 x)) (sq_nonneg C)
      _ = C ^ 2 * g x := by ring
  · refine Filter.Eventually.of_forall fun x => ?_
    exact ((hasDerivAt_D1_s hE hfin 0 hs x).continuousAt.pow k).mul
      ((hasDerivAt_D1_s hE hfin 1 hs x).continuousAt.pow 2)

/-! ### The area function by Tonelli -/

/-- The integrand of the 1D area function is integrable in `y`. -/
theorem o4_integrable_kernel_D1_sq {s : ℝ} (hs : 0 < s) (x : ℝ) :
    Integrable (fun y : ℝ => heat s (x - y) * D1 E 1 s y ^ 2) := by
  have h : Integrable (fun y : ℝ => D1 E 1 s y ^ 2) := by
    have := integrable_D1_pow_mul_sq hE hfin 0 hs
    simpa only [pow_zero, one_mul] using this
  refine h.bdd_mul (c := (4 * π * s) ^ (-(1 / 2 : ℝ))) ?_ (Eventually.of_forall fun y => ?_)
  · exact ((continuous_heatD 0 hs).comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (heat_pos hs _).le]
    exact heat_le hs _

omit hfin in
/-- Joint measurability of `(x, s, y) ↦ ofReal (heat s (x - y) * D1 E 1 s y ^ 2)`. -/
theorem o4_measurable_joint :
    Measurable (fun z : ℝ × (ℝ × ℝ) =>
      ENNReal.ofReal (heat z.2.1 (z.1 - z.2.2) * D1 E 1 z.2.1 z.2.2 ^ 2)) := by
  refine ENNReal.measurable_ofReal.comp (Measurable.mul ?_
    (((measurable_D1_st hE 1).comp measurable_snd).pow_const 2))
  exact (measurable_heatD_st 0).comp (measurable_snd.fst.prodMk (measurable_fst.sub measurable_snd.snd))

/-- `areaFun1Sq` with the inner integral as a lintegral. -/
theorem o4_areaFun1Sq_eq (x : ℝ) :
    areaFun1Sq E x = 2 * ∫⁻ s in Ioi 0, ∫⁻ y, ENNReal.ofReal (heat s (x - y) * D1 E 1 s y ^ 2) := by
  unfold areaFun1Sq
  congr 1
  refine setLIntegral_congr_fun measurableSet_Ioi (fun s hs => ?_)
  exact ofReal_integral_eq_lintegral_ofReal (o4_integrable_kernel_D1_sq hE hfin hs x)
    (Eventually.of_forall fun y => mul_nonneg (heat_pos hs _).le (sq_nonneg _))

omit hfin in
/-- Swap `x` with `(s, y)`. -/
theorem o4_swap (μ : Measure ℝ) [SFinite μ] :
    ∫⁻ x, (∫⁻ s in Ioi 0, ∫⁻ y, ENNReal.ofReal (heat s (x - y) * D1 E 1 s y ^ 2)) ∂μ =
      ∫⁻ s in Ioi 0, ∫⁻ y, (∫⁻ x, ENNReal.ofReal (heat s (x - y) * D1 E 1 s y ^ 2) ∂μ) := by
  have hm : Measurable (fun z : ℝ × ℝ => ∫⁻ y, ENNReal.ofReal (heat z.2 (z.1 - y) * D1 E 1 z.2 y ^ 2)) := by
    have : Measurable (fun w : (ℝ × ℝ) × ℝ =>
        ENNReal.ofReal (heat w.1.2 (w.1.1 - w.2) * D1 E 1 w.1.2 w.2 ^ 2)) :=
      (o4_measurable_joint hE).comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
    exact this.lintegral_prod_right'
  rw [lintegral_lintegral_swap (μ := μ) (ν := volume.restrict (Ioi 0)) hm.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioi (fun s _ => ?_)
  have hm2 : Measurable (fun w : ℝ × ℝ => ENNReal.ofReal (heat s (w.1 - w.2) * D1 E 1 s w.2 ^ 2)) :=
    (o4_measurable_joint hE).comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  exact lintegral_lintegral_swap (μ := μ) (ν := volume) hm2.aemeasurable

omit hE hfin in
theorem o4_lintegral_heat_x {s : ℝ} (hs : 0 < s) (y : ℝ) :
    ∫⁻ x, ENNReal.ofReal (heat s (x - y)) = 1 := by
  rw [lintegral_sub_right_eq_self (fun w => ENNReal.ofReal (heat s w)) y]
  exact h3_lintegral_K_one hs

omit hfin in
theorem o4_setLIntegral_heat_x {s : ℝ} (hs : 0 < s) (y : ℝ) :
    ∫⁻ x in E, ENNReal.ofReal (heat s (x - y)) = ENNReal.ofReal (D1 E 0 s y) := by
  classical
  rw [← ofReal_integral_eq_lintegral_ofReal ((integrable_heatD 0 hs).comp_sub_right y).integrableOn
    (Eventually.of_forall fun x => (heat_pos hs _).le), ← integral_indicator hE]
  congr 1
  unfold D1
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [Set.indicator_apply, Pi.one_apply]
  split_ifs <;> simp [heat, ← heat_even s (y - x), neg_sub]

theorem lintegral_areaFun1Sq_eq :
    ∫⁻ x, areaFun1Sq E x = 2 * ∫⁻ s in Ioi 0, ∫⁻ x, ENNReal.ofReal (D1 E 1 s x ^ 2) := by
  simp_rw [o4_areaFun1Sq_eq hE hfin]
  rw [lintegral_const_mul' _ _ (by norm_num), o4_swap hE volume]
  congr 1
  refine setLIntegral_congr_fun measurableSet_Ioi (fun s hs => ?_)
  simp only [mem_Ioi] at hs
  refine lintegral_congr fun y => ?_
  have e : ∀ x : ℝ, ENNReal.ofReal (heat s (x - y) * D1 E 1 s y ^ 2) =
      ENNReal.ofReal (heat s (x - y)) * ENNReal.ofReal (D1 E 1 s y ^ 2) :=
    fun x => ENNReal.ofReal_mul (heat_pos hs _).le
  simp_rw [e]
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, o4_lintegral_heat_x hs y, one_mul]

theorem setLIntegral_areaFun1Sq_eq :
    ∫⁻ x in E, areaFun1Sq E x =
      2 * ∫⁻ s in Ioi 0, ∫⁻ x, ENNReal.ofReal (D1 E 0 s x * D1 E 1 s x ^ 2) := by
  simp_rw [o4_areaFun1Sq_eq hE hfin]
  rw [lintegral_const_mul' _ _ (by norm_num), o4_swap hE (volume.restrict E)]
  congr 1
  refine setLIntegral_congr_fun measurableSet_Ioi (fun s hs => ?_)
  simp only [mem_Ioi] at hs
  refine lintegral_congr fun y => ?_
  have e : ∀ x : ℝ, ENNReal.ofReal (heat s (x - y) * D1 E 1 s y ^ 2) =
      ENNReal.ofReal (heat s (x - y)) * ENNReal.ofReal (D1 E 1 s y ^ 2) :=
    fun x => ENNReal.ofReal_mul (heat_pos hs _).le
  simp_rw [e]
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, o4_setLIntegral_heat_x hE hs y,
    ← ENNReal.ofReal_mul (D1_zero_nonneg hE hfin hs _)]

/-! ### Lemma 6.6 -/

/-- `∫ v^k v'² dx` as a function of `s`. -/
def G1 (E : Set ℝ) (k : ℕ) (s : ℝ) : ℝ := ∫ x, D1 E 0 s x ^ k * D1 E 1 s x ^ 2

omit hfin in
theorem measurable_G1 (k : ℕ) : Measurable (G1 E k) := by
  unfold G1
  have h : Measurable (fun q : ℝ × ℝ => D1 E 0 q.1 q.2 ^ k * D1 E 1 q.1 q.2 ^ 2) :=
    ((measurable_D1_st hE 0).pow_const k).mul ((measurable_D1_st hE 1).pow_const 2)
  exact h.stronglyMeasurable.integral_prod_right'.measurable

theorem lintegral_G1 (k : ℕ) {s : ℝ} (hs : 0 < s) :
    ∫⁻ x, ENNReal.ofReal (D1 E 0 s x ^ k * D1 E 1 s x ^ 2) = ENNReal.ofReal (G1 E k s) :=
  (ofReal_integral_eq_lintegral_ofReal (integrable_D1_pow_mul_sq hE hfin k hs)
    (Eventually.of_forall fun x => mul_nonneg (pow_nonneg (D1_zero_nonneg hE hfin hs x) k)
      (sq_nonneg _))).symm

theorem integral_G1_Icc (k : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫⁻ s in Icc a b, ENNReal.ofReal (G1 E k s) =
      ENNReal.ofReal ((Phi1 E (k + 2) a - Phi1 E (k + 2) b) / (((k : ℝ) + 2) * ((k : ℝ) + 1))) := by
  have hsub : Icc a b ⊆ Ioi 0 := fun s hs => lt_of_lt_of_le ha hs.1
  have hcont : ContinuousOn (G1 E k) (Icc a b) :=
    (continuousOn_integral_D1_pow_mul_sq hE hfin k).mono hsub
  have hint : IntegrableOn (G1 E k) (Icc a b) := hcont.integrableOn_Icc
  have hnn : ∀ s ∈ Icc a b, 0 ≤ G1 E k s := fun s hs =>
    integral_nonneg fun x => mul_nonneg (pow_nonneg (D1_zero_nonneg hE hfin (hsub hs) x) k) (sq_nonneg _)
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    ((ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall hnn))]
  congr 1
  set c : ℝ := ((k : ℝ) + 2) * ((k : ℝ) + 1) with hc
  have hcpos : 0 < c := by positivity
  have hderiv : ∀ s ∈ uIcc a b, HasDerivAt (Phi1 E (k + 2)) (-c * G1 E k s) s := fun s hs =>
    hasDerivAt_Phi1 hE hfin k (hsub (uIcc_of_le hab ▸ hs))
  have hii : IntervalIntegrable (fun s => -c * G1 E k s) volume a b :=
    (hcont.intervalIntegrable_of_Icc hab).const_mul _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hii
  rw [intervalIntegral.integral_const_mul] at hftc
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  rw [eq_div_iff hcpos.ne']
  linarith

omit hE hfin in
theorem tendsto_ab : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1))) atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
    Eventually.of_forall fun n => by simp only [mem_Ioi]; positivity⟩

/-- `∫₀^∞ ∫ v^k v'² = |E| / ((k+2)(k+1))`. -/
theorem energy1_eq (k : ℕ) :
    ∫⁻ s in Ioi 0, ∫⁻ x, ENNReal.ofReal (D1 E 0 s x ^ k * D1 E 1 s x ^ 2) =
      volume E / (((k : ℝ≥0∞) + 2) * ((k : ℝ≥0∞) + 1)) := by
  rw [setLIntegral_congr_fun measurableSet_Ioi (fun s hs => lintegral_G1 hE hfin k hs)]
  set F : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal (G1 E k s) with hF
  have hFm : Measurable F := ENNReal.measurable_ofReal.comp (measurable_G1 hE k)
  set C : ℕ → Set ℝ := fun n => Icc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1) with hC
  have hCm : ∀ n, MeasurableSet (C n) := fun n => measurableSet_Icc
  have hmono : Monotone C := by
    intro m n hmn
    have hmn' : (m : ℝ) ≤ n := Nat.cast_le.mpr hmn
    exact Icc_subset_Icc (one_div_le_one_div_of_le (by positivity) (by linarith)) (by linarith)
  have hU : (⋃ n, C n) = Ioi 0 := by
    ext s
    simp only [mem_iUnion, hC, mem_Icc, mem_Ioi]
    constructor
    · rintro ⟨n, h1, -⟩
      exact lt_of_lt_of_le (by positivity) h1
    · intro h1
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt h1
      obtain ⟨m, hm⟩ := exists_nat_ge s
      refine ⟨max n m, ?_, ?_⟩
      · refine (one_div_le_one_div_of_le (by positivity) ?_).trans hn.le
        have : (n : ℝ) ≤ (max n m : ℕ) := Nat.cast_le.mpr (le_max_left n m)
        linarith
      · have : (m : ℝ) ≤ (max n m : ℕ) := Nat.cast_le.mpr (le_max_right n m)
        linarith
  rw [← hU, lintegral_iUnion_mono hFm hCm hmono]
  set c : ℝ := ((k : ℝ) + 2) * ((k : ℝ) + 1) with hc
  have hcpos : 0 < c := by positivity
  have hval : ∀ n : ℕ, ∫⁻ s in C n, F s =
      ENNReal.ofReal ((Phi1 E (k + 2) (1 / ((n : ℝ) + 1)) - Phi1 E (k + 2) ((n : ℝ) + 1)) / c) :=
    fun n => integral_G1_Icc hE hfin k (by positivity) (by
      rw [div_le_iff₀ (by positivity)]; nlinarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])
  have hlim : Tendsto (fun n : ℕ => ∫⁻ s in C n, F s) atTop
      (𝓝 (volume E / (((k : ℝ≥0∞) + 2) * ((k : ℝ≥0∞) + 1)))) := by
    rw [show (fun n : ℕ => ∫⁻ s in C n, F s) = fun n : ℕ =>
      ENNReal.ofReal ((Phi1 E (k + 2) (1 / ((n : ℝ) + 1)) - Phi1 E (k + 2) ((n : ℝ) + 1)) / c) from
      funext hval]
    have t1 : Tendsto (fun n : ℕ => Phi1 E (k + 2) (1 / ((n : ℝ) + 1))) atTop (𝓝 (volume E).toReal) :=
      (tendsto_Phi1_zero hE hfin (k + 2) (by omega)).comp tendsto_ab
    have t2 : Tendsto (fun n : ℕ => Phi1 E (k + 2) ((n : ℝ) + 1)) atTop (𝓝 0) :=
      (tendsto_Phi1_atTop hE hfin (k + 2) (by omega)).comp
        (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    have h := ENNReal.tendsto_ofReal ((t1.sub t2).div_const c)
    rw [sub_zero, ENNReal.ofReal_div_of_pos hcpos, ENNReal.ofReal_toReal hfin] at h
    convert h using 3
    rw [hc, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by positivity) (by norm_num),
      ENNReal.ofReal_add (by positivity) (by norm_num), ENNReal.ofReal_natCast,
      ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  have hmono' : Monotone (fun n : ℕ => ∫⁻ s in C n, F s) :=
    fun m n hmn => lintegral_mono_set (hmono hmn)
  exact tendsto_nhds_unique (tendsto_atTop_iSup hmono') hlim


/-- Lemma 6.6: `∫₀^∞ ∫ |v'|² = |E|/2`. -/
theorem energy1_sq : ∫⁻ s in Ioi 0, ∫⁻ x, ENNReal.ofReal (D1 E 1 s x ^ 2) = volume E / 2 := by
  have h := energy1_eq hE hfin 0
  simp only [pow_zero, one_mul, Nat.cast_zero, zero_add, mul_one] at h
  exact h

/-- Lemma 6.6: `∫₀^∞ ∫ v |v'|² = |E|/6`. -/
theorem energy1_mul_sq :
    ∫⁻ s in Ioi 0, ∫⁻ x, ENNReal.ofReal (D1 E 0 s x * D1 E 1 s x ^ 2) = volume E / 6 := by
  have h := energy1_eq hE hfin 1
  simp only [pow_one, Nat.cast_one] at h
  rw [h]
  congr 1
  norm_num

/-- Lemma 6.6: `∫ (A₁ 1_E)² = |E|`. -/
theorem lintegral_areaFun1Sq : ∫⁻ x, areaFun1Sq E x = volume E := by
  rw [lintegral_areaFun1Sq_eq hE hfin, energy1_sq hE hfin,
    ENNReal.mul_div_cancel (by norm_num) (by norm_num)]

/-- Lemma 6.6: `∫_E (A₁ 1_E)² = |E|/3`. -/
theorem setLIntegral_areaFun1Sq : ∫⁻ x in E, areaFun1Sq E x = volume E / 3 := by
  rw [setLIntegral_areaFun1Sq_eq hE hfin, energy1_mul_sq hE hfin,
    show (6 : ℝ≥0∞) = 2 * 3 by norm_num, ENNReal.div_eq_inv_mul,
    ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), ENNReal.div_eq_inv_mul,
    ← mul_assoc, ← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]

end Heat
end SFBelow
