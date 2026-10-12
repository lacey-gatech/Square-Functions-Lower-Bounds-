import SFBelow.Infrastructure

/-!
# Indicator martingales (paper, Section 2; blueprint, Chapter 3)
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

noncomputable section

namespace SFBelow

namespace Martingale

variable {Ω : Type*} {m0 : MeasurableSpace Ω} (P : Measure Ω) (ℱ : Filtration ℕ m0) (V : Set Ω)

/-- `f n = 𝔼[1_V | ℱ n]`. -/
def f (n : ℕ) : Ω → ℝ := condExp (ℱ n) P (V.indicator fun _ => (1 : ℝ))

/-- Shifted differences: `d n = f (n+1) - f n` (this is `d_{n+1}` in the paper). -/
def d (n : ℕ) : Ω → ℝ := fun ω => f P ℱ V (n + 1) ω - f P ℱ V n ω

/-- `∑_{n ≥ 1} d_n²`, valued in `[0, ∞]`. -/
def diffSqFun (ω : Ω) : ℝ≥0∞ := ∑' n, ENNReal.ofReal (d P ℱ V n ω ^ 2)

/-- `(S₀ 1_V)² = f₀² + ∑_{n ≥ 1} d_n²`. -/
def sqFun (ω : Ω) : ℝ≥0∞ := ENNReal.ofReal (f P ℱ V 0 ω ^ 2) + diffSqFun P ℱ V ω

/-- Conditional symmetry of `X` given `m`. -/
def CondSymmetric (m : MeasurableSpace Ω) (X : Ω → ℝ) : Prop :=
  ∀ A, MeasurableSet[m] A → ∀ g : ℝ → ℝ, Measurable g → (∃ C, ∀ x, |g x| ≤ C) →
    ∫ ω in A, g (X ω) ∂P = ∫ ω in A, g (-X ω) ∂P

/-- Vanishing conditional third moments. -/
def ThirdMomentsVanish : Prop :=
  ∀ n, condExp (ℱ n) P (fun ω => d P ℱ V n ω ^ 3) =ᵐ[P] 0

/-! ### Measurability, bounds and integrability -/

theorem stronglyMeasurable_f (n : ℕ) : StronglyMeasurable[ℱ n] (f P ℱ V n) :=
  stronglyMeasurable_condExp

theorem measurable_f (n : ℕ) : Measurable (f P ℱ V n) :=
  ((stronglyMeasurable_f P ℱ V n).mono (ℱ.le n)).measurable

theorem measurable_d (n : ℕ) : Measurable (d P ℱ V n) :=
  (measurable_f P ℱ V (n + 1)).sub (measurable_f P ℱ V n)

theorem aestronglyMeasurable_f (n : ℕ) : AEStronglyMeasurable (f P ℱ V n) P :=
  (measurable_f P ℱ V n).aestronglyMeasurable

theorem stronglyMeasurable_d (n : ℕ) : StronglyMeasurable[ℱ (n + 1)] (d P ℱ V n) :=
  (stronglyMeasurable_f P ℱ V (n + 1)).sub
    ((stronglyMeasurable_f P ℱ V n).mono (ℱ.mono n.le_succ))

theorem integrable_f (n : ℕ) : Integrable (f P ℱ V n) P := integrable_condExp

theorem integrable_indicator_V [IsFiniteMeasure P] (hV : MeasurableSet V) :
    Integrable (V.indicator fun _ => (1 : ℝ)) P :=
  (integrable_const 1).indicator hV

theorem f_mem_Icc [IsFiniteMeasure P] (hV : MeasurableSet V) (n : ℕ) :
    ∀ᵐ ω ∂P, f P ℱ V n ω ∈ Icc (0 : ℝ) 1 := by
  have h0 : 0 ≤ᵐ[P] f P ℱ V n :=
    condExp_nonneg (Eventually.of_forall fun ω =>
      Set.indicator_nonneg (fun _ _ => zero_le_one) ω)
  have h1 : f P ℱ V n ≤ᵐ[P] fun _ => (1 : ℝ) := by
    have := condExp_mono (m := ℱ n) (integrable_indicator_V P V hV) (integrable_const (1 : ℝ))
      (Eventually.of_forall fun ω => Set.indicator_le_self' (fun _ _ => zero_le_one) ω)
    rwa [condExp_const (ℱ.le n)] at this
  filter_upwards [h0, h1] with ω h0 h1
  exact ⟨h0, h1⟩

theorem abs_d_le [IsFiniteMeasure P] (hV : MeasurableSet V) (n : ℕ) :
    ∀ᵐ ω ∂P, |d P ℱ V n ω| ≤ 1 := by
  filter_upwards [f_mem_Icc P ℱ V hV n, f_mem_Icc P ℱ V hV (n + 1)] with ω h0 h1
  simp only [d]
  rw [abs_le]
  constructor <;> linarith [h0.1, h0.2, h1.1, h1.2]

/-- Any continuous expression in `f n` and `f k` is integrable. -/
theorem integrable_comp [IsFiniteMeasure P] (hV : MeasurableSet V) {Φ : ℝ × ℝ → ℝ}
    (hΦ : Continuous Φ) (n k : ℕ) :
    Integrable (fun ω => Φ (f P ℱ V n ω, f P ℱ V k ω)) P := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) hΦ.continuousOn
  refine Integrable.of_bound (hΦ.comp_aestronglyMeasurable
    ((aestronglyMeasurable_f P ℱ V n).prodMk (aestronglyMeasurable_f P ℱ V k))) C ?_
  filter_upwards [f_mem_Icc P ℱ V hV n, f_mem_Icc P ℱ V hV k] with ω h1 h2
  exact hC _ ⟨h1, h2⟩

theorem integrable_f_pow [IsFiniteMeasure P] (hV : MeasurableSet V) (j n : ℕ) :
    Integrable (fun ω => f P ℱ V n ω ^ j) P :=
  integrable_comp P ℱ V hV (Φ := fun p => p.1 ^ j) (by fun_prop) n n

theorem integrable_d_pow [IsFiniteMeasure P] (hV : MeasurableSet V) (j n : ℕ) :
    Integrable (fun ω => d P ℱ V n ω ^ j) P :=
  integrable_comp P ℱ V hV (Φ := fun p => (p.2 - p.1) ^ j) (by fun_prop) n (n + 1)

theorem integrable_f_pow_mul_d_pow [IsFiniteMeasure P] (hV : MeasurableSet V) (i j n : ℕ) :
    Integrable (fun ω => f P ℱ V n ω ^ i * d P ℱ V n ω ^ j) P :=
  integrable_comp P ℱ V hV (Φ := fun p => p.1 ^ i * (p.2 - p.1) ^ j) (by fun_prop) n (n + 1)

theorem abs_f_pow_le [IsFiniteMeasure P] (hV : MeasurableSet V) (j n : ℕ) :
    ∀ᵐ ω ∂P, |f P ℱ V n ω ^ j| ≤ 1 := by
  filter_upwards [f_mem_Icc P ℱ V hV n] with ω h
  rw [abs_pow, abs_of_nonneg h.1]
  exact pow_le_one₀ h.1 h.2

theorem abs_d_pow_le [IsFiniteMeasure P] (hV : MeasurableSet V) (j n : ℕ) :
    ∀ᵐ ω ∂P, |d P ℱ V n ω ^ j| ≤ 1 := by
  filter_upwards [abs_d_le P ℱ V hV n] with ω h
  rw [abs_pow]
  exact pow_le_one₀ (abs_nonneg _) h

/-! ### Conditional symmetry -/

theorem thirdMomentsVanish_of_condSymmetric [IsProbabilityMeasure P] (hV : MeasurableSet V)
    (h : ∀ n, CondSymmetric P (ℱ n) (d P ℱ V n)) : ThirdMomentsVanish P ℱ V := by
  intro n
  have hcm : Measurable fun x : ℝ => max (-1) (min 1 x) ^ 3 :=
    ((continuous_const.max (continuous_const.min continuous_id)).pow 3).measurable
  have hcb : ∃ C, ∀ x : ℝ, |max (-1) (min 1 x) ^ 3| ≤ C := ⟨1, fun x => by
    rw [abs_pow]
    refine pow_le_one₀ (abs_nonneg _) (abs_le.mpr ⟨le_max_left _ _, ?_⟩)
    exact max_le (by norm_num) (min_le_left _ _)⟩
  have hd := abs_d_le P ℱ V hV n
  have hpos : ∀ᵐ ω ∂P, max (-1) (min 1 (d P ℱ V n ω)) ^ 3 = d P ℱ V n ω ^ 3 := by
    filter_upwards [hd] with ω hω
    rw [abs_le] at hω
    rw [min_eq_right hω.2, max_eq_right hω.1]
  have hneg : ∀ᵐ ω ∂P, max (-1) (min 1 (-d P ℱ V n ω)) ^ 3 = -(d P ℱ V n ω ^ 3) := by
    filter_upwards [hd] with ω hω
    rw [abs_le] at hω
    rw [min_eq_right (by linarith), max_eq_right (by linarith)]
    ring
  have hzero : ∀ A, MeasurableSet[ℱ n] A → ∫ ω in A, d P ℱ V n ω ^ 3 ∂P = 0 := by
    intro A hA
    have h1 := h n A hA _ hcm hcb
    rw [setIntegral_congr_ae (ℱ.le n A hA) (hpos.mono fun ω hω _ => hω),
      setIntegral_congr_ae (ℱ.le n A hA) (hneg.mono fun ω hω _ => hω), integral_neg] at h1
    linarith
  refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le n) (integrable_d_pow P ℱ V hV 3 n)
    (fun s _ _ => integrableOn_zero) (fun s hs _ => ?_)
    stronglyMeasurable_zero.aestronglyMeasurable).symm
  rw [hzero s hs]
  simp

/-! ### Pulling out and orthogonality -/

/-- Integrating a bounded `ℱ n`-measurable function over `V`. -/
theorem setIntegral_eq_integral_mul_f [IsFiniteMeasure P] (hV : MeasurableSet V) {n : ℕ}
    {g : Ω → ℝ} (hg : StronglyMeasurable[ℱ n] g) (hgb : ∃ C, ∀ᵐ ω ∂P, |g ω| ≤ C) :
    ∫ ω in V, g ω ∂P = ∫ ω, g ω * f P ℱ V n ω ∂P := by
  obtain ⟨C, hC⟩ := hgb
  have hgm : AEStronglyMeasurable g P := (hg.mono (ℱ.le n)).aestronglyMeasurable
  have hgV : Integrable (g * V.indicator fun _ => (1 : ℝ)) P :=
    (integrable_indicator_V P V hV).bdd_mul hgm (hC.mono fun ω h => by rwa [Real.norm_eq_abs])
  have h1 : ∫ ω in V, g ω ∂P = ∫ ω, (g * V.indicator fun _ => (1 : ℝ)) ω ∂P := by
    rw [← integral_indicator hV]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    by_cases h : ω ∈ V <;> simp [h]
  rw [h1, ← integral_condExp (ℱ.le n)]
  refine integral_congr_ae ?_
  filter_upwards [condExp_mul_of_stronglyMeasurable_left (m := ℱ n) hg hgV
    (integrable_indicator_V P V hV)] with ω hω
  exact hω

/-- Martingale differences are orthogonal to bounded predictable functions. -/
theorem integral_mul_d_eq_zero [IsFiniteMeasure P] (hV : MeasurableSet V) {n : ℕ}
    {g : Ω → ℝ} (hg : StronglyMeasurable[ℱ n] g) (hgb : ∃ C, ∀ᵐ ω ∂P, |g ω| ≤ C) :
    ∫ ω, g ω * d P ℱ V n ω ∂P = 0 := by
  obtain ⟨C, hC⟩ := hgb
  have hgm : AEStronglyMeasurable g P := (hg.mono (ℱ.le n)).aestronglyMeasurable
  have hb : ∀ᵐ ω ∂P, ‖g ω‖ ≤ C := hC.mono fun ω h => by rwa [Real.norm_eq_abs]
  have i1 : Integrable (fun ω => g ω * f P ℱ V (n + 1) ω) P :=
    (integrable_f P ℱ V (n + 1)).bdd_mul hgm hb
  have i0 : Integrable (fun ω => g ω * f P ℱ V n ω) P := (integrable_f P ℱ V n).bdd_mul hgm hb
  have e1 := setIntegral_eq_integral_mul_f P ℱ V hV (hg.mono (ℱ.mono n.le_succ)) ⟨C, hC⟩
  have e0 := setIntegral_eq_integral_mul_f P ℱ V hV hg ⟨C, hC⟩
  simp only [d, mul_sub]
  rw [integral_sub i1 i0, ← e1, ← e0, sub_self]

/-! ### The cubic identity -/

theorem cubic_increment [IsFiniteMeasure P] (hV : MeasurableSet V) (n : ℕ) :
    ∫ ω, f P ℱ V (n + 1) ω ^ 3 ∂P - ∫ ω, f P ℱ V n ω ^ 3 ∂P =
      3 * ∫ ω, f P ℱ V n ω * d P ℱ V n ω ^ 2 ∂P + ∫ ω, d P ℱ V n ω ^ 3 ∂P := by
  have ia : Integrable (fun ω => f P ℱ V n ω ^ 2 * d P ℱ V n ω) P := by
    simpa using integrable_f_pow_mul_d_pow P ℱ V hV 2 1 n
  have ib : Integrable (fun ω => f P ℱ V n ω * d P ℱ V n ω ^ 2) P := by
    simpa using integrable_f_pow_mul_d_pow P ℱ V hV 1 2 n
  have ic := integrable_d_pow P ℱ V hV 3 n
  have iab : Integrable (fun ω => 3 * (f P ℱ V n ω ^ 2 * d P ℱ V n ω) +
      3 * (f P ℱ V n ω * d P ℱ V n ω ^ 2)) P := (ia.const_mul 3).add (ib.const_mul 3)
  have horth : ∫ ω, f P ℱ V n ω ^ 2 * d P ℱ V n ω ∂P = 0 :=
    integral_mul_d_eq_zero P ℱ V hV ((stronglyMeasurable_f P ℱ V n).pow 2)
      ⟨1, abs_f_pow_le P ℱ V hV 2 n⟩
  rw [← integral_sub (integrable_f_pow P ℱ V hV 3 (n + 1)) (integrable_f_pow P ℱ V hV 3 n)]
  have hpt : (fun ω => f P ℱ V (n + 1) ω ^ 3 - f P ℱ V n ω ^ 3) = fun ω =>
      3 * (f P ℱ V n ω ^ 2 * d P ℱ V n ω) + 3 * (f P ℱ V n ω * d P ℱ V n ω ^ 2) +
        d P ℱ V n ω ^ 3 := by
    funext ω
    simp only [d]
    ring
  rw [hpt, integral_add iab ic, integral_add (ia.const_mul 3) (ib.const_mul 3),
    integral_const_mul, integral_const_mul, horth]
  ring

theorem localization [IsFiniteMeasure P] (hV : MeasurableSet V) (n : ℕ) :
    ∫ ω in V, d P ℱ V n ω ^ 2 ∂P =
      ∫ ω, f P ℱ V n ω * d P ℱ V n ω ^ 2 ∂P + ∫ ω, d P ℱ V n ω ^ 3 ∂P := by
  have ib : Integrable (fun ω => f P ℱ V n ω * d P ℱ V n ω ^ 2) P := by
    simpa using integrable_f_pow_mul_d_pow P ℱ V hV 1 2 n
  rw [setIntegral_eq_integral_mul_f P ℱ V hV (g := fun ω => d P ℱ V n ω ^ 2)
    ((stronglyMeasurable_d P ℱ V n).pow 2) ⟨1, abs_d_pow_le P ℱ V hV 2 n⟩, ← integral_add ib (integrable_d_pow P ℱ V hV 3 n)]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only [d]
  ring

/-- The one-step identity with no symmetry assumption (Remark after Theorem 2.1). -/
theorem step_identity [IsProbabilityMeasure P] (hV : MeasurableSet V) (n : ℕ) :
    ∫ ω in V, d P ℱ V n ω ^ 2 ∂P =
      (∫ ω, f P ℱ V (n + 1) ω ^ 3 ∂P - ∫ ω, f P ℱ V n ω ^ 3 ∂P) / 3 +
        2 / 3 * ∫ ω, d P ℱ V n ω ^ 3 ∂P := by
  have h1 := cubic_increment P ℱ V hV n
  have h2 := localization P ℱ V hV n
  linarith

theorem integral_d_cube_eq_zero [IsFiniteMeasure P] (h3 : ThirdMomentsVanish P ℱ V) (n : ℕ) :
    ∫ ω, d P ℱ V n ω ^ 3 ∂P = 0 := by
  rw [← integral_condExp (ℱ.le n), integral_congr_ae (h3 n)]
  simp

theorem finite_identity [IsProbabilityMeasure P] (hV : MeasurableSet V)
    (h3 : ThirdMomentsVanish P ℱ V) (N : ℕ) :
    ∫ ω in V, ∑ n ∈ Finset.range N, d P ℱ V n ω ^ 2 ∂P =
      (∫ ω, f P ℱ V N ω ^ 3 ∂P - ∫ ω, f P ℱ V 0 ω ^ 3 ∂P) / 3 := by
  rw [integral_finsetSum _ fun n _ => (integrable_d_pow P ℱ V hV 2 n).integrableOn]
  simp_rw [step_identity P ℱ V hV, integral_d_cube_eq_zero P ℱ V h3, mul_zero, add_zero]
  rw [← Finset.sum_div, Finset.sum_range_sub (fun n => ∫ ω, f P ℱ V n ω ^ 3 ∂P)]

/-! ### Passage to the limit -/

theorem tendsto_integral_f_cube [IsProbabilityMeasure P] (hV : MeasurableSet V)
    (hconv : ∀ᵐ ω ∂P, Tendsto (fun n => f P ℱ V n ω) atTop (𝓝 (V.indicator 1 ω))) :
    Tendsto (fun N => ∫ ω, f P ℱ V N ω ^ 3 ∂P) atTop (𝓝 (P.real V)) := by
  have hlim : ∫ ω, (V.indicator (1 : Ω → ℝ) ω) ^ 3 ∂P = P.real V := by
    rw [show (fun ω => (V.indicator (1 : Ω → ℝ) ω) ^ 3) = V.indicator 1 from
      funext fun ω => by by_cases h : ω ∈ V <;> simp [h]]
    exact integral_indicator_one hV
  rw [← hlim]
  refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    (fun N => (integrable_f_pow P ℱ V hV 3 N).aestronglyMeasurable) (integrable_const 1)
    (fun N => ?_) ?_
  · filter_upwards [abs_f_pow_le P ℱ V hV 3 N] with ω h
    rwa [Real.norm_eq_abs]
  · filter_upwards [hconv] with ω h
    exact h.pow 3

theorem lintegral_diffSqFun_eq_iSup [IsProbabilityMeasure P] (_hV : MeasurableSet V) :
    ∫⁻ ω in V, diffSqFun P ℱ V ω ∂P =
      ⨆ N : ℕ, ∫⁻ ω in V, ∑ n ∈ Finset.range N, ENNReal.ofReal (d P ℱ V n ω ^ 2) ∂P := by
  have hmeas : ∀ N : ℕ, Measurable fun ω =>
      ∑ n ∈ Finset.range N, ENNReal.ofReal (d P ℱ V n ω ^ 2) :=
    fun N => Finset.measurable_sum _ fun n _ =>
      ((measurable_d P ℱ V n).pow_const 2).ennreal_ofReal
  have hmono : Monotone fun (N : ℕ) (ω : Ω) =>
      ∑ n ∈ Finset.range N, ENNReal.ofReal (d P ℱ V n ω ^ 2) :=
    fun N M hNM ω => Finset.sum_le_sum_of_subset (Finset.range_mono hNM)
  rw [← lintegral_iSup hmeas hmono]
  exact lintegral_congr fun ω => ENNReal.tsum_eq_iSup_nat

/-- Abstract core: convergence `f n → 1_V` is a hypothesis. -/
theorem core_identity [IsProbabilityMeasure P] (hV : MeasurableSet V)
    (h3 : ThirdMomentsVanish P ℱ V)
    (hconv : ∀ᵐ ω ∂P, Tendsto (fun n => f P ℱ V n ω) atTop (𝓝 (V.indicator 1 ω))) :
    ∫⁻ ω in V, diffSqFun P ℱ V ω ∂P =
      ENNReal.ofReal ((P.real V - ∫ ω, f P ℱ V 0 ω ^ 3 ∂P) / 3) := by
  have hbN : ∀ N : ℕ, ∫⁻ ω in V, ∑ n ∈ Finset.range N, ENNReal.ofReal (d P ℱ V n ω ^ 2) ∂P =
      ENNReal.ofReal ((∫ ω, f P ℱ V N ω ^ 3 ∂P - ∫ ω, f P ℱ V 0 ω ^ 3 ∂P) / 3) := by
    intro N
    have hint : Integrable (fun ω => ∑ n ∈ Finset.range N, d P ℱ V n ω ^ 2) (P.restrict V) :=
      (integrable_finsetSum _ fun n _ => integrable_d_pow P ℱ V hV 2 n).integrableOn
    rw [← finite_identity P ℱ V hV h3 N, ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun ω => Finset.sum_nonneg fun n _ => sq_nonneg _)]
    exact lintegral_congr fun ω => (ENNReal.ofReal_sum_of_nonneg fun n _ => sq_nonneg _).symm
  have hmono : Monotone fun N : ℕ =>
      ∫⁻ ω in V, ∑ n ∈ Finset.range N, ENNReal.ofReal (d P ℱ V n ω ^ 2) ∂P :=
    fun N M h => lintegral_mono fun ω => Finset.sum_le_sum_of_subset (Finset.range_mono h)
  have h2 : Tendsto (fun N : ℕ =>
      ∫⁻ ω in V, ∑ n ∈ Finset.range N, ENNReal.ofReal (d P ℱ V n ω ^ 2) ∂P) atTop
      (𝓝 (ENNReal.ofReal ((P.real V - ∫ ω, f P ℱ V 0 ω ^ 3 ∂P) / 3))) := by
    rw [show (fun N : ℕ => ∫⁻ ω in V, ∑ n ∈ Finset.range N,
        ENNReal.ofReal (d P ℱ V n ω ^ 2) ∂P) = _ from funext hbN]
    exact ENNReal.tendsto_ofReal
      (((tendsto_integral_f_cube P ℱ V hV hconv).sub_const _).div_const 3)
  rw [lintegral_diffSqFun_eq_iSup P ℱ V hV]
  exact tendsto_nhds_unique (tendsto_atTop_iSup hmono) h2

/-- Lévy's upward theorem in the present setting. -/
theorem tendsto_f_of_measurableSet_iSup [IsProbabilityMeasure P]
    (hV : MeasurableSet[⨆ n, ℱ n] V) :
    ∀ᵐ ω ∂P, Tendsto (fun n => f P ℱ V n ω) atTop (𝓝 (V.indicator 1 ω)) := by
  have hV' : MeasurableSet V := iSup_le (fun n => ℱ.le n) V hV
  exact Integrable.tendsto_ae_condExp (ℱ := ℱ) ((integrable_const 1).indicator hV')
    (stronglyMeasurable_const.indicator hV)

theorem setIntegral_f_zero_sq [IsProbabilityMeasure P] (hV : MeasurableSet V) :
    ∫ ω in V, f P ℱ V 0 ω ^ 2 ∂P = ∫ ω, f P ℱ V 0 ω ^ 3 ∂P := by
  rw [setIntegral_eq_integral_mul_f P ℱ V hV (g := fun ω => f P ℱ V 0 ω ^ 2)
    ((stronglyMeasurable_f P ℱ V 0).pow 2) ⟨1, abs_f_pow_le P ℱ V hV 2 0⟩]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  ring

theorem integral_f_zero_cube_nonneg [IsProbabilityMeasure P] (hV : MeasurableSet V) :
    0 ≤ ∫ ω, f P ℱ V 0 ω ^ 3 ∂P :=
  integral_nonneg_of_ae (by
    filter_upwards [f_mem_Icc P ℱ V hV 0] with ω h
    exact pow_nonneg h.1 3)

theorem integral_f_zero_cube_le [IsProbabilityMeasure P] (hV : MeasurableSet V) :
    ∫ ω, f P ℱ V 0 ω ^ 3 ∂P ≤ P.real V := by
  calc ∫ ω, f P ℱ V 0 ω ^ 3 ∂P ≤ ∫ ω, f P ℱ V 0 ω ∂P :=
        integral_mono_ae (integrable_f_pow P ℱ V hV 3 0) (integrable_f P ℱ V 0) (by
          filter_upwards [f_mem_Icc P ℱ V hV 0] with ω h
          exact pow_le_of_le_one h.1 h.2 (by norm_num))
    _ = P.real V := by
        simp only [f]
        rw [integral_condExp (ℱ.le 0)]
        exact integral_indicator_one hV

/-- Theorem 2.1, identity (2.3). -/
theorem difference_identity [IsProbabilityMeasure P] (hV : MeasurableSet[⨆ n, ℱ n] V)
    (h3 : ThirdMomentsVanish P ℱ V) :
    ∫⁻ ω in V, diffSqFun P ℱ V ω ∂P =
      ENNReal.ofReal ((P.real V - ∫ ω, f P ℱ V 0 ω ^ 3 ∂P) / 3) :=
  core_identity P ℱ V (iSup_le (fun n => ℱ.le n) V hV) h3
    (tendsto_f_of_measurableSet_iSup P ℱ V hV)

/-- Theorem 2.1, identity (2.2). -/
theorem main_identity [IsProbabilityMeasure P] (hV : MeasurableSet[⨆ n, ℱ n] V)
    (h3 : ThirdMomentsVanish P ℱ V) :
    ∫⁻ ω in V, sqFun P ℱ V ω ∂P =
      ENNReal.ofReal ((P.real V + 2 * ∫ ω, f P ℱ V 0 ω ^ 3 ∂P) / 3) := by
  have hV' : MeasurableSet V := iSup_le (fun n => ℱ.le n) V hV
  have hc0 := integral_f_zero_cube_nonneg P ℱ V hV'
  have hcV := integral_f_zero_cube_le P ℱ V hV'
  simp only [sqFun]
  rw [lintegral_add_left ((measurable_f P ℱ V 0).pow_const 2).ennreal_ofReal,
    difference_identity P ℱ V hV h3,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_f_pow P ℱ V hV' 2 0).integrableOn
      (Eventually.of_forall fun ω => sq_nonneg _),
    setIntegral_f_zero_sq P ℱ V hV', ← ENNReal.ofReal_add hc0 (by linarith)]
  congr 1
  ring

/-- Theorem 2.1, lower bound. -/
theorem main_lower_bound [IsProbabilityMeasure P] (hV : MeasurableSet[⨆ n, ℱ n] V)
    (h3 : ThirdMomentsVanish P ℱ V) :
    P V / 3 ≤ ∫⁻ ω in V, sqFun P ℱ V ω ∂P := by
  have hc0 := integral_f_zero_cube_nonneg P ℱ V (iSup_le (fun n => ℱ.le n) V hV)
  have hPV : P V / 3 = ENNReal.ofReal (P.real V / 3) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_ofNat, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top P V)]
  rw [hPV, main_identity P ℱ V hV h3]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-! ### Second moments (used in Chapter 3) -/

theorem integrable_d (n : ℕ) : Integrable (d P ℱ V n) P :=
  (integrable_f P ℱ V (n + 1)).sub (integrable_f P ℱ V n)

omit ℱ V in
theorem integrable_mul_of_bound {g u : Ω → ℝ} (hgm : AEStronglyMeasurable g P) {C : ℝ}
    (hC : ∀ᵐ ω ∂P, |g ω| ≤ C) (hu : Integrable u P) : Integrable (fun ω => g ω * u ω) P :=
  hu.bdd_mul hgm (hC.mono fun ω h => by rwa [Real.norm_eq_abs])

theorem integral_mul_sum_d_sq_eq [IsFiniteMeasure P] (hV : MeasurableSet V) {m N : ℕ}
    (hmN : m ≤ N) {g : Ω → ℝ} (hg : StronglyMeasurable[ℱ m] g) (hgb : ∃ C, ∀ᵐ ω ∂P, |g ω| ≤ C) :
    ∫ ω, g ω * ∑ n ∈ Finset.Ico m N, d P ℱ V n ω ^ 2 ∂P =
      ∫ ω, g ω * (f P ℱ V N ω ^ 2 - f P ℱ V m ω ^ 2) ∂P := by
  obtain ⟨C, hC⟩ := hgb
  have hgm : AEStronglyMeasurable g P := (hg.mono (ℱ.le m)).aestronglyMeasurable
  induction N, hmN using Nat.le_induction with
  | base => simp
  | succ N hmN ih =>
    have hgN : StronglyMeasurable[ℱ N] (fun ω => g ω * f P ℱ V N ω) :=
      (hg.mono (ℱ.mono hmN)).mul (stronglyMeasurable_f P ℱ V N)
    have hb : ∀ᵐ ω ∂P, |g ω * f P ℱ V N ω| ≤ C := by
      filter_upwards [hC, f_mem_Icc P ℱ V hV N] with ω h1 h2
      rw [abs_mul, abs_of_nonneg h2.1]
      nlinarith [abs_nonneg (g ω), h2.1, h2.2]
    have horth := integral_mul_d_eq_zero P ℱ V hV hgN ⟨C, hb⟩
    have i1 : Integrable (fun ω => g ω * ∑ n ∈ Finset.Ico m N, d P ℱ V n ω ^ 2) P :=
      integrable_mul_of_bound P hgm hC
        (integrable_finsetSum _ fun n _ => integrable_d_pow P ℱ V hV 2 n)
    have i2 : Integrable (fun ω => g ω * d P ℱ V N ω ^ 2) P :=
      integrable_mul_of_bound P hgm hC (integrable_d_pow P ℱ V hV 2 N)
    have i3 : Integrable (fun ω => g ω * (f P ℱ V N ω ^ 2 - f P ℱ V m ω ^ 2)) P :=
      integrable_mul_of_bound P hgm hC
        ((integrable_f_pow P ℱ V hV 2 N).sub (integrable_f_pow P ℱ V hV 2 m))
    have i4 : Integrable (fun ω => g ω * f P ℱ V N ω * d P ℱ V N ω) P :=
      integrable_mul_of_bound P (hgN.mono (ℱ.le N)).aestronglyMeasurable hb
        (integrable_d P ℱ V N)
    have i34 : Integrable (fun ω => g ω * (f P ℱ V N ω ^ 2 - f P ℱ V m ω ^ 2) +
        g ω * d P ℱ V N ω ^ 2) P := i3.add i2
    have hpt : (fun ω => g ω * (f P ℱ V (N + 1) ω ^ 2 - f P ℱ V m ω ^ 2)) = fun ω =>
        g ω * (f P ℱ V N ω ^ 2 - f P ℱ V m ω ^ 2) + g ω * d P ℱ V N ω ^ 2 +
          2 * (g ω * f P ℱ V N ω * d P ℱ V N ω) := by
      funext ω
      simp only [d]
      ring
    simp_rw [Finset.sum_Ico_succ_top hmN]
    rw [hpt, integral_add i34 (i4.const_mul 2),
      integral_const_mul, horth, mul_zero, add_zero, integral_add i3 i2, ← ih,
      ← integral_add i1 i2]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only
    ring

theorem integral_mul_sum_d_sq_le [IsFiniteMeasure P] (hV : MeasurableSet V) {m N : ℕ}
    (hmN : m ≤ N) {g : Ω → ℝ} (hg : StronglyMeasurable[ℱ m] g) (hgb : ∃ C, ∀ᵐ ω ∂P, |g ω| ≤ C)
    (hg0 : 0 ≤ g) :
    ∫ ω, g ω * ∑ n ∈ Finset.Ico m N, d P ℱ V n ω ^ 2 ∂P ≤ 1 / 4 * ∫ ω, g ω ∂P := by
  obtain ⟨C, hC⟩ := hgb
  have hgm : AEStronglyMeasurable g P := (hg.mono (ℱ.le m)).aestronglyMeasurable
  have hgi : Integrable g P := Integrable.of_bound hgm C (hC.mono fun ω h => by
    rwa [Real.norm_eq_abs])
  rw [integral_mul_sum_d_sq_eq P ℱ V hV hmN hg ⟨C, hC⟩]
  have iN2 : Integrable (fun ω => g ω * f P ℱ V N ω ^ 2) P :=
    integrable_mul_of_bound P hgm hC (integrable_f_pow P ℱ V hV 2 N)
  have im2 : Integrable (fun ω => g ω * f P ℱ V m ω ^ 2) P :=
    integrable_mul_of_bound P hgm hC (integrable_f_pow P ℱ V hV 2 m)
  have iN : Integrable (fun ω => g ω * f P ℱ V N ω) P :=
    integrable_mul_of_bound P hgm hC (integrable_f P ℱ V N)
  have im : Integrable (fun ω => g ω * f P ℱ V m ω) P :=
    integrable_mul_of_bound P hgm hC (integrable_f P ℱ V m)
  have imm : Integrable (fun ω => g ω * f P ℱ V m ω - g ω * f P ℱ V m ω ^ 2) P := im.sub im2
  have hpull : ∫ ω, g ω * f P ℱ V N ω ∂P = ∫ ω, g ω * f P ℱ V m ω ∂P := by
    rw [← setIntegral_eq_integral_mul_f P ℱ V hV (hg.mono (ℱ.mono hmN)) ⟨C, hC⟩,
      setIntegral_eq_integral_mul_f P ℱ V hV hg ⟨C, hC⟩]
  calc ∫ ω, g ω * (f P ℱ V N ω ^ 2 - f P ℱ V m ω ^ 2) ∂P
      = (∫ ω, g ω * f P ℱ V N ω ^ 2 ∂P) - ∫ ω, g ω * f P ℱ V m ω ^ 2 ∂P := by
        rw [← integral_sub iN2 im2]
        refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
        simp only
        ring
    _ ≤ (∫ ω, g ω * f P ℱ V N ω ∂P) - ∫ ω, g ω * f P ℱ V m ω ^ 2 ∂P := by
        refine sub_le_sub_right (integral_mono_ae iN2 iN ?_) _
        filter_upwards [f_mem_Icc P ℱ V hV N] with ω h
        exact mul_le_mul_of_nonneg_left (pow_le_of_le_one h.1 h.2 two_ne_zero) (hg0 ω)
    _ = ∫ ω, (g ω * f P ℱ V m ω - g ω * f P ℱ V m ω ^ 2) ∂P := by
        rw [hpull, integral_sub im im2]
    _ ≤ ∫ ω, 1 / 4 * g ω ∂P := by
        refine integral_mono_ae imm (hgi.const_mul _) (Eventually.of_forall fun ω => ?_)
        nlinarith [mul_nonneg (hg0 ω) (sq_nonneg (f P ℱ V m ω - 1 / 2))]
    _ = 1 / 4 * ∫ ω, g ω ∂P := integral_const_mul _ _

/-- `(∑ a_n)² = ∑ a_n (a_n + 2 ∑_{k > n} a_k)`. -/
theorem sq_sum_range_eq (a : ℕ → ℝ) (N : ℕ) :
    (∑ n ∈ Finset.range N, a n) ^ 2 =
      ∑ n ∈ Finset.range N, a n * (a n + 2 * ∑ k ∈ Finset.Ico (n + 1) N, a k) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h1 : ∀ n ∈ Finset.range N, a n * (a n + 2 * ∑ k ∈ Finset.Ico (n + 1) (N + 1), a k) =
        a n * (a n + 2 * ∑ k ∈ Finset.Ico (n + 1) N, a k) + 2 * a n * a N := fun n hn => by
      rw [Finset.sum_Ico_succ_top (by simp at hn; omega) a]
      ring
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_congr rfl h1,
      Finset.sum_add_distrib, Finset.Ico_self, Finset.sum_empty, add_sq, ih, ← Finset.sum_mul,
      ← Finset.mul_sum]
    ring

theorem integrable_partial_sq_sq [IsFiniteMeasure P] (hV : MeasurableSet V) (N : ℕ) :
    Integrable (fun ω => (∑ n ∈ Finset.range N, d P ℱ V n ω ^ 2) ^ 2) P := by
  have hm : AEStronglyMeasurable (fun ω => (∑ n ∈ Finset.range N, d P ℱ V n ω ^ 2) ^ 2) P :=
    ((Finset.measurable_sum _ fun n _ =>
      (measurable_d P ℱ V n).pow_const 2).pow_const 2).aestronglyMeasurable
  refine Integrable.of_bound hm ((N : ℝ) ^ 2) ?_
  filter_upwards [ae_all_iff.mpr fun n => abs_d_le P ℱ V hV n] with ω h
  have hs0 : 0 ≤ ∑ n ∈ Finset.range N, d P ℱ V n ω ^ 2 := Finset.sum_nonneg fun n _ => sq_nonneg _
  have hs : ∑ n ∈ Finset.range N, d P ℱ V n ω ^ 2 ≤ N := by
    calc ∑ n ∈ Finset.range N, d P ℱ V n ω ^ 2 ≤ ∑ n ∈ Finset.range N, (1 : ℝ) :=
          Finset.sum_le_sum fun n _ => by
            have := abs_le.mp (h n)
            nlinarith [this.1, this.2]
      _ = N := by simp
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hs0 2)]
  exact pow_le_pow_left₀ hs0 hs 2

theorem integral_partial_sq_sq_le [IsProbabilityMeasure P] (hV : MeasurableSet V) (N : ℕ) :
    ∫ ω, (∑ n ∈ Finset.range N, d P ℱ V n ω ^ 2) ^ 2 ∂P ≤ 3 / 8 := by
  have hT : ∀ n ∈ Finset.range N,
      ∫ ω, d P ℱ V n ω ^ 2 * ∑ k ∈ Finset.Ico (n + 1) N, d P ℱ V k ω ^ 2 ∂P ≤
        1 / 4 * ∫ ω, d P ℱ V n ω ^ 2 ∂P := fun n hn =>
    integral_mul_sum_d_sq_le P ℱ V hV (by simp at hn; omega)
      (g := fun ω => d P ℱ V n ω ^ 2) ((stronglyMeasurable_d P ℱ V n).pow 2)
      ⟨1, abs_d_pow_le P ℱ V hV 2 n⟩ (fun ω => sq_nonneg _)
  have hsum : ∑ n ∈ Finset.range N, ∫ ω, d P ℱ V n ω ^ 2 ∂P ≤ 1 / 4 := by
    have h := integral_mul_sum_d_sq_le P ℱ V hV (Nat.zero_le N) (g := fun _ => (1 : ℝ))
      stronglyMeasurable_const ⟨1, Eventually.of_forall fun _ => by simp⟩ (fun _ => zero_le_one)
    rw [← Finset.range_eq_Ico] at h
    simp only [one_mul, integral_const, smul_eq_mul, mul_one] at h
    rw [integral_finsetSum _ fun n _ => integrable_d_pow P ℱ V hV 2 n] at h
    simpa using h
  have h4 : ∀ n, ∫ ω, d P ℱ V n ω ^ 4 ∂P ≤ ∫ ω, d P ℱ V n ω ^ 2 ∂P := fun n =>
    integral_mono_ae (integrable_d_pow P ℱ V hV 4 n) (integrable_d_pow P ℱ V hV 2 n) (by
      filter_upwards [abs_d_le P ℱ V hV n] with ω h
      have hab := abs_le.mp h
      have h2 : d P ℱ V n ω ^ 2 ≤ 1 := by nlinarith [hab.1, hab.2]
      have h3 : d P ℱ V n ω ^ 4 = d P ℱ V n ω ^ 2 * d P ℱ V n ω ^ 2 := by ring
      rw [h3]
      nlinarith [sq_nonneg (d P ℱ V n ω)])
  have hint : ∀ n ∈ Finset.range N, Integrable (fun ω => d P ℱ V n ω ^ 4 +
      2 * (d P ℱ V n ω ^ 2 * ∑ k ∈ Finset.Ico (n + 1) N, d P ℱ V k ω ^ 2)) P := fun n _ =>
    (integrable_d_pow P ℱ V hV 4 n).add ((integrable_mul_of_bound P
      ((measurable_d P ℱ V n).pow_const 2).aestronglyMeasurable (abs_d_pow_le P ℱ V hV 2 n)
      (integrable_finsetSum _ fun k _ => integrable_d_pow P ℱ V hV 2 k)).const_mul 2)
  have hexp : (fun ω => (∑ n ∈ Finset.range N, d P ℱ V n ω ^ 2) ^ 2) = fun ω =>
      ∑ n ∈ Finset.range N, (d P ℱ V n ω ^ 4 +
        2 * (d P ℱ V n ω ^ 2 * ∑ k ∈ Finset.Ico (n + 1) N, d P ℱ V k ω ^ 2)) := by
    funext ω
    rw [sq_sum_range_eq]
    exact Finset.sum_congr rfl fun n _ => by ring
  rw [hexp, integral_finsetSum _ hint]
  calc ∑ n ∈ Finset.range N, ∫ ω, (d P ℱ V n ω ^ 4 +
        2 * (d P ℱ V n ω ^ 2 * ∑ k ∈ Finset.Ico (n + 1) N, d P ℱ V k ω ^ 2)) ∂P
      = ∑ n ∈ Finset.range N, ((∫ ω, d P ℱ V n ω ^ 4 ∂P) +
          2 * ∫ ω, d P ℱ V n ω ^ 2 * ∑ k ∈ Finset.Ico (n + 1) N, d P ℱ V k ω ^ 2 ∂P) := by
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [integral_add (integrable_d_pow P ℱ V hV 4 n) ((integrable_mul_of_bound P
          ((measurable_d P ℱ V n).pow_const 2).aestronglyMeasurable (abs_d_pow_le P ℱ V hV 2 n)
          (integrable_finsetSum _ fun k _ => integrable_d_pow P ℱ V hV 2 k)).const_mul 2),
          integral_const_mul]
    _ ≤ ∑ n ∈ Finset.range N, (3 / 2 * ∫ ω, d P ℱ V n ω ^ 2 ∂P) :=
        Finset.sum_le_sum fun n hn => by linarith [h4 n, hT n hn]
    _ = 3 / 2 * ∑ n ∈ Finset.range N, ∫ ω, d P ℱ V n ω ^ 2 ∂P := (Finset.mul_sum _ _ _).symm
    _ ≤ 3 / 8 := by linarith

theorem lintegral_diffSqFun_sq_le [IsProbabilityMeasure P] (hV : MeasurableSet V) :
    ∫⁻ ω, diffSqFun P ℱ V ω ^ 2 ∂P ≤ ENNReal.ofReal (3 / 8) := by
  have hmeas : ∀ N : ℕ, Measurable fun ω =>
      (∑ n ∈ Finset.range N, ENNReal.ofReal (d P ℱ V n ω ^ 2)) ^ 2 :=
    fun N => (Finset.measurable_sum _ fun n _ =>
      ((measurable_d P ℱ V n).pow_const 2).ennreal_ofReal).pow_const 2
  have hmono : Monotone fun (N : ℕ) (ω : Ω) =>
      (∑ n ∈ Finset.range N, ENNReal.ofReal (d P ℱ V n ω ^ 2)) ^ 2 :=
    fun N M h ω => pow_le_pow_left₀ zero_le
      (Finset.sum_le_sum_of_subset (Finset.range_mono h)) 2
  have hsup : ∀ ω, diffSqFun P ℱ V ω ^ 2 =
      ⨆ N : ℕ, (∑ n ∈ Finset.range N, ENNReal.ofReal (d P ℱ V n ω ^ 2)) ^ 2 := fun ω => by
    rw [diffSqFun, ENNReal.tsum_eq_iSup_nat]
    exact Monotone.map_iSup_of_continuousAt (f := fun x : ℝ≥0∞ => x ^ 2)
      (ENNReal.continuous_pow 2).continuousAt (fun a b h => pow_le_pow_left₀ zero_le h 2)
      (by simp)
  rw [lintegral_congr hsup, lintegral_iSup hmeas hmono]
  refine iSup_le fun N => ?_
  have hpt : ∀ ω, (∑ n ∈ Finset.range N, ENNReal.ofReal (d P ℱ V n ω ^ 2)) ^ 2 =
      ENNReal.ofReal ((∑ n ∈ Finset.range N, d P ℱ V n ω ^ 2) ^ 2) := fun ω => by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun n _ => sq_nonneg _),
      ← ENNReal.ofReal_pow (Finset.sum_nonneg fun n _ => sq_nonneg _)]
  rw [lintegral_congr hpt, ← ofReal_integral_eq_lintegral_ofReal
    (integrable_partial_sq_sq P ℱ V hV N) (Eventually.of_forall fun ω => sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (integral_partial_sq_sq_le P ℱ V hV N)

end Martingale

/-! ### Dyadic martingales on an interval -/

/-- The σ-algebra generated by the dyadic intervals of length `2^m`. -/
@[instance_reducible]
def dyadicSigma (m : ℤ) : MeasurableSpace ℝ :=
  MeasurableSpace.comap (fun x : ℝ => ⌊x / (2 : ℝ) ^ m⌋) ⊤

/-- Finer scales give finer σ-algebras. -/
theorem dyadicSigma_mono {m m' : ℤ} (h : m' ≤ m) : dyadicSigma m ≤ dyadicSigma m' := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = m' + k := ⟨(m - m').toNat, by omega⟩
  have hfac : (fun x : ℝ => ⌊x / (2 : ℝ) ^ (m' + (k : ℤ))⌋) =
      (fun j : ℤ => j / ((2 ^ k : ℕ) : ℤ)) ∘ fun x : ℝ => ⌊x / (2 : ℝ) ^ m'⌋ := by
    funext x
    simp only [Function.comp]
    rw [← Int.floor_div_natCast]
    congr 1
    rw [zpow_add₀ two_ne_zero, zpow_natCast]
    push_cast
    ring
  unfold dyadicSigma
  rw [hfac, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono le_top

theorem dyadicSigma_le (m : ℤ) : dyadicSigma m ≤ (inferInstance : MeasurableSpace ℝ) :=
  Measurable.comap_le (Int.measurable_floor.comp (measurable_id.div_const _))

theorem mem_toSet_iff_floor {J : DyadicInterval} {x : ℝ} :
    x ∈ J.toSet ↔ ⌊x / (2 : ℝ) ^ J.scale⌋ = J.pos :=
  ⟨fun hx => congrArg DyadicInterval.pos (DyadicInterval.containing_eq_of_mem hx), fun h => by
    have := DyadicInterval.mem_containing J.scale x
    simp only [DyadicInterval.containing, h] at this
    exact this⟩

theorem measurableSet_dyadicSigma_toSet (J : DyadicInterval) :
    MeasurableSet[dyadicSigma J.scale] J.toSet :=
  MeasurableSpace.measurableSet_comap.mpr ⟨{J.pos}, MeasurableSpace.measurableSet_top, by
    ext x
    simp only [mem_preimage, mem_singleton_iff]
    exact mem_toSet_iff_floor.symm⟩

/-- Filtration of successive dyadic refinements of `I`. -/
def localFiltration (I : DyadicInterval) : Filtration ℕ (inferInstance : MeasurableSpace ℝ) where
  seq k := dyadicSigma (I.scale - k)
  mono' _ _ hij := dyadicSigma_mono (by omega)
  le' k := dyadicSigma_le _

/-- Normalized Lebesgue measure on `I`. -/
def localMeasure (I : DyadicInterval) : Measure ℝ :=
  (ENNReal.ofReal I.length)⁻¹ • volume.restrict I.toSet

theorem ofReal_length_inv_ne_zero (I : DyadicInterval) : (ENNReal.ofReal I.length)⁻¹ ≠ 0 :=
  ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top

theorem ofReal_length_inv_ne_top (I : DyadicInterval) : (ENNReal.ofReal I.length)⁻¹ ≠ ∞ :=
  ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr I.length_pos).ne'

instance isProbabilityMeasure_localMeasure (I : DyadicInterval) :
    IsProbabilityMeasure (localMeasure I) := by
  constructor
  rw [localMeasure, Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ, univ_inter,
    I.volume_toSet, smul_eq_mul,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr I.length_pos).ne' ENNReal.ofReal_ne_top]

theorem ae_localMeasure_iff (I : DyadicInterval) {p : ℝ → Prop} :
    (∀ᵐ x ∂(localMeasure I), p x) ↔ ∀ᵐ x ∂(volume.restrict I.toSet), p x :=
  ⟨fun h => (Measure.absolutelyContinuous_smul (ofReal_length_inv_ne_zero I)).ae_le h,
    fun h => Measure.smul_absolutelyContinuous.ae_le h⟩

theorem ae_mem_localMeasure (I : DyadicInterval) : ∀ᵐ x ∂(localMeasure I), x ∈ I.toSet :=
  (ae_localMeasure_iff I).mpr (ae_restrict_mem I.measurableSet_toSet)

theorem integrableOn_of_localMeasure (I : DyadicInterval) {g : ℝ → ℝ}
    (hg : Integrable g (localMeasure I)) : IntegrableOn g I.toSet :=
  (integrable_smul_measure (ofReal_length_inv_ne_zero I) (ofReal_length_inv_ne_top I)).mp hg

theorem setIntegral_localMeasure_of_subset (I : DyadicInterval) {J : DyadicInterval}
    (h : J.toSet ⊆ I.toSet) (F : ℝ → ℝ) :
    ∫ x in J.toSet, F x ∂(localMeasure I) =
      (ENNReal.ofReal I.length)⁻¹.toReal * ∫ x in J.toSet, F x := by
  rw [localMeasure, Measure.restrict_smul, integral_smul_measure,
    Measure.restrict_restrict J.measurableSet_toSet, inter_eq_left.mpr h, smul_eq_mul]

theorem setIntegral_localMeasure_of_disjoint (I : DyadicInterval) {J : DyadicInterval}
    (h : Disjoint J.toSet I.toSet) (F : ℝ → ℝ) : ∫ x in J.toSet, F x ∂(localMeasure I) = 0 := by
  rw [localMeasure, Measure.restrict_smul, integral_smul_measure,
    Measure.restrict_restrict J.measurableSet_toSet, h.inter_eq, Measure.restrict_empty,
    integral_zero_measure, smul_zero]

/-- The average of `g` over the dyadic interval of length `2^m` containing `x`. -/
def dyadicAvg (g : ℝ → ℝ) (m : ℤ) (x : ℝ) : ℝ :=
  (∫ y in (DyadicInterval.containing m x).toSet, g y) / (DyadicInterval.containing m x).length

theorem condExp_dyadicSigma (I : DyadicInterval) {m : ℤ} (hm : m ≤ I.scale) {g : ℝ → ℝ}
    (hg : Integrable g (localMeasure I)) :
    condExp (dyadicSigma m) (localMeasure I) g =ᵐ[localMeasure I]
      fun x => (∫ y in (DyadicInterval.containing m x).toSet, g y) /
        (DyadicInterval.containing m x).length := by
  change condExp (dyadicSigma m) (localMeasure I) g =ᵐ[localMeasure I] dyadicAvg g m
  have hmeas : Measurable[dyadicSigma m] (dyadicAvg g m) := by
    have : dyadicAvg g m = (fun j : ℤ => (∫ y in (⟨m, j⟩ : DyadicInterval).toSet, g y) /
        (⟨m, j⟩ : DyadicInterval).length) ∘ fun x : ℝ => ⌊x / (2 : ℝ) ^ m⌋ := rfl
    rw [this]
    exact (measurable_of_countable _).comp (comap_measurable _)
  have hgI := integrableOn_of_localMeasure I hg
  have hsub : ∀ x ∈ I.toSet, (DyadicInterval.containing m x).toSet ⊆ I.toSet := fun x hx => by
    rcases DyadicInterval.disjoint_or_subset (DyadicInterval.containing m x) I hm with hd | hs
    · exact absurd hx (Set.disjoint_left.mp hd (DyadicInterval.mem_containing m x))
    · exact hs
  have hbound : ∀ x ∈ I.toSet, |dyadicAvg g m x| ≤ (∫ y in I.toSet, |g y|) / (2 : ℝ) ^ m := by
    intro x hx
    rw [dyadicAvg, abs_div, abs_of_pos (DyadicInterval.length_pos _)]
    change |∫ y in (DyadicInterval.containing m x).toSet, g y| / (2 : ℝ) ^ m ≤ _
    rw [div_le_div_iff_of_pos_right (zpow_pos (by norm_num) _)]
    exact abs_integral_le_integral_abs.trans (setIntegral_mono_set hgI.abs
      (Eventually.of_forall fun _ => abs_nonneg _) (hsub x hx).eventuallyLE)
  have hhi : Integrable (dyadicAvg g m) (localMeasure I) := by
    refine Integrable.of_bound (hmeas.mono (dyadicSigma_le m) le_rfl).aestronglyMeasurable
      ((∫ y in I.toSet, |g y|) / (2 : ℝ) ^ m) ?_
    filter_upwards [ae_mem_localMeasure I] with x hx
    rw [Real.norm_eq_abs]
    exact hbound x hx
  have hterm : ∀ J : DyadicInterval, J.scale = m →
      ∫ x in J.toSet, dyadicAvg g m x ∂(localMeasure I) =
        ∫ x in J.toSet, g x ∂(localMeasure I) := by
    intro J hJ
    rcases DyadicInterval.disjoint_or_subset J I (hJ ▸ hm) with hd | hs
    · rw [setIntegral_localMeasure_of_disjoint I hd, setIntegral_localMeasure_of_disjoint I hd]
    · rw [setIntegral_localMeasure_of_subset I hs, setIntegral_localMeasure_of_subset I hs]
      congr 1
      have hconst : ∀ x ∈ J.toSet, dyadicAvg g m x = (∫ y in J.toSet, g y) / J.length :=
        fun x hx => by rw [dyadicAvg, ← hJ, DyadicInterval.containing_eq_of_mem hx]
      rw [setIntegral_congr_fun J.measurableSet_toSet hconst, setIntegral_const, smul_eq_mul,
        measureReal_def, J.volume_toSet, ENNReal.toReal_ofReal J.length_pos.le]
      field_simp [J.length_pos.ne']
  refine (ae_eq_condExp_of_forall_setIntegral_eq (dyadicSigma_le m) hg
    (fun s _ _ => hhi.integrableOn) (fun s hs _ => ?_)
    (hmeas.stronglyMeasurable.aestronglyMeasurable)).symm
  obtain ⟨S, -, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hs
  have hunion : (fun x : ℝ => ⌊x / (2 : ℝ) ^ m⌋) ⁻¹' S =
      ⋃ j : S, (⟨m, j⟩ : DyadicInterval).toSet := by
    ext x
    simp only [mem_preimage, mem_iUnion]
    constructor
    · intro hx
      exact ⟨⟨_, hx⟩, DyadicInterval.mem_containing m x⟩
    · rintro ⟨⟨j, hj⟩, hx⟩
      have : ⌊x / (2 : ℝ) ^ m⌋ = j := mem_toSet_iff_floor.mp hx
      rwa [this]
  have hdisj : Pairwise (Function.onFun Disjoint fun j : S => (⟨m, j⟩ : DyadicInterval).toSet) :=
    fun i j hij => DyadicInterval.disjoint_of_scale_eq rfl
      (fun h => hij (Subtype.ext (congrArg DyadicInterval.pos h)))
  rw [hunion, integral_iUnion (fun j => DyadicInterval.measurableSet_toSet _) hdisj
      hhi.integrableOn,
    integral_iUnion (fun j => DyadicInterval.measurableSet_toSet _) hdisj hg.integrableOn]
  exact tsum_congr fun j => hterm _ rfl

theorem local_f_eq (I : DyadicInterval) {V : Set ℝ} (hV : MeasurableSet V) (k : ℕ) :
    Martingale.f (localMeasure I) (localFiltration I) V k =ᵐ[localMeasure I]
      fun x => DyadicInterval.density V (DyadicInterval.containing (I.scale - k) x) := by
  have h := condExp_dyadicSigma I (m := I.scale - k) (by omega)
    ((integrable_const (1 : ℝ)).indicator hV)
  refine h.trans (Eventually.of_forall fun x => ?_)
  simp only [DyadicInterval.density]
  rw [setIntegral_indicator hV, setIntegral_const, smul_eq_mul, mul_one, measureReal_def,
    inter_comm]

theorem local_f_zero (I : DyadicInterval) {V : Set ℝ} (hV : MeasurableSet V) :
    Martingale.f (localMeasure I) (localFiltration I) V 0 =ᵐ[localMeasure I]
      fun _ => DyadicInterval.density V I := by
  filter_upwards [local_f_eq I hV 0, ae_mem_localMeasure I] with x h hx
  rw [h, Nat.cast_zero, sub_zero, DyadicInterval.containing_eq_of_mem hx]

/-- On a dyadic subinterval `J ⊆ I` of scale `I.scale - n`, the cubes of the martingale
difference integrate to zero. -/
theorem integral_d_cube_interval (I : DyadicInterval) {V : Set ℝ} (hV : MeasurableSet V) (n : ℕ)
    (J : DyadicInterval) (hJ : J.scale = I.scale - n) (hJI : J.toSet ⊆ I.toSet) :
    ∫ y in J.toSet, Martingale.d (localMeasure I) (localFiltration I) V n y ^ 3 = 0 := by
  have hf1 := (ae_localMeasure_iff I).mp (local_f_eq I hV (n + 1))
  have hf0 := (ae_localMeasure_iff I).mp (local_f_eq I hV n)
  rw [ae_restrict_iff' I.measurableSet_toSet] at hf1 hf0
  have hint : IntegrableOn
      (fun y => Martingale.d (localMeasure I) (localFiltration I) V n y ^ 3) I.toSet :=
    integrableOn_of_localMeasure I (Martingale.integrable_d_pow _ _ _ hV 3 n)
  have e1 : I.scale - ((n + 1 : ℕ) : ℤ) = J.left.scale := by
    simp only [DyadicInterval.left, hJ]
    push_cast
    ring
  have hl : ∀ᵐ y, y ∈ J.left.toSet →
      Martingale.d (localMeasure I) (localFiltration I) V n y ^ 3 =
        (DyadicInterval.density V J.left - DyadicInterval.density V J) ^ 3 := by
    filter_upwards [hf1, hf0] with y h1 h0 hy
    have hyJ : y ∈ J.toSet := J.left_subset hy
    simp only [Martingale.d]
    rw [h1 (hJI hyJ), h0 (hJI hyJ), e1, ← hJ, DyadicInterval.containing_eq_of_mem hy,
      DyadicInterval.containing_eq_of_mem hyJ]
  have hr : ∀ᵐ y, y ∈ J.right.toSet →
      Martingale.d (localMeasure I) (localFiltration I) V n y ^ 3 =
        (DyadicInterval.density V J.right - DyadicInterval.density V J) ^ 3 := by
    filter_upwards [hf1, hf0] with y h1 h0 hy
    have hyJ : y ∈ J.toSet := J.right_subset hy
    have e1' : I.scale - ((n + 1 : ℕ) : ℤ) = J.right.scale := e1
    simp only [Martingale.d]
    rw [h1 (hJI hyJ), h0 (hJI hyJ), e1', ← hJ, DyadicInterval.containing_eq_of_mem hy,
      DyadicInterval.containing_eq_of_mem hyJ]
  rw [J.toSet_eq_union, setIntegral_union J.disjoint_left_right J.right.measurableSet_toSet
      (hint.mono_set (J.left_subset.trans hJI)) (hint.mono_set (J.right_subset.trans hJI)),
    setIntegral_congr_ae J.left.measurableSet_toSet hl,
    setIntegral_congr_ae J.right.measurableSet_toSet hr, setIntegral_const, setIntegral_const,
    DyadicInterval.density_eq_avg_children hV J]
  simp only [smul_eq_mul, measureReal_def, J.left.volume_toSet, J.right.volume_toSet,
    J.length_left, J.length_right]
  ring

theorem local_thirdMomentsVanish (I : DyadicInterval) {V : Set ℝ} (hV : MeasurableSet V) :
    Martingale.ThirdMomentsVanish (localMeasure I) (localFiltration I) V := by
  intro n
  refine (condExp_dyadicSigma I (m := I.scale - n) (by omega)
    (Martingale.integrable_d_pow _ _ _ hV 3 n)).trans ?_
  filter_upwards [ae_mem_localMeasure I] with x hx
  have hsub : (DyadicInterval.containing (I.scale - n) x).toSet ⊆ I.toSet := by
    rcases DyadicInterval.disjoint_or_subset (DyadicInterval.containing (I.scale - n) x) I
        (by change I.scale - (n : ℤ) ≤ I.scale; omega) with hd | hs
    · exact absurd hx (Set.disjoint_left.mp hd (DyadicInterval.mem_containing _ x))
    · exact hs
  rw [integral_d_cube_interval I hV n _ rfl hsub, zero_div]
  rfl

/-- Dyadic averages of a measurable set converge to its indicator almost everywhere. -/
theorem ae_tendsto_density_indicator {V : Set ℝ} (hV : MeasurableSet V) :
    ∀ᵐ x, Tendsto (fun m : ℤ => DyadicInterval.density V (DyadicInterval.containing m x)) atBot
      (𝓝 (V.indicator 1 x)) := by
  have key : ∀ W : Set ℝ, ∀ᵐ x ∂(volume.restrict W),
      Tendsto (fun m : ℤ => DyadicInterval.density W (DyadicInterval.containing m x)) atBot
        (𝓝 1) := fun W => by
    filter_upwards [DyadicInterval.ae_tendsto_density W] with x hx
    refine ((ENNReal.tendsto_toReal ENNReal.one_ne_top).comp hx).congr fun m => ?_
    simp only [Function.comp, ENNReal.toReal_div, DyadicInterval.volume_toSet,
      ENNReal.toReal_ofReal (DyadicInterval.length_pos _).le]
    rfl
  have h1 := (ae_restrict_iff' hV).mp (key V)
  have h2 := (ae_restrict_iff' hV.compl).mp (key Vᶜ)
  filter_upwards [h1, h2] with x hx1 hx2
  by_cases hx : x ∈ V
  · rw [Set.indicator_of_mem hx]
    exact hx1 hx
  · rw [Set.indicator_of_notMem hx]
    have hsum : ∀ m : ℤ, DyadicInterval.density V (DyadicInterval.containing m x) =
        1 - DyadicInterval.density Vᶜ (DyadicInterval.containing m x) := fun m => by
      have h := measure_inter_add_sdiff (μ := volume)
        (DyadicInterval.containing m x).toSet hV
      rw [sdiff_eq, inter_comm _ V, inter_comm _ Vᶜ] at h
      simp only [DyadicInterval.density]
      rw [eq_sub_iff_add_eq, ← add_div, ← ENNReal.toReal_add
        (DyadicInterval.volume_inter_toSet_ne_top _ _)
        (DyadicInterval.volume_inter_toSet_ne_top _ _), h, DyadicInterval.volume_toSet,
        ENNReal.toReal_ofReal (DyadicInterval.length_pos _).le,
        div_self (DyadicInterval.length_pos _).ne']
    simp_rw [hsum]
    simpa using (hx2 hx).const_sub 1

theorem local_tendsto (I : DyadicInterval) {V : Set ℝ} (hV : MeasurableSet V) :
    ∀ᵐ x ∂(localMeasure I), Tendsto (fun k => Martingale.f (localMeasure I) (localFiltration I) V k x)
      atTop (𝓝 (V.indicator 1 x)) := by
  have hlim : ∀ᵐ x ∂(localMeasure I), Tendsto
      (fun m : ℤ => DyadicInterval.density V (DyadicInterval.containing m x)) atBot
        (𝓝 (V.indicator 1 x)) :=
    (ae_localMeasure_iff I).mpr (ae_restrict_of_ae (ae_tendsto_density_indicator hV))
  have hall := ae_all_iff.mpr fun k : ℕ => local_f_eq I hV k
  have hk : Tendsto (fun k : ℕ => I.scale - (k : ℤ)) atTop atBot :=
    tendsto_atTop_atBot.mpr fun b => ⟨(I.scale - b).toNat, fun k hk => by omega⟩
  filter_upwards [hlim, hall] with x hx hfx
  exact (hx.comp hk).congr fun k => (hfx k).symm

/-- Sharpness of `1/3` in Theorem 2.1. -/
theorem martingale_sharpness (N : ℕ) :
    ∫⁻ x in Ico (0 : ℝ) ((2 : ℝ) ^ (-(N : ℤ))),
        Martingale.sqFun (localMeasure ⟨0, 0⟩) (localFiltration ⟨0, 0⟩)
          (Ico (0 : ℝ) ((2 : ℝ) ^ (-(N : ℤ)))) x ∂(localMeasure ⟨0, 0⟩) =
      ENNReal.ofReal ((1 + 2 * (4 : ℝ) ^ (-(N : ℤ))) / 3) *
        localMeasure ⟨0, 0⟩ (Ico (0 : ℝ) ((2 : ℝ) ^ (-(N : ℤ)))) := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(N : ℤ)) := zpow_pos (by norm_num) _
  have hle1 : (2 : ℝ) ^ (-(N : ℤ)) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
  have hVN : Ico (0 : ℝ) ((2 : ℝ) ^ (-(N : ℤ))) = (⟨-(N : ℤ), 0⟩ : DyadicInterval).toSet := by
    simp [DyadicInterval.toSet, DyadicInterval.length]
  have hI : (⟨0, 0⟩ : DyadicInterval).toSet = Ico (0 : ℝ) 1 := by
    simp [DyadicInterval.toSet, DyadicInterval.length]
  have hsubI : Ico (0 : ℝ) ((2 : ℝ) ^ (-(N : ℤ))) ⊆ (⟨0, 0⟩ : DyadicInterval).toSet := by
    rw [hI]
    exact Ico_subset_Ico le_rfl hle1
  have hmeasN : MeasurableSet[localFiltration ⟨0, 0⟩ N] (Ico (0 : ℝ) ((2 : ℝ) ^ (-(N : ℤ)))) := by
    change MeasurableSet[dyadicSigma (0 - (N : ℤ))] _
    rw [zero_sub, hVN]
    exact measurableSet_dyadicSigma_toSet _
  have hV : MeasurableSet[⨆ n, localFiltration ⟨0, 0⟩ n]
      (Ico (0 : ℝ) ((2 : ℝ) ^ (-(N : ℤ)))) :=
    le_iSup (fun n => (localFiltration ⟨0, 0⟩ : ℕ → MeasurableSpace ℝ) n) N _ hmeasN
  have hμ : localMeasure ⟨0, 0⟩ (Ico (0 : ℝ) ((2 : ℝ) ^ (-(N : ℤ)))) =
      ENNReal.ofReal ((2 : ℝ) ^ (-(N : ℤ))) := by
    rw [localMeasure, Measure.smul_apply, Measure.restrict_apply measurableSet_Ico,
      inter_eq_left.mpr hsubI, Real.volume_Ico, sub_zero, smul_eq_mul]
    simp [DyadicInterval.length]
  have hdens : DyadicInterval.density (Ico (0 : ℝ) ((2 : ℝ) ^ (-(N : ℤ)))) ⟨0, 0⟩ =
      (2 : ℝ) ^ (-(N : ℤ)) := by
    rw [DyadicInterval.density, inter_eq_left.mpr hsubI, Real.volume_Ico, sub_zero,
      ENNReal.toReal_ofReal hpos.le]
    simp [DyadicInterval.length]
  have hf0 : ∫ x, Martingale.f (localMeasure ⟨0, 0⟩) (localFiltration ⟨0, 0⟩)
      (Ico (0 : ℝ) ((2 : ℝ) ^ (-(N : ℤ)))) 0 x ^ 3 ∂(localMeasure ⟨0, 0⟩) =
        ((2 : ℝ) ^ (-(N : ℤ))) ^ 3 := by
    rw [integral_congr_ae ((local_f_zero ⟨0, 0⟩ measurableSet_Ico).mono fun x hx => by
      rw [hx, hdens])]
    simp
  rw [Martingale.main_identity _ _ _ hV (local_thirdMomentsVanish ⟨0, 0⟩ measurableSet_Ico),
    hf0, measureReal_def, hμ, ENNReal.toReal_ofReal hpos.le,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have h4 : (4 : ℝ) ^ (-(N : ℤ)) = ((2 : ℝ) ^ (-(N : ℤ))) ^ 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← zpow_natCast, ← zpow_mul, ← zpow_natCast, ← zpow_mul]
    ring_nf
  rw [h4]
  ring

end SFBelow
