import SFBelow.Infrastructure

/-!
# The Calderón–Zygmund theorem used in Section 4 (paper, Lemma 4.5; blueprint, Chapter 5)

A symmetric kernel `K` on `ℝⁿ` that defines an operator bounded on `L²` and satisfies the
Hölder condition of order `1/2` in the second variable gives an operator bounded on `L⁴`.

The proof is the classical one:
* the Calderón–Zygmund decomposition along dyadic cubes gives the weak type `(1,1)` bound;
* Marcinkiewicz interpolation (at `p = 4/3`) between weak `(1,1)` and strong `(2,2)`;
* duality, using the symmetry of `K`, gives `L⁴`.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

noncomputable section

namespace SFBelow

/-! ### Interpolation -/

section

/-- The integrand in `t` after the splitting. -/
def cz1_Psi (C B t a : ℝ) : ℝ :=
  t ^ (1 / 3 : ℝ) * (2 * C / t * (if t ≤ a then a else 0) +
    4 * B ^ 2 / t ^ 2 * (if a < t then a ^ 2 else 0))

lemma cz1_Psi_measurable (C B : ℝ) :
    Measurable (fun p : ℝ × ℝ => cz1_Psi C B p.1 p.2) := by
  unfold cz1_Psi
  refine (measurable_fst.pow_const _).mul ?_
  refine Measurable.add ?_ ?_
  · refine (measurable_const.div measurable_fst).mul ?_
    exact Measurable.ite (measurableSet_le measurable_fst measurable_snd) measurable_snd
      measurable_const
  · refine (measurable_const.div (measurable_fst.pow_const _)).mul ?_
    exact Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
      (measurable_snd.pow_const _) measurable_const

lemma cz1_lintegral_Ioc (a c : ℝ) (ha : 0 < a) (hc : 0 ≤ c) :
    ∫⁻ t in Ioc 0 a, ENNReal.ofReal (c * t ^ (-(2 / 3) : ℝ)) =
      ENNReal.ofReal (3 * c * a ^ (1 / 3 : ℝ)) := by
  have hint : IntegrableOn (fun t : ℝ => c * t ^ (-(2 / 3) : ℝ)) (Ioc 0 a) := by
    have := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := a)
      (r := (-(2 / 3) : ℝ)) (by norm_num)).1
    exact this.const_mul c
  rw [← ofReal_integral_eq_lintegral_ofReal hint]
  · congr 1
    rw [integral_const_mul, ← intervalIntegral.integral_of_le ha.le,
      integral_rpow (Or.inl (by norm_num))]
    have h1 : (-(2 / 3) : ℝ) + 1 = 1 / 3 := by norm_num
    rw [h1, Real.zero_rpow (by norm_num)]
    ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact mul_nonneg hc (Real.rpow_nonneg ht.1.le _)

lemma cz1_lintegral_Ioi (a c : ℝ) (ha : 0 < a) (hc : 0 ≤ c) :
    ∫⁻ t in Ioi a, ENNReal.ofReal (c * t ^ (-(5 / 3) : ℝ)) =
      ENNReal.ofReal (3 / 2 * c * a ^ (-(2 / 3) : ℝ)) := by
  have hint : IntegrableOn (fun t : ℝ => c * t ^ (-(5 / 3) : ℝ)) (Ioi a) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) ha).const_mul c
  rw [← ofReal_integral_eq_lintegral_ofReal hint]
  · congr 1
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) ha]
    have h1 : (-(5 / 3) : ℝ) + 1 = -(2 / 3) := by norm_num
    rw [h1]
    ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg hc (Real.rpow_nonneg (ha.trans ht).le _)

lemma cz1_lintegral_Psi (C B a : ℝ) (hC : 0 ≤ C) (ha : 0 ≤ a) :
    ∫⁻ t in Ioi 0, ENNReal.ofReal (cz1_Psi C B t a) =
      ENNReal.ofReal (6 * (C + B ^ 2) * a ^ (4 / 3 : ℝ)) := by
  rcases eq_or_lt_of_le ha with rfl | ha
  · have : ∀ t : ℝ, cz1_Psi C B t 0 = 0 := by
      intro t; unfold cz1_Psi; split_ifs <;> simp
    simp [this, Real.zero_rpow]
  rw [← Ioc_union_Ioi_eq_Ioi ha.le, lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same]
  have e1 : EqOn (fun t => ENNReal.ofReal (cz1_Psi C B t a))
      (fun t => ENNReal.ofReal ((2 * C * a) * t ^ (-(2 / 3) : ℝ))) (Ioc 0 a) := by
    intro t ht
    simp only
    congr 1
    unfold cz1_Psi
    simp only [show t ≤ a from ht.2, show ¬ a < t from not_lt.2 ht.2, ite_true, ite_false]
    have h1 : (-(2 / 3) : ℝ) = 1 / 3 - 1 := by norm_num
    have ht0 : t ≠ 0 := ht.1.ne'
    rw [h1, Real.rpow_sub_one ht0]
    field_simp
    ring
  have e2 : EqOn (fun t => ENNReal.ofReal (cz1_Psi C B t a))
      (fun t => ENNReal.ofReal ((4 * B ^ 2 * a ^ 2) * t ^ (-(5 / 3) : ℝ))) (Ioi a) := by
    intro t ht
    simp only
    congr 1
    unfold cz1_Psi
    simp only [show ¬ t ≤ a from not_le.2 ht, show a < t from ht, ite_true, ite_false]
    have ht0 : 0 < t := ha.trans ht
    have h1 : (-(5 / 3) : ℝ) = 1 / 3 - 2 := by norm_num
    rw [h1, Real.rpow_sub ht0, Real.rpow_two]
    field_simp
    ring
  rw [setLIntegral_congr_fun measurableSet_Ioc e1, setLIntegral_congr_fun measurableSet_Ioi e2,
    cz1_lintegral_Ioc a _ ha (by positivity), cz1_lintegral_Ioi a _ ha (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  have h1 : a ^ (4 / 3 : ℝ) = a * a ^ (1 / 3 : ℝ) := by
    rw [show (4 / 3 : ℝ) = 1 + 1 / 3 by norm_num, Real.rpow_add ha, Real.rpow_one]
  have h2 : a ^ (4 / 3 : ℝ) = a ^ 2 * a ^ (-(2 / 3) : ℝ) := by
    rw [show (4 / 3 : ℝ) = 2 + (-(2 / 3)) by norm_num, Real.rpow_add ha, Real.rpow_two]
  have h3 : 6 * (C + B ^ 2) * a ^ (4 / 3 : ℝ) =
      6 * C * a ^ (4 / 3 : ℝ) + 6 * B ^ 2 * a ^ (4 / 3 : ℝ) := by ring
  rw [h3]
  nth_rewrite 1 [h1]
  rw [h2]
  ring

lemma cz1_ne_top : (4 / 3 : ℝ≥0∞) ≠ ∞ := ENNReal.div_ne_top (by norm_num) (by norm_num)

lemma cz1_toReal_four_thirds : (4 / 3 : ℝ≥0∞).toReal = 4 / 3 := by
  rw [ENNReal.toReal_div]
  norm_num

lemma cz1_eLpNorm_four_thirds {α : Type*} [MeasurableSpace α] (μ : Measure α) (g : α → ℝ)
    (hg : AEStronglyMeasurable g μ) :
    eLpNorm g (4 / 3) μ = (∫⁻ x, ENNReal.ofReal (|g x| ^ (4 / 3 : ℝ)) ∂μ) ^ (3 / 4 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) cz1_ne_top hg,
    cz1_toReal_four_thirds]
  have h1 : (1 / (4 / 3) : ℝ) = 3 / 4 := by norm_num
  rw [h1]
  congr 1
  refine lintegral_congr (fun x => ?_)
  rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num)]

lemma cz1_dist_bound {α : Type*} [MeasurableSpace α] (μ : Measure α) (C₁ B : ℝ)
    (T : (α → ℝ) → α → ℝ)
    (hadd : ∀ f g, MemLp f 2 μ → MemLp g 2 μ → T (f + g) =ᵐ[μ] T f + T g)
    (hweak : ∀ f, MemLp f 1 μ → MemLp f 2 μ → ∀ t : ℝ, 0 < t →
        ENNReal.ofReal t * μ {x | t < |T f x|} ≤ ENNReal.ofReal C₁ * eLpNorm f 1 μ)
    (hstrong : ∀ f, MemLp f 2 μ → eLpNorm (T f) 2 μ ≤ ENNReal.ofReal B * eLpNorm f 2 μ)
    (f : α → ℝ) (hfm : Measurable f) (hf2 : MemLp f 2 μ) (hf43 : MemLp f (4 / 3) μ)
    (t : ℝ) (ht : 0 < t) :
    μ {x | t < |T f x|} * ENNReal.ofReal (t ^ (1 / 3 : ℝ)) ≤
      ∫⁻ x, ENNReal.ofReal (cz1_Psi (max C₁ 0) B t |f x|) ∂μ := by
  have hfa : Measurable (fun x => |f x|) := continuous_abs.measurable.comp hfm
  set s : Set α := {x | t ≤ |f x|} with hs_def
  have hs : MeasurableSet s := measurableSet_le measurable_const hfa
  set f₁ : α → ℝ := s.indicator f with hf₁_def
  set f₂ : α → ℝ := sᶜ.indicator f with hf₂_def
  have hf_eq : f₁ + f₂ = f := Set.indicator_self_add_compl s f
  have h12 : MemLp f₁ 2 μ := hf2.indicator hs
  have h22 : MemLp f₂ 2 μ := hf2.indicator hs.compl
  -- `f₁ ∈ L¹`
  have h11 : MemLp f₁ 1 μ := by
    have hg : MemLp (fun x => (t ^ (1 / 3 : ℝ))⁻¹ * ‖f x‖ ^ (4 / 3 : ℝ≥0∞).toReal) 1 μ :=
      (hf43.norm_rpow (by norm_num) cz1_ne_top).const_mul _
    refine hg.of_le (hf2.aestronglyMeasurable.indicator hs) (ae_of_all _ (fun x => ?_))
    rw [cz1_toReal_four_thirds]
    have ht3 : 0 < t ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos ht _
    rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ (t ^ (1 / 3 : ℝ))⁻¹ * |f x| ^ (4 / 3 : ℝ))]
    by_cases hx : x ∈ s
    · rw [hf₁_def, Set.indicator_of_mem hx]
      have hx' : t ≤ |f x| := hx
      have hu : 0 < |f x| := ht.trans_le hx'
      rw [le_inv_mul_iff₀ ht3]
      have : |f x| ^ (4 / 3 : ℝ) = |f x| ^ (1 / 3 : ℝ) * |f x| := by
        rw [show (4 / 3 : ℝ) = 1 / 3 + 1 by norm_num, Real.rpow_add hu, Real.rpow_one]
      rw [this]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ht.le hx' (by norm_num))
        (abs_nonneg _)
    · rw [hf₁_def, Set.indicator_of_notMem hx, abs_zero]
      positivity
  -- splitting
  have hsplit : T f =ᵐ[μ] T f₁ + T f₂ := by
    have := hadd f₁ f₂ h12 h22
    rwa [hf_eq] at this
  have hmeas1 : μ {x | t < |T f x|} ≤
      μ {x | t / 2 < |T f₁ x|} + μ {x | t / 2 < |T f₂ x|} := by
    refine (measure_mono_ae ?_).trans (measure_union_le _ _)
    filter_upwards [hsplit] with x hx
    intro hxt
    by_contra h
    rw [Set.mem_union, not_or] at h
    obtain ⟨h1, h2⟩ := h
    have h1' : |T f₁ x| ≤ t / 2 := not_lt.1 h1
    have h2' : |T f₂ x| ≤ t / 2 := not_lt.1 h2
    have hxt' : t < |T f x| := hxt
    have : |T f x| ≤ t := by
      calc |T f x| = |T f₁ x + T f₂ x| := by rw [hx, Pi.add_apply]
        _ ≤ |T f₁ x| + |T f₂ x| := abs_add_le _ _
        _ ≤ t / 2 + t / 2 := add_le_add h1' h2'
        _ = t := by ring
    linarith
  -- the pieces as real functions
  set g₁ : α → ℝ := fun x => if t ≤ |f x| then |f x| else 0 with hg₁_def
  set g₂ : α → ℝ := fun x => if |f x| < t then |f x| ^ 2 else 0 with hg₂_def
  have hg₁m : Measurable g₁ := Measurable.ite hs hfa measurable_const
  have hg₂m : Measurable g₂ :=
    Measurable.ite (measurableSet_lt hfa measurable_const) (hfa.pow_const _) measurable_const
  have hg₁nn : ∀ x, 0 ≤ g₁ x := fun x => by
    simp only [hg₁_def]; split_ifs <;> positivity
  have hg₂nn : ∀ x, 0 ≤ g₂ x := fun x => by
    simp only [hg₂_def]; split_ifs <;> positivity
  set C : ℝ := max C₁ 0 with hC_def
  have hC : 0 ≤ C := le_max_right _ _
  -- weak type part
  have hpart1 : μ {x | t / 2 < |T f₁ x|} ≤ ∫⁻ x, ENNReal.ofReal (2 * C / t * g₁ x) ∂μ := by
    have hw := hweak f₁ h11 h12 (t / 2) (by positivity)
    have hne : ENNReal.ofReal (t / 2) ≠ 0 := by
      rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
    have h1 : μ {x | t / 2 < |T f₁ x|} ≤
        (ENNReal.ofReal (t / 2))⁻¹ * (ENNReal.ofReal C₁ * eLpNorm f₁ 1 μ) :=
      (ENNReal.mul_le_iff_le_inv hne ENNReal.ofReal_ne_top).1 hw
    refine h1.trans ?_
    rw [eLpNorm_one_eq_lintegral_enorm (f := f₁) h12.aestronglyMeasurable]
    have e : ∀ x, ‖f₁ x‖ₑ = ENNReal.ofReal (g₁ x) := by
      intro x
      rw [Real.enorm_eq_ofReal_abs]
      by_cases hx : x ∈ s
      · have hx' : t ≤ |f x| := hx
        rw [hf₁_def, Set.indicator_of_mem hx, hg₁_def]
        simp only [hx', ite_true]
      · have hx' : ¬ t ≤ |f x| := hx
        rw [hf₁_def, Set.indicator_of_notMem hx, hg₁_def]
        simp only [hx', ite_false, abs_zero]
    simp_rw [e]
    rw [← ENNReal.ofReal_inv_of_pos (by positivity)]
    calc ENNReal.ofReal (t / 2)⁻¹ * (ENNReal.ofReal C₁ * ∫⁻ x, ENNReal.ofReal (g₁ x) ∂μ)
        ≤ ENNReal.ofReal (t / 2)⁻¹ * (ENNReal.ofReal C * ∫⁻ x, ENNReal.ofReal (g₁ x) ∂μ) := by
          gcongr
          exact le_max_left _ _
      _ = ∫⁻ x, ENNReal.ofReal (2 * C / t * g₁ x) ∂μ := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_congr (fun x => ?_)
          rw [← ENNReal.ofReal_mul hC, ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          field_simp
  -- strong type part
  have hpart2 : μ {x | t / 2 < |T f₂ x|} ≤
      ∫⁻ x, ENNReal.ofReal (4 * B ^ 2 / t ^ 2 * g₂ x) ∂μ := by
    have hsub : {x | t / 2 < |T f₂ x|} ⊆ {x | ENNReal.ofReal (t / 2) ≤ ‖T f₂ x‖ₑ} := by
      intro x hx
      have hx' : t / 2 < |T f₂ x| := hx
      show ENNReal.ofReal (t / 2) ≤ ‖T f₂ x‖ₑ
      rw [Real.enorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal hx'.le
    have hcheb := mul_meas_ge_le_pow_eLpNorm' μ (p := 2) two_ne_zero ENNReal.ofNat_ne_top
      (f := T f₂) (ENNReal.ofReal (t / 2))
    rw [ENNReal.toReal_ofNat, ENNReal.rpow_two, ENNReal.rpow_two] at hcheb
    have hL2 : eLpNorm f₂ 2 μ ^ 2 = ∫⁻ x, ENNReal.ofReal (g₂ x) ∂μ := by
      have := eLpNorm_nnreal_pow_eq_lintegral (μ := μ) (f := f₂) (p := 2) two_ne_zero
        h22.aestronglyMeasurable
      simp only [ENNReal.coe_ofNat, NNReal.coe_ofNat, ENNReal.rpow_two] at this
      rw [this]
      refine lintegral_congr (fun x => ?_)
      rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _)]
      by_cases hx : x ∈ s
      · have hx' : ¬ |f x| < t := not_lt.2 hx
        rw [hf₂_def, Set.indicator_of_notMem (Set.notMem_compl_iff.2 hx), hg₂_def]
        simp only [hx', ite_false, abs_zero]
        norm_num
      · have hx' : |f x| < t := not_le.1 hx
        rw [hf₂_def, Set.indicator_of_mem (Set.mem_compl hx), hg₂_def]
        simp only [hx', ite_true]
    have hne : ENNReal.ofReal (t / 2) ^ 2 ≠ 0 := by
      refine pow_ne_zero _ ?_
      rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
    have hB : ENNReal.ofReal B ^ 2 ≤ ENNReal.ofReal (B ^ 2) := by
      calc ENNReal.ofReal B ^ 2 ≤ ENNReal.ofReal |B| ^ 2 := by
            gcongr; exact le_abs_self B
        _ = ENNReal.ofReal (|B| ^ 2) := (ENNReal.ofReal_pow (abs_nonneg B) 2).symm
        _ = ENNReal.ofReal (B ^ 2) := by rw [sq_abs]
    calc μ {x | t / 2 < |T f₂ x|} ≤ μ {x | ENNReal.ofReal (t / 2) ≤ ‖T f₂ x‖ₑ} :=
          measure_mono hsub
      _ ≤ (ENNReal.ofReal (t / 2) ^ 2)⁻¹ * eLpNorm (T f₂) 2 μ ^ 2 :=
          (ENNReal.mul_le_iff_le_inv hne (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)).1 hcheb
      _ ≤ (ENNReal.ofReal (t / 2) ^ 2)⁻¹ * (ENNReal.ofReal B * eLpNorm f₂ 2 μ) ^ 2 := by
          gcongr; exact hstrong f₂ h22
      _ ≤ (ENNReal.ofReal (t / 2) ^ 2)⁻¹ * (ENNReal.ofReal (B ^ 2) * eLpNorm f₂ 2 μ ^ 2) := by
          rw [mul_pow]; gcongr
      _ = ∫⁻ x, ENNReal.ofReal (4 * B ^ 2 / t ^ 2 * g₂ x) ∂μ := by
          rw [hL2, ← ENNReal.ofReal_pow (by positivity),
            ← ENNReal.ofReal_inv_of_pos (by positivity),
            ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_congr (fun x => ?_)
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          field_simp
          ring
  -- combine
  have hc1 : ∀ x, 0 ≤ 2 * C / t * g₁ x := fun x =>
    mul_nonneg (div_nonneg (mul_nonneg zero_le_two hC) ht.le) (hg₁nn x)
  have hc2 : ∀ x, 0 ≤ 4 * B ^ 2 / t ^ 2 * g₂ x := fun x =>
    mul_nonneg (by positivity) (hg₂nn x)
  calc μ {x | t < |T f x|} * ENNReal.ofReal (t ^ (1 / 3 : ℝ))
      ≤ (μ {x | t / 2 < |T f₁ x|} + μ {x | t / 2 < |T f₂ x|}) *
          ENNReal.ofReal (t ^ (1 / 3 : ℝ)) := by gcongr
    _ ≤ (∫⁻ x, ENNReal.ofReal (2 * C / t * g₁ x) ∂μ +
          ∫⁻ x, ENNReal.ofReal (4 * B ^ 2 / t ^ 2 * g₂ x) ∂μ) *
          ENNReal.ofReal (t ^ (1 / 3 : ℝ)) := by gcongr
    _ = ∫⁻ x, ENNReal.ofReal (cz1_Psi C B t |f x|) ∂μ := by
        rw [← lintegral_add_left ((hg₁m.const_mul _).ennreal_ofReal),
          ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr (fun x => ?_)
        rw [← ENNReal.ofReal_add (hc1 x) (hc2 x),
          ← ENNReal.ofReal_mul (add_nonneg (hc1 x) (hc2 x))]
        congr 1
        simp only [cz1_Psi, hg₁_def, hg₂_def]
        ring


lemma cz1_main_measurable {α : Type*} [MeasurableSpace α] (μ : Measure α) [SFinite μ]
    (C₁ B : ℝ) (T : (α → ℝ) → α → ℝ)
    (hTm : ∀ f, MemLp f 2 μ → AEStronglyMeasurable (T f) μ)
    (hadd : ∀ f g, MemLp f 2 μ → MemLp g 2 μ → T (f + g) =ᵐ[μ] T f + T g)
    (hweak : ∀ f, MemLp f 1 μ → MemLp f 2 μ → ∀ t : ℝ, 0 < t →
        ENNReal.ofReal t * μ {x | t < |T f x|} ≤ ENNReal.ofReal C₁ * eLpNorm f 1 μ)
    (hstrong : ∀ f, MemLp f 2 μ → eLpNorm (T f) 2 μ ≤ ENNReal.ofReal B * eLpNorm f 2 μ)
    (f : α → ℝ) (hfm : Measurable f) (hf2 : MemLp f 2 μ) (hf43 : MemLp f (4 / 3) μ) :
    ∫⁻ x, ENNReal.ofReal (|T f x| ^ (4 / 3 : ℝ)) ∂μ ≤
      ENNReal.ofReal (8 * (max C₁ 0 + B ^ 2)) * ∫⁻ x, ENNReal.ofReal (|f x| ^ (4 / 3 : ℝ)) ∂μ := by
  have hTfm : AEMeasurable (fun x => |T f x|) μ :=
    continuous_abs.measurable.comp_aemeasurable (hTm f hf2).aemeasurable
  rw [lintegral_rpow_eq_lintegral_meas_lt_mul μ (ae_of_all _ (fun x => abs_nonneg (T f x))) hTfm
    (by norm_num : (0 : ℝ) < 4 / 3)]
  have h43 : (4 / 3 : ℝ) - 1 = 1 / 3 := by norm_num
  rw [h43]
  have hC : 0 ≤ max C₁ 0 := le_max_right _ _
  have hmeas : AEMeasurable (Function.uncurry fun (t : ℝ) (x : α) =>
      ENNReal.ofReal (cz1_Psi (max C₁ 0) B t |f x|)) ((volume.restrict (Ioi (0 : ℝ))).prod μ) := by
    refine Measurable.aemeasurable ?_
    exact ((cz1_Psi_measurable (max C₁ 0) B).comp (measurable_fst.prodMk
      (continuous_abs.measurable.comp (hfm.comp measurable_snd)))).ennreal_ofReal
  calc ENNReal.ofReal (4 / 3) *
        ∫⁻ t in Ioi 0, μ {a | t < |T f a|} * ENNReal.ofReal (t ^ (1 / 3 : ℝ))
      ≤ ENNReal.ofReal (4 / 3) *
        ∫⁻ t in Ioi 0, ∫⁻ x, ENNReal.ofReal (cz1_Psi (max C₁ 0) B t |f x|) ∂μ := by
        exact mul_le_mul' le_rfl (setLIntegral_mono' measurableSet_Ioi (fun t ht =>
          cz1_dist_bound μ C₁ B T hadd hweak hstrong f hfm hf2 hf43 t ht))
    _ = ENNReal.ofReal (4 / 3) *
        ∫⁻ x, (∫⁻ t in Ioi 0, ENNReal.ofReal (cz1_Psi (max C₁ 0) B t |f x|)) ∂μ := by
        rw [lintegral_lintegral_swap hmeas]
    _ = ENNReal.ofReal (4 / 3) *
        ∫⁻ x, ENNReal.ofReal (6 * (max C₁ 0 + B ^ 2) * |f x| ^ (4 / 3 : ℝ)) ∂μ := by
        congr 1
        exact lintegral_congr (fun x => cz1_lintegral_Psi _ B _ hC (abs_nonneg _))
    _ = ENNReal.ofReal (8 * (max C₁ 0 + B ^ 2)) *
        ∫⁻ x, ENNReal.ofReal (|f x| ^ (4 / 3 : ℝ)) ∂μ := by
        have e : ∀ x, ENNReal.ofReal (6 * (max C₁ 0 + B ^ 2) * |f x| ^ (4 / 3 : ℝ)) =
            ENNReal.ofReal (6 * (max C₁ 0 + B ^ 2)) * ENNReal.ofReal (|f x| ^ (4 / 3 : ℝ)) :=
          fun x => ENNReal.ofReal_mul (by positivity)
        simp_rw [e]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
          ← ENNReal.ofReal_mul (by norm_num)]
        congr 2
        ring

lemma cz1_ae_eq_of_ae_eq {α : Type*} [MeasurableSpace α] (μ : Measure α) (B : ℝ)
    (T : (α → ℝ) → α → ℝ)
    (hadd : ∀ f g, MemLp f 2 μ → MemLp g 2 μ → T (f + g) =ᵐ[μ] T f + T g)
    (hstrong : ∀ f, MemLp f 2 μ → eLpNorm (T f) 2 μ ≤ ENNReal.ofReal B * eLpNorm f 2 μ)
    (f g : α → ℝ) (hf2 : MemLp f 2 μ) (hg2 : MemLp g 2 μ) (hfg : f =ᵐ[μ] g) :
    T f =ᵐ[μ] T g := by
  have hd2 : MemLp (f - g) 2 μ := hf2.sub hg2
  have hd0 : f - g =ᵐ[μ] 0 := by
    filter_upwards [hfg] with x hx
    simp [hx]
  have h0 : eLpNorm (T (f - g)) 2 μ = 0 := by
    refine le_antisymm ?_ zero_le
    calc eLpNorm (T (f - g)) 2 μ ≤ ENNReal.ofReal B * eLpNorm (f - g) 2 μ := hstrong _ hd2
      _ = 0 := by rw [eLpNorm_congr_ae hd0, eLpNorm_zero, mul_zero]
  have hz : T (f - g) =ᵐ[μ] 0 := (eLpNorm_eq_zero_iff (by norm_num)).1 h0
  have hs := hadd g (f - g) hg2 hd2
  have hfe : g + (f - g) = f := by abel
  rw [hfe] at hs
  filter_upwards [hs, hz] with x h1 h2
  rw [h1, Pi.add_apply, h2, Pi.zero_apply, add_zero]

/-- Marcinkiewicz interpolation between weak type `(1,1)` and strong type `(2,2)`, at
`p = 4/3`. -/
theorem marcinkiewicz_four_thirds {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [SigmaFinite μ] (C₁ B : ℝ) :
    ∃ C : ℝ, ∀ T : (α → ℝ) → α → ℝ,
      (∀ f, MemLp f 2 μ → AEStronglyMeasurable (T f) μ) →
      (∀ f g, MemLp f 2 μ → MemLp g 2 μ → T (f + g) =ᵐ[μ] T f + T g) →
      (∀ f, MemLp f 1 μ → MemLp f 2 μ → ∀ t : ℝ, 0 < t →
        ENNReal.ofReal t * μ {x | t < |T f x|} ≤ ENNReal.ofReal C₁ * eLpNorm f 1 μ) →
      (∀ f, MemLp f 2 μ → eLpNorm (T f) 2 μ ≤ ENNReal.ofReal B * eLpNorm f 2 μ) →
      ∀ f, MemLp f 2 μ → MemLp f (4 / 3) μ →
        eLpNorm (T f) (4 / 3) μ ≤ ENNReal.ofReal C * eLpNorm f (4 / 3) μ := by
  refine ⟨(8 * (max C₁ 0 + B ^ 2)) ^ (3 / 4 : ℝ), ?_⟩
  intro T hTm hadd hweak hstrong f hf2 hf43
  set g : α → ℝ := hf2.aestronglyMeasurable.mk f with hg_def
  have hgm : Measurable g := hf2.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hfg : f =ᵐ[μ] g := hf2.aestronglyMeasurable.ae_eq_mk
  have hg2 : MemLp g 2 μ := MemLp.ae_eq hfg hf2
  have hg43 : MemLp g (4 / 3) μ := MemLp.ae_eq hfg hf43
  have hTfg : T f =ᵐ[μ] T g := cz1_ae_eq_of_ae_eq μ B T hadd hstrong f g hf2 hg2 hfg
  rw [eLpNorm_congr_ae hTfg, eLpNorm_congr_ae hfg,
    cz1_eLpNorm_four_thirds μ _ (hTm g hg2), cz1_eLpNorm_four_thirds μ _ hgm.aestronglyMeasurable]
  have key := cz1_main_measurable μ C₁ B T hTm hadd hweak hstrong g hgm hg2 hg43
  have hK : 0 ≤ 8 * (max C₁ 0 + B ^ 2) := by
    have := le_max_right C₁ 0
    positivity
  calc (∫⁻ x, ENNReal.ofReal (|T g x| ^ (4 / 3 : ℝ)) ∂μ) ^ (3 / 4 : ℝ)
      ≤ (ENNReal.ofReal (8 * (max C₁ 0 + B ^ 2)) *
          ∫⁻ x, ENNReal.ofReal (|g x| ^ (4 / 3 : ℝ)) ∂μ) ^ (3 / 4 : ℝ) :=
        ENNReal.rpow_le_rpow key (by norm_num)
    _ = ENNReal.ofReal ((8 * (max C₁ 0 + B ^ 2)) ^ (3 / 4 : ℝ)) *
          (∫⁻ x, ENNReal.ofReal (|g x| ^ (4 / 3 : ℝ)) ∂μ) ^ (3 / 4 : ℝ) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
          ENNReal.ofReal_rpow_of_nonneg hK (by norm_num)]

end

/-! ### Duality and dyadic differentiation -/

section

/-! ### Clipping at level `N` -/

/-- Clip a real number to `[-N, N]`. -/
def cz2_clip (N y : ℝ) : ℝ := max (min y N) (-N)

theorem cz2_continuous_clip (N : ℝ) : Continuous (cz2_clip N) :=
  (continuous_id.min continuous_const).max continuous_const

theorem cz2_clip_cases {N : ℝ} (hN : 0 ≤ N) (y : ℝ) :
    (N ≤ y ∧ cz2_clip N y = N) ∨ (-N ≤ y ∧ y ≤ N ∧ cz2_clip N y = y) ∨
      (y ≤ -N ∧ cz2_clip N y = -N) := by
  unfold cz2_clip
  rcases le_total N y with h | h
  · left; refine ⟨h, ?_⟩; rw [min_eq_right h, max_eq_left (by linarith)]
  · rcases le_total (-N) y with h' | h'
    · right; left; refine ⟨h', h, ?_⟩; rw [min_eq_left h, max_eq_left h']
    · right; right; refine ⟨h', ?_⟩; rw [min_eq_left h, max_eq_right h']

theorem cz2_clip_sq_le_mul {N : ℝ} (hN : 0 ≤ N) (y : ℝ) :
    (cz2_clip N y) ^ 2 ≤ y * cz2_clip N y := by
  rcases cz2_clip_cases hN y with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
  · rw [h2]; nlinarith
  · rw [h3]; nlinarith
  · rw [h2]; nlinarith

theorem cz2_clip_sq_le_sq_level {N : ℝ} (hN : 0 ≤ N) (y : ℝ) : (cz2_clip N y) ^ 2 ≤ N ^ 2 := by
  rcases cz2_clip_cases hN y with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
  · rw [h2]
  · rw [h3]; nlinarith
  · rw [h2]; nlinarith

theorem cz2_clip_sq_le_sq {N : ℝ} (hN : 0 ≤ N) (y : ℝ) : (cz2_clip N y) ^ 2 ≤ y ^ 2 := by
  rcases cz2_clip_cases hN y with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
  · rw [h2]; nlinarith
  · rw [h3]
  · rw [h2]; nlinarith

theorem cz2_clip_sq_mono {N M : ℝ} (hN : 0 ≤ N) (hNM : N ≤ M) (y : ℝ) :
    (cz2_clip N y) ^ 2 ≤ (cz2_clip M y) ^ 2 := by
  have hM : 0 ≤ M := hN.trans hNM
  rcases cz2_clip_cases hN y with ⟨h1, h2⟩ | ⟨h1, h1', h2⟩ | ⟨h1, h2⟩ <;>
  rcases cz2_clip_cases hM y with ⟨h4, h5⟩ | ⟨h4, h4', h5⟩ | ⟨h4, h5⟩ <;>
  rw [h2, h5] <;> nlinarith

theorem cz2_clip_eq_self {N y : ℝ} (h : |y| ≤ N) : cz2_clip N y = y := by
  have hN : 0 ≤ N := (abs_nonneg y).trans h
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rcases cz2_clip_cases hN y with ⟨h3, h4⟩ | ⟨_, _, h4⟩ | ⟨h3, h4⟩
  · rw [h4]; linarith
  · exact h4
  · rw [h4]; linarith

theorem cz2_abs_clip_pow_three_le {N : ℝ} (hN : 0 ≤ N) (y : ℝ) :
    |cz2_clip N y| ^ 3 ≤ N ^ 2 * |y| := by
  have h1 := cz2_clip_sq_le_sq_level hN y
  have h2 : |cz2_clip N y| ≤ |y| := sq_le_sq.1 (cz2_clip_sq_le_sq hN y)
  calc |cz2_clip N y| ^ 3 = (cz2_clip N y) ^ 2 * |cz2_clip N y| := by rw [← sq_abs]; ring
    _ ≤ N ^ 2 * |y| := mul_le_mul h1 h2 (abs_nonneg _) (sq_nonneg _)

theorem cz2_clip_pow_four_le_mul {N : ℝ} (hN : 0 ≤ N) (y : ℝ) :
    (cz2_clip N y) ^ 4 ≤ y * (cz2_clip N y) ^ 3 := by
  have h := cz2_clip_sq_le_mul hN y
  nlinarith [mul_nonneg (sub_nonneg.2 h) (sq_nonneg (cz2_clip N y))]

theorem cz2_clip_pow_four_le {N : ℝ} (hN : 0 ≤ N) (y : ℝ) :
    (cz2_clip N y) ^ 4 ≤ N ^ 2 * y ^ 2 := by
  have h1 := cz2_clip_sq_le_sq_level hN y
  have h2 := cz2_clip_sq_le_sq hN y
  calc (cz2_clip N y) ^ 4 = (cz2_clip N y) ^ 2 * (cz2_clip N y) ^ 2 := by ring
    _ ≤ N ^ 2 * y ^ 2 := mul_le_mul h1 h2 (sq_nonneg _) (sq_nonneg _)

theorem cz2_clip_pow_four_mono {N M : ℝ} (hN : 0 ≤ N) (hNM : N ≤ M) (y : ℝ) :
    (cz2_clip N y) ^ 4 ≤ (cz2_clip M y) ^ 4 := by
  have h := cz2_clip_sq_mono hN hNM y
  calc (cz2_clip N y) ^ 4 = ((cz2_clip N y) ^ 2) ^ 2 := by ring
    _ ≤ ((cz2_clip M y) ^ 2) ^ 2 := by gcongr
    _ = (cz2_clip M y) ^ 4 := by ring

theorem cz2_clip_pow_four_le_self {N : ℝ} (hN : 0 ≤ N) (y : ℝ) :
    (cz2_clip N y) ^ 4 ≤ y ^ 4 := by
  have h := cz2_clip_sq_le_sq hN y
  calc (cz2_clip N y) ^ 4 = ((cz2_clip N y) ^ 2) ^ 2 := by ring
    _ ≤ (y ^ 2) ^ 2 := by gcongr
    _ = y ^ 4 := by ring

theorem cz2_iSup_clip (a : ℝ) :
    ⨆ N : ℕ, ENNReal.ofReal ((cz2_clip N a) ^ 4) = ENNReal.ofReal (a ^ 4) := by
  refine le_antisymm (iSup_le fun N => ENNReal.ofReal_le_ofReal ?_) ?_
  · exact cz2_clip_pow_four_le_self N.cast_nonneg a
  · obtain ⟨N, hN⟩ := exists_nat_ge |a|
    refine le_iSup_of_le N (le_of_eq ?_)
    rw [cz2_clip_eq_self hN]

/-! ### Pointwise `enorm` computations -/

theorem cz2_enorm_cube_rpow (c : ℝ) : ‖c ^ 3‖ₑ ^ (4 / 3 : ℝ) = ENNReal.ofReal (c ^ 4) := by
  rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num)]
  congr 1
  rw [abs_pow, ← Real.rpow_natCast |c| 3, ← Real.rpow_mul (abs_nonneg c),
    show ((3 : ℕ) : ℝ) * (4 / 3 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← abs_pow,
    abs_of_nonneg (by positivity)]

theorem cz2_enorm_rpow_four (a : ℝ) : ‖a‖ₑ ^ (4 : ℝ) = ENNReal.ofReal (a ^ 4) := by
  rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num)]
  congr 1
  rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← abs_pow,
    abs_of_nonneg (by positivity)]

/-! ### Exponent bookkeeping -/

theorem cz2_four_thirds_ne_zero : (4 / 3 : ℝ≥0∞) ≠ 0 := by
  simp [ENNReal.div_eq_zero_iff]

theorem cz2_four_thirds_ne_top : (4 / 3 : ℝ≥0∞) ≠ ⊤ :=
  ENNReal.div_ne_top (by norm_num) (by norm_num)

theorem cz2_four_thirds_toReal : (4 / 3 : ℝ≥0∞).toReal = 4 / 3 := by
  rw [ENNReal.toReal_div]; norm_num

theorem cz2_four_toReal : (4 : ℝ≥0∞).toReal = 4 := by norm_num

/-- Hölder's inequality with exponents `4` and `4/3`. -/
theorem cz2_holder {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    ∫⁻ x, ‖f x‖ₑ * ‖g x‖ₑ ∂μ ≤ eLpNorm f 4 μ * eLpNorm g (4 / 3) μ := by
  have hpq : (4 : ℝ).HolderConjugate (4 / 3) :=
    Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩
  have := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq hf.enorm hg.enorm
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hf,
    eLpNorm_eq_lintegral_rpow_enorm_toReal cz2_four_thirds_ne_zero cz2_four_thirds_ne_top hg,
    cz2_four_toReal, cz2_four_thirds_toReal]
  exact this

/-- From `I ≤ K I^{3/4}` and `I < ∞` deduce `I ≤ K⁴`. -/
theorem cz2_le_pow_four {I K : ℝ≥0∞} (hI : I ≠ ⊤) (h : I ≤ K * I ^ (3 / 4 : ℝ)) :
    I ≤ K ^ 4 := by
  rcases eq_or_ne I 0 with h0 | h0
  · rw [h0]; exact zero_le
  have hsplit : I ^ (1 / 4 : ℝ) * I ^ (3 / 4 : ℝ) = I := by
    rw [← ENNReal.rpow_add _ _ h0 hI]; norm_num
  have h34ne0 : I ^ (3 / 4 : ℝ) ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.2 h0) hI).ne'
  have h34top : I ^ (3 / 4 : ℝ) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hI
  have h14 : I ^ (1 / 4 : ℝ) ≤ K := by
    have : I ^ (1 / 4 : ℝ) * I ^ (3 / 4 : ℝ) ≤ K * I ^ (3 / 4 : ℝ) := hsplit.symm ▸ h
    exact (ENNReal.mul_le_mul_iff_left h34ne0 h34top).1 this
  calc I = (I ^ (1 / 4 : ℝ)) ^ (4 : ℕ) := by
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
    _ ≤ K ^ 4 := by gcongr

/-- The cube of the clipped function. -/
def cz2_trunc {α : Type*} (N : ℕ) (u : α → ℝ) (x : α) : ℝ := (cz2_clip N (u x)) ^ 3

/-- Duality: an operator that is symmetric on `L²` and bounded on `L^{4/3}` is bounded on
`L⁴`. -/
theorem duality_four {α : Type*} [MeasurableSpace α] (μ : Measure α) (C : ℝ)
    (T : (α → ℝ) → α → ℝ)
    (hT2 : ∀ f, MemLp f 2 μ → MemLp (T f) 2 μ)
    (hadj : ∀ g h, MemLp g 2 μ → MemLp h 2 μ → ∫ x, T g x * h x ∂μ = ∫ x, g x * T h x ∂μ)
    (h43 : ∀ h, MemLp h 2 μ → MemLp h (4 / 3) μ →
      eLpNorm (T h) (4 / 3) μ ≤ ENNReal.ofReal C * eLpNorm h (4 / 3) μ) :
    ∀ g, MemLp g 2 μ → MemLp g 4 μ → eLpNorm (T g) 4 μ ≤ ENNReal.ofReal C * eLpNorm g 4 μ := by
  intro g hg2 hg4
  have hu : MemLp (T g) 2 μ := hT2 g hg2
  have hmeas_c : ∀ N : ℕ, AEStronglyMeasurable (fun x => cz2_clip N (T g x)) μ :=
    fun N => (cz2_continuous_clip N).comp_aestronglyMeasurable hu.aestronglyMeasurable
  have hmeas_h : ∀ N : ℕ, AEStronglyMeasurable (cz2_trunc N (T g)) μ :=
    fun N => ((cz2_continuous_clip N).pow 3).comp_aestronglyMeasurable hu.aestronglyMeasurable
  have hh2 : ∀ N : ℕ, MemLp (cz2_trunc N (T g)) 2 μ := by
    intro N
    refine (hu.const_mul ((N : ℝ) ^ 2)).of_le (hmeas_h N) (Eventually.of_forall fun x => ?_)
    simp only [cz2_trunc, Real.norm_eq_abs, abs_pow, abs_mul, Nat.abs_cast]
    exact cz2_abs_clip_pow_three_le N.cast_nonneg (T g x)
  have hnorm43 : ∀ N : ℕ, eLpNorm (cz2_trunc N (T g)) (4 / 3) μ =
      (∫⁻ x, ENNReal.ofReal ((cz2_clip N (T g x)) ^ 4) ∂μ) ^ (3 / 4 : ℝ) := by
    intro N
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal cz2_four_thirds_ne_zero cz2_four_thirds_ne_top
      (hmeas_h N), cz2_four_thirds_toReal]
    congr 1
    · exact lintegral_congr fun x => cz2_enorm_cube_rpow (cz2_clip N (T g x))
    · norm_num
  have hIfin : ∀ N : ℕ, ∫⁻ x, ENNReal.ofReal ((cz2_clip N (T g x)) ^ 4) ∂μ < ⊤ := by
    intro N
    have hint : Integrable (fun x => (N : ℝ) ^ 2 * T g x ^ 2) μ :=
      ((memLp_two_iff_integrable_sq hu.aestronglyMeasurable).1 hu).const_mul _
    refine lt_of_le_of_lt (lintegral_mono fun x => ?_) hint.lintegral_lt_top
    exact ENNReal.ofReal_le_ofReal (cz2_clip_pow_four_le N.cast_nonneg (T g x))
  have hh43 : ∀ N : ℕ, MemLp (cz2_trunc N (T g)) (4 / 3) μ := by
    intro N
    rw [memLp_iff, hnorm43 N]
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) (hIfin N).ne
  have hkey : ∀ N : ℕ, ∫⁻ x, ENNReal.ofReal ((cz2_clip N (T g x)) ^ 4) ∂μ ≤
      (ENNReal.ofReal C * eLpNorm g 4 μ) *
        (∫⁻ x, ENNReal.ofReal ((cz2_clip N (T g x)) ^ 4) ∂μ) ^ (3 / 4 : ℝ) := by
    intro N
    have hint : Integrable (fun x => T g x * cz2_trunc N (T g) x) μ :=
      hu.integrable_mul (hh2 N)
    have hTh : MemLp (T (cz2_trunc N (T g))) 2 μ := hT2 _ (hh2 N)
    calc ∫⁻ x, ENNReal.ofReal ((cz2_clip N (T g x)) ^ 4) ∂μ
        ≤ ∫⁻ x, ENNReal.ofReal (T g x * cz2_trunc N (T g) x) ∂μ := by
          refine lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_
          exact cz2_clip_pow_four_le_mul N.cast_nonneg (T g x)
      _ = ENNReal.ofReal (∫ x, T g x * cz2_trunc N (T g) x ∂μ) := by
          rw [ofReal_integral_eq_lintegral_ofReal hint]
          exact Eventually.of_forall fun x =>
            (by positivity : (0 : ℝ) ≤ (cz2_clip N (T g x)) ^ 4).trans
              (cz2_clip_pow_four_le_mul N.cast_nonneg (T g x))
      _ = ENNReal.ofReal (∫ x, g x * T (cz2_trunc N (T g)) x ∂μ) := by
          rw [hadj g (cz2_trunc N (T g)) hg2 (hh2 N)]
      _ ≤ ‖∫ x, g x * T (cz2_trunc N (T g)) x ∂μ‖ₑ := Real.ofReal_le_enorm _
      _ ≤ ∫⁻ x, ‖g x * T (cz2_trunc N (T g)) x‖ₑ ∂μ := enorm_integral_le_lintegral_enorm _
      _ = ∫⁻ x, ‖g x‖ₑ * ‖T (cz2_trunc N (T g)) x‖ₑ ∂μ := by simp_rw [enorm_mul]
      _ ≤ eLpNorm g 4 μ * eLpNorm (T (cz2_trunc N (T g))) (4 / 3) μ :=
          cz2_holder hg4.aestronglyMeasurable hTh.aestronglyMeasurable
      _ ≤ eLpNorm g 4 μ * (ENNReal.ofReal C * eLpNorm (cz2_trunc N (T g)) (4 / 3) μ) := by
          gcongr; exact h43 _ (hh2 N) (hh43 N)
      _ = (ENNReal.ofReal C * eLpNorm g 4 μ) *
            (∫⁻ x, ENNReal.ofReal ((cz2_clip N (T g x)) ^ 4) ∂μ) ^ (3 / 4 : ℝ) := by
          rw [hnorm43 N]; ring
  have hbound : ∀ N : ℕ, ∫⁻ x, ENNReal.ofReal ((cz2_clip N (T g x)) ^ 4) ∂μ ≤
      (ENNReal.ofReal C * eLpNorm g 4 μ) ^ 4 := fun N => cz2_le_pow_four (hIfin N).ne (hkey N)
  have hAEM : ∀ N : ℕ, AEMeasurable (fun x => ENNReal.ofReal ((cz2_clip N (T g x)) ^ 4)) μ :=
    fun N => ((hmeas_c N).aemeasurable.pow_const 4).ennreal_ofReal
  have hmono : ∀ᵐ x ∂μ, Monotone fun N : ℕ => ENNReal.ofReal ((cz2_clip N (T g x)) ^ 4) :=
    Eventually.of_forall fun x N M hNM =>
      ENNReal.ofReal_le_ofReal (cz2_clip_pow_four_mono N.cast_nonneg (Nat.cast_le.2 hNM) _)
  have hsup : ∫⁻ x, ‖T g x‖ₑ ^ (4 : ℝ) ∂μ =
      ⨆ N : ℕ, ∫⁻ x, ENNReal.ofReal ((cz2_clip N (T g x)) ^ 4) ∂μ := by
    calc ∫⁻ x, ‖T g x‖ₑ ^ (4 : ℝ) ∂μ
        = ∫⁻ x, ⨆ N : ℕ, ENNReal.ofReal ((cz2_clip N (T g x)) ^ 4) ∂μ :=
          lintegral_congr fun x => by rw [cz2_enorm_rpow_four, cz2_iSup_clip]
      _ = _ := lintegral_iSup' hAEM hmono
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hu.aestronglyMeasurable,
    cz2_four_toReal, hsup]
  calc (⨆ N : ℕ, ∫⁻ x, ENNReal.ofReal ((cz2_clip N (T g x)) ^ 4) ∂μ) ^ (1 / 4 : ℝ)
      ≤ ((ENNReal.ofReal C * eLpNorm g 4 μ) ^ 4) ^ (1 / 4 : ℝ) :=
        ENNReal.rpow_le_rpow (iSup_le hbound) (by norm_num)
    _ = ENNReal.ofReal C * eLpNorm g 4 μ := by
        rw [show (1 / 4 : ℝ) = ((4 : ℕ) : ℝ)⁻¹ by norm_num]
        exact ENNReal.pow_rpow_inv_natCast (by norm_num) _


/-! ### Dyadic differentiation -/

/-- For a measurable `f'` and a level `r > t > 0`, a.e. point of `{r < |f'|}` lies in a dyadic
cube on which the average of `|f'|` exceeds `t`. -/
theorem cz2_ae_cube_of_level {n : ℕ} {f' : (Fin n → ℝ) → ℝ} (hf' : Measurable f') {t r : ℝ}
    (ht : 0 < t) (htr : t < r) :
    ∀ᵐ x, x ∈ {y | r < |f' y|} → ∃ Q : DyadicCube n, x ∈ Q.toSet ∧
      ENNReal.ofReal t * volume Q.toSet < ∫⁻ y in Q.toSet, ‖f' y‖ₑ := by
  set E : Set (Fin n → ℝ) := {y | r < |f' y|} with hE_def
  have hE : MeasurableSet E := measurableSet_lt measurable_const hf'.abs
  have hr : 0 < r := ht.trans htr
  have h := (ae_restrict_iff' hE).1 (ae_tendsto_density_dyadicCube E)
  filter_upwards [h] with x hx hxE
  have hlt : ENNReal.ofReal (t / r) < 1 := by
    rw [ENNReal.ofReal_lt_one]; exact (div_lt_one hr).2 htr
  obtain ⟨m, hm⟩ := ((hx hxE).eventually (lt_mem_nhds hlt)).exists
  set Q := DyadicCube.containing m x
  refine ⟨Q, DyadicCube.mem_containing m x, ?_⟩
  have hQ0 : volume Q.toSet ≠ 0 := by
    rw [DyadicCube.volume_toSet]; exact (ENNReal.ofReal_pos.2 (pow_pos Q.side_pos n)).ne'
  have hQtop : volume Q.toSet ≠ ⊤ := by rw [DyadicCube.volume_toSet]; exact ENNReal.ofReal_ne_top
  have h1 : ENNReal.ofReal (t / r) * volume Q.toSet < volume (E ∩ Q.toSet) :=
    (ENNReal.lt_div_iff_mul_lt (Or.inl hQ0) (Or.inl hQtop)).1 hm
  have h2 : ENNReal.ofReal t * volume Q.toSet
      = ENNReal.ofReal r * (ENNReal.ofReal (t / r) * volume Q.toSet) := by
    rw [← mul_assoc, ← ENNReal.ofReal_mul hr.le]
    congr 2
    field_simp
  calc ENNReal.ofReal t * volume Q.toSet
      = ENNReal.ofReal r * (ENNReal.ofReal (t / r) * volume Q.toSet) := h2
    _ < ENNReal.ofReal r * volume (E ∩ Q.toSet) :=
        ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.2 hr).ne' ENNReal.ofReal_ne_top h1
    _ = ∫⁻ y in E ∩ Q.toSet, ENNReal.ofReal r := by rw [setLIntegral_const, mul_comm]
    _ ≤ ∫⁻ y in E ∩ Q.toSet, ‖f' y‖ₑ := by
        refine setLIntegral_mono' (hE.inter Q.measurableSet_toSet) fun y hy => ?_
        rw [Real.enorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_ofReal hy.1.le
    _ ≤ ∫⁻ y in Q.toSet, ‖f' y‖ₑ := lintegral_mono_set inter_subset_right

/-- Dyadic differentiation, in the form needed for the Calderón–Zygmund decomposition. -/
theorem exists_cube_of_lt_abs {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : MemLp f 1) {t : ℝ}
    (ht : 0 < t) :
    ∀ᵐ x, t < |f x| → ∃ Q : DyadicCube n, x ∈ Q.toSet ∧
      ENNReal.ofReal t * volume Q.toSet < ∫⁻ y in Q.toSet, ‖f y‖ₑ := by
  set f' := hf.aestronglyMeasurable.mk f with hf'_def
  have hf' : Measurable f' := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hff' : f =ᵐ[volume] f' := hf.aestronglyMeasurable.ae_eq_mk
  have hint : ∀ Q : DyadicCube n,
      ∫⁻ y in Q.toSet, ‖f y‖ₑ = ∫⁻ y in Q.toSet, ‖f' y‖ₑ := fun Q =>
    lintegral_congr_ae (ae_restrict_of_ae (hff'.mono fun y hy => by simp only [hy]))
  have hall : ∀ᵐ x, ∀ r : ℚ, t < (r : ℝ) → x ∈ {y | (r : ℝ) < |f' y|} →
      ∃ Q : DyadicCube n, x ∈ Q.toSet ∧
        ENNReal.ofReal t * volume Q.toSet < ∫⁻ y in Q.toSet, ‖f' y‖ₑ := by
    rw [ae_all_iff]
    intro r
    by_cases htr : t < (r : ℝ)
    · filter_upwards [cz2_ae_cube_of_level hf' ht htr] with x hx _ using hx
    · exact Eventually.of_forall fun x h => absurd h htr
  filter_upwards [hall, hff'] with x hx hfx hlt
  rw [hfx] at hlt
  obtain ⟨r, htr, hr⟩ := exists_rat_btwn hlt
  obtain ⟨Q, hxQ, hQ⟩ := hx r htr hr
  exact ⟨Q, hxQ, (hint Q).symm ▸ hQ⟩

end

/-! ### Dyadic Calderón–Zygmund decomposition -/

section

variable {n : ℕ}

theorem cz4_tsum_eq_single {M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    {𝒬 : Set (DyadicCube n)} (hd : 𝒬.PairwiseDisjoint DyadicCube.toSet) {x : Fin n → ℝ}
    {Q₀ : DyadicCube n} (hQ₀ : Q₀ ∈ 𝒬) (hx : x ∈ Q₀.toSet) (h : DyadicCube n → M)
    (h0 : ∀ Q, x ∉ Q.toSet → h Q = 0) :
    ∑' Q : 𝒬, h Q = h Q₀ := by
  rw [tsum_eq_single (⟨Q₀, hQ₀⟩ : 𝒬)]
  rintro ⟨Q, hQ⟩ hne
  apply h0
  intro hxQ
  have hne' : Q ≠ Q₀ := fun h => hne (Subtype.ext h)
  exact Set.disjoint_left.mp (hd hQ hQ₀ hne') hxQ hx

theorem cz4_tsum_eq_zero {M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    {𝒬 : Set (DyadicCube n)} {x : Fin n → ℝ} (hx : ∀ Q ∈ 𝒬, x ∉ Q.toSet) (h : DyadicCube n → M)
    (h0 : ∀ Q, x ∉ Q.toSet → h Q = 0) :
    ∑' Q : 𝒬, h Q = 0 :=
  (tsum_congr fun Q : 𝒬 => h0 Q (hx Q Q.2)).trans tsum_zero

theorem cz4_scale_bound [NeZero n] {f : (Fin n → ℝ) → ℝ} (hf1 : MemLp f 1) {t : ℝ}
    (ht : 0 < t) :
    ∃ M : ℤ, ∀ Q : DyadicCube n,
      ENNReal.ofReal t * volume Q.toSet < ∫⁻ y in Q.toSet, ‖f y‖ₑ → Q.scale ≤ M := by
  set F := ∫⁻ y, ‖f y‖ₑ with hF
  have hFtop : F ≠ ∞ := by
    have := hf1.ne
    rwa [eLpNorm_one_eq_lintegral_enorm hf1.aestronglyMeasurable] at this
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (F.toReal / t) (by norm_num : (1:ℝ) < 2)
  refine ⟨m, fun Q hQ => ?_⟩
  by_contra hlt
  rw [not_le] at hlt
  have hs1 : (2:ℝ) ^ m ≤ Q.side := by
    rw [DyadicCube.side, ← zpow_natCast]
    exact zpow_le_zpow_right₀ (by norm_num) hlt.le
  have hone : 1 ≤ Q.side := le_trans (one_le_pow₀ (by norm_num)) hs1
  have hsn : Q.side ≤ Q.side ^ n := le_self_pow₀ hone (NeZero.ne n)
  have h1 : ENNReal.ofReal (t * Q.side ^ n) < F := by
    rw [ENNReal.ofReal_mul ht.le, ← DyadicCube.volume_toSet]
    exact hQ.trans_le (setLIntegral_le_lintegral _ _)
  rw [ENNReal.ofReal_lt_iff_lt_toReal (mul_pos ht (pow_pos Q.side_pos n)).le hFtop] at h1
  have h2 : F.toReal / t < Q.side ^ n := lt_of_lt_of_le hm (hs1.trans hsn)
  rw [div_lt_iff₀ ht] at h2
  linarith

theorem cz4_lintegral_le_of_maximal {f : (Fin n → ℝ) → ℝ} {t : ℝ} (ht : 0 < t)
    {Q : DyadicCube n}
    (hQ : DyadicCube.IsMaximal (fun Q : DyadicCube n =>
      ENNReal.ofReal t * volume Q.toSet < ∫⁻ y in Q.toSet, ‖f y‖ₑ) Q) :
    ∫⁻ y in Q.toSet, ‖f y‖ₑ ≤ ENNReal.ofReal (2 ^ n * t) * volume Q.toSet := by
  have h1 := hQ.2 1 one_pos
  simp only [not_lt] at h1
  calc ∫⁻ y in Q.toSet, ‖f y‖ₑ ≤ ∫⁻ y in (Q.ancestor 1).toSet, ‖f y‖ₑ :=
        lintegral_mono_set (Q.toSet_subset_ancestor 1)
    _ ≤ ENNReal.ofReal t * volume (Q.ancestor 1).toSet := h1
    _ = ENNReal.ofReal (2 ^ n * t) * volume Q.toSet := by
        rw [DyadicCube.volume_toSet, DyadicCube.volume_toSet, DyadicCube.ancestor_side,
          ← ENNReal.ofReal_mul ht.le, ← ENNReal.ofReal_mul (mul_pos (by positivity) ht).le]
        congr 1; ring

theorem cz4_volume_ne_top (Q : DyadicCube n) : volume Q.toSet ≠ ∞ := by
  rw [DyadicCube.volume_toSet]; exact ENNReal.ofReal_ne_top

theorem cz4_volume_ne_zero (Q : DyadicCube n) : volume Q.toSet ≠ 0 := by
  rw [DyadicCube.volume_toSet]; exact (ENNReal.ofReal_pos.mpr (pow_pos Q.side_pos n)).ne'

theorem cz4_measureReal_pos (Q : DyadicCube n) : 0 < volume.real Q.toSet := by
  rw [measureReal_def, DyadicCube.volume_toSet, ENNReal.toReal_ofReal (pow_pos Q.side_pos n).le]
  exact pow_pos Q.side_pos n

/-- The average of `f` over `Q`. -/
def cz4_avg (f : (Fin n → ℝ) → ℝ) (Q : DyadicCube n) : ℝ :=
  (∫ y in Q.toSet, f y) / volume.real Q.toSet

/-- The bad part on `Q`. -/
def cz4_bad (f : (Fin n → ℝ) → ℝ) (Q : DyadicCube n) : (Fin n → ℝ) → ℝ :=
  Q.toSet.indicator (fun y => f y - cz4_avg f Q)

theorem cz4_enorm_avg_mul (f : (Fin n → ℝ) → ℝ) (Q : DyadicCube n) :
    ‖cz4_avg f Q‖ₑ * volume Q.toSet = ‖∫ y in Q.toSet, f y‖ₑ := by
  have hpos := cz4_measureReal_pos Q
  have hv : volume Q.toSet = ENNReal.ofReal (volume.real Q.toSet) :=
    (ofReal_measureReal (cz4_volume_ne_top Q)).symm
  rw [hv, cz4_avg, Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs,
    ← ENNReal.ofReal_mul (abs_nonneg _), abs_div, abs_of_pos hpos, div_mul_cancel₀ _ hpos.ne']

theorem cz4_bad_zero (f : (Fin n → ℝ) → ℝ) (Q : DyadicCube n) {y : Fin n → ℝ}
    (hy : y ∉ Q.toSet) : cz4_bad f Q y = 0 :=
  Set.indicator_of_notMem hy _

theorem cz4_bad_of_mem (f : (Fin n → ℝ) → ℝ) (Q : DyadicCube n) {y : Fin n → ℝ}
    (hy : y ∈ Q.toSet) : cz4_bad f Q y = f y - cz4_avg f Q :=
  Set.indicator_of_mem hy _

theorem cz4_bad_aesm {f : (Fin n → ℝ) → ℝ} (hf : AEStronglyMeasurable f volume)
    (Q : DyadicCube n) : AEStronglyMeasurable (cz4_bad f Q) volume :=
  (hf.sub aestronglyMeasurable_const).indicator Q.measurableSet_toSet

theorem cz4_bad_integrable {f : (Fin n → ℝ) → ℝ} (hf : Integrable f) (Q : DyadicCube n) :
    Integrable (cz4_bad f Q) := by
  unfold cz4_bad
  refine IntegrableOn.integrable_indicator ?_ Q.measurableSet_toSet
  exact hf.integrableOn.sub (integrableOn_const (cz4_volume_ne_top Q))

theorem cz4_bad_integral {f : (Fin n → ℝ) → ℝ} (hf : Integrable f) (Q : DyadicCube n) :
    ∫ y, cz4_bad f Q y = 0 := by
  have hpos := cz4_measureReal_pos Q
  unfold cz4_bad
  rw [integral_indicator Q.measurableSet_toSet,
    integral_sub hf.integrableOn (integrableOn_const (cz4_volume_ne_top Q)), setIntegral_const,
    cz4_avg, smul_eq_mul, mul_div_assoc', mul_div_cancel_left₀ _ hpos.ne', sub_self]

theorem cz4_bad_lintegral_le (f : (Fin n → ℝ) → ℝ) (Q : DyadicCube n) :
    ∫⁻ y, ‖cz4_bad f Q y‖ₑ ≤ 2 * ∫⁻ y in Q.toSet, ‖f y‖ₑ := by
  unfold cz4_bad
  simp_rw [enorm_indicator_eq_indicator_enorm]
  rw [lintegral_indicator Q.measurableSet_toSet]
  calc ∫⁻ y in Q.toSet, ‖f y - cz4_avg f Q‖ₑ
        ≤ ∫⁻ y in Q.toSet, (‖f y‖ₑ + ‖cz4_avg f Q‖ₑ) :=
        lintegral_mono fun y => enorm_sub_le
    _ = (∫⁻ y in Q.toSet, ‖f y‖ₑ) + ‖cz4_avg f Q‖ₑ * volume Q.toSet := by
        rw [lintegral_add_right _ measurable_const, setLIntegral_const]
    _ = (∫⁻ y in Q.toSet, ‖f y‖ₑ) + ‖∫ y in Q.toSet, f y‖ₑ := by rw [cz4_enorm_avg_mul]
    _ ≤ (∫⁻ y in Q.toSet, ‖f y‖ₑ) + ∫⁻ y in Q.toSet, ‖f y‖ₑ := by
        gcongr; exact enorm_integral_le_lintegral_enorm _
    _ = 2 * ∫⁻ y in Q.toSet, ‖f y‖ₑ := by rw [two_mul]

theorem cz4_enorm_avg_le {f : (Fin n → ℝ) → ℝ} {C : ℝ≥0∞} {Q : DyadicCube n}
    (hQ : ∫⁻ y in Q.toSet, ‖f y‖ₑ ≤ C * volume Q.toSet) : ‖cz4_avg f Q‖ₑ ≤ C := by
  rw [← ENNReal.mul_le_mul_iff_left (cz4_volume_ne_zero Q) (cz4_volume_ne_top Q),
    cz4_enorm_avg_mul]
  exact (enorm_integral_le_lintegral_enorm _).trans hQ

theorem cz4_pairwise {𝒬 : Set (DyadicCube n)} (hd : 𝒬.PairwiseDisjoint DyadicCube.toSet) :
    Pairwise (Function.onFun Disjoint fun Q : 𝒬 => (Q : DyadicCube n).toSet) :=
  fun Q R hne => hd Q.2 R.2 (fun h => hne (Subtype.ext h))

theorem cz4_tsum_setLIntegral {𝒬 : Set (DyadicCube n)}
    (hd : 𝒬.PairwiseDisjoint DyadicCube.toSet) (F : (Fin n → ℝ) → ℝ≥0∞) :
    ∑' Q : 𝒬, ∫⁻ y in (Q : DyadicCube n).toSet, F y =
      ∫⁻ y in ⋃ Q : 𝒬, (Q : DyadicCube n).toSet, F y :=
  (lintegral_iUnion (fun Q => Q.1.measurableSet_toSet) (cz4_pairwise hd) F).symm

theorem cz4_measurableSet_iUnion (𝒬 : Set (DyadicCube n)) :
    MeasurableSet (⋃ Q : 𝒬, (Q : DyadicCube n).toSet) :=
  MeasurableSet.iUnion fun Q => Q.1.measurableSet_toSet

theorem cz4_aesm_of_pieces {𝒬 : Set (DyadicCube n)} {G : (Fin n → ℝ) → ℝ}
    (hQ : ∀ Q : 𝒬, AEStronglyMeasurable G (volume.restrict (Q : DyadicCube n).toSet))
    (hc : AEStronglyMeasurable G (volume.restrict (⋃ Q : 𝒬, (Q : DyadicCube n).toSet)ᶜ)) :
    AEStronglyMeasurable G volume := by
  have h : AEStronglyMeasurable G (volume.restrict ((⋃ Q : 𝒬, (Q : DyadicCube n).toSet) ∪
      (⋃ Q : 𝒬, (Q : DyadicCube n).toSet)ᶜ)) :=
    aestronglyMeasurable_union_iff.mpr ⟨aestronglyMeasurable_iUnion_iff.mpr hQ, hc⟩
  rwa [union_compl_self, Measure.restrict_univ] at h

theorem cz4_eLpNorm_two_sq {g : (Fin n → ℝ) → ℝ} (hg : AEStronglyMeasurable g volume) :
    eLpNorm g 2 volume ^ 2 = ∫⁻ x, ‖g x‖ₑ ^ 2 := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (μ := volume) (p := 2) two_ne_zero hg
  simp only [ENNReal.coe_ofNat, NNReal.coe_ofNat, ENNReal.rpow_two] at h
  exact h

/-! ### The sum of the bad parts and the good part -/

/-- The sum of the bad parts. -/
def cz4_B (f : (Fin n → ℝ) → ℝ) (𝒬 : Set (DyadicCube n)) : (Fin n → ℝ) → ℝ :=
  fun x => ∑' Q : 𝒬, cz4_bad f Q x

/-- The good part. -/
def cz4_good (f : (Fin n → ℝ) → ℝ) (𝒬 : Set (DyadicCube n)) : (Fin n → ℝ) → ℝ :=
  fun x => f x - cz4_B f 𝒬 x

variable {f : (Fin n → ℝ) → ℝ} {t : ℝ} {𝒬 : Set (DyadicCube n)}

theorem cz4_not_mem_of_not_mem_iUnion {x : Fin n → ℝ}
    (hx : x ∉ ⋃ Q : 𝒬, (Q : DyadicCube n).toSet) : ∀ Q ∈ 𝒬, x ∉ Q.toSet :=
  fun Q hQ hxQ => hx (mem_iUnion.mpr ⟨⟨Q, hQ⟩, hxQ⟩)

theorem cz4_B_of_mem (hd : 𝒬.PairwiseDisjoint DyadicCube.toSet) {Q₀ : DyadicCube n}
    (hQ₀ : Q₀ ∈ 𝒬) {x : Fin n → ℝ} (hx : x ∈ Q₀.toSet) :
    cz4_B f 𝒬 x = f x - cz4_avg f Q₀ := by
  rw [cz4_B, cz4_tsum_eq_single hd hQ₀ hx (fun Q => cz4_bad f Q x)
    (fun Q hxQ => cz4_bad_zero f Q hxQ), cz4_bad_of_mem f Q₀ hx]

theorem cz4_B_of_not_mem {x : Fin n → ℝ} (hx : ∀ Q ∈ 𝒬, x ∉ Q.toSet) : cz4_B f 𝒬 x = 0 :=
  cz4_tsum_eq_zero hx (fun Q => cz4_bad f Q x) (fun Q hxQ => cz4_bad_zero f Q hxQ)

theorem cz4_good_of_mem (hd : 𝒬.PairwiseDisjoint DyadicCube.toSet) {Q₀ : DyadicCube n}
    (hQ₀ : Q₀ ∈ 𝒬) {x : Fin n → ℝ} (hx : x ∈ Q₀.toSet) :
    cz4_good f 𝒬 x = cz4_avg f Q₀ := by
  rw [cz4_good, cz4_B_of_mem hd hQ₀ hx, sub_sub_cancel]

theorem cz4_good_of_not_mem {x : Fin n → ℝ} (hx : ∀ Q ∈ 𝒬, x ∉ Q.toSet) :
    cz4_good f 𝒬 x = f x := by
  rw [cz4_good, cz4_B_of_not_mem hx, sub_zero]

theorem cz4_B_aesm (hd : 𝒬.PairwiseDisjoint DyadicCube.toSet)
    (hf : AEStronglyMeasurable f volume) : AEStronglyMeasurable (cz4_B f 𝒬) volume := by
  apply cz4_aesm_of_pieces
  · intro Q
    refine ((cz4_bad_aesm hf Q).restrict).congr ?_
    filter_upwards [ae_restrict_mem Q.1.measurableSet_toSet] with x hx
    rw [cz4_B_of_mem hd Q.2 hx, cz4_bad_of_mem f Q hx]
  · refine (aestronglyMeasurable_const (b := (0:ℝ))).congr ?_
    filter_upwards [ae_restrict_mem (cz4_measurableSet_iUnion 𝒬).compl] with x hx
    rw [cz4_B_of_not_mem (cz4_not_mem_of_not_mem_iUnion hx)]

theorem cz4_good_aesm (hd : 𝒬.PairwiseDisjoint DyadicCube.toSet)
    (hf : AEStronglyMeasurable f volume) : AEStronglyMeasurable (cz4_good f 𝒬) volume :=
  hf.sub (cz4_B_aesm hd hf)

theorem cz4_good_lintegral_le (hd : 𝒬.PairwiseDisjoint DyadicCube.toSet) :
    ∫⁻ x, ‖cz4_good f 𝒬 x‖ₑ ≤ ∫⁻ x, ‖f x‖ₑ := by
  have hUm := cz4_measurableSet_iUnion 𝒬
  have h1 : ∫⁻ x in ⋃ Q : 𝒬, (Q : DyadicCube n).toSet, ‖cz4_good f 𝒬 x‖ₑ ≤
      ∫⁻ x in ⋃ Q : 𝒬, (Q : DyadicCube n).toSet, ‖f x‖ₑ := by
    rw [← cz4_tsum_setLIntegral hd, ← cz4_tsum_setLIntegral hd]
    refine ENNReal.tsum_le_tsum fun Q => ?_
    calc ∫⁻ y in (Q : DyadicCube n).toSet, ‖cz4_good f 𝒬 y‖ₑ
          = ∫⁻ y in (Q : DyadicCube n).toSet, ‖cz4_avg f Q‖ₑ :=
          setLIntegral_congr_fun Q.1.measurableSet_toSet
            (fun y hy => by rw [cz4_good_of_mem hd Q.2 hy])
      _ = ‖∫ y in (Q : DyadicCube n).toSet, f y‖ₑ := by
          rw [setLIntegral_const, cz4_enorm_avg_mul]
      _ ≤ _ := enorm_integral_le_lintegral_enorm _
  have h2 : ∫⁻ x in (⋃ Q : 𝒬, (Q : DyadicCube n).toSet)ᶜ, ‖cz4_good f 𝒬 x‖ₑ =
      ∫⁻ x in (⋃ Q : 𝒬, (Q : DyadicCube n).toSet)ᶜ, ‖f x‖ₑ :=
    setLIntegral_congr_fun hUm.compl
      (fun y hy => by rw [cz4_good_of_not_mem (cz4_not_mem_of_not_mem_iUnion hy)])
  calc ∫⁻ x, ‖cz4_good f 𝒬 x‖ₑ
        = (∫⁻ x in ⋃ Q : 𝒬, (Q : DyadicCube n).toSet, ‖cz4_good f 𝒬 x‖ₑ) +
          ∫⁻ x in (⋃ Q : 𝒬, (Q : DyadicCube n).toSet)ᶜ, ‖cz4_good f 𝒬 x‖ₑ :=
        (lintegral_add_compl _ hUm).symm
    _ ≤ (∫⁻ x in ⋃ Q : 𝒬, (Q : DyadicCube n).toSet, ‖f x‖ₑ) +
          ∫⁻ x in (⋃ Q : 𝒬, (Q : DyadicCube n).toSet)ᶜ, ‖f x‖ₑ := add_le_add h1 h2.le
    _ = ∫⁻ x, ‖f x‖ₑ := lintegral_add_compl _ hUm

theorem cz4_good_bound (hd : 𝒬.PairwiseDisjoint DyadicCube.toSet) (ht : 0 < t)
    (hmax : ∀ Q ∈ 𝒬, ∫⁻ y in Q.toSet, ‖f y‖ₑ ≤ ENNReal.ofReal (2 ^ n * t) * volume Q.toSet)
    (hout : ∀ᵐ x, (∀ Q ∈ 𝒬, x ∉ Q.toSet) → |f x| ≤ t) :
    ∀ᵐ x, ‖cz4_good f 𝒬 x‖ₑ ≤ ENNReal.ofReal (2 ^ n * t) := by
  filter_upwards [hout] with x hx
  by_cases hxU : ∃ Q ∈ 𝒬, x ∈ Q.toSet
  · obtain ⟨Q, hQ, hxQ⟩ := hxU
    rw [cz4_good_of_mem hd hQ hxQ]
    exact cz4_enorm_avg_le (hmax Q hQ)
  · have hx' : ∀ Q ∈ 𝒬, x ∉ Q.toSet := fun Q hQ hxQ => hxU ⟨Q, hQ, hxQ⟩
    rw [cz4_good_of_not_mem hx', Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal
      ((hx hx').trans (le_mul_of_one_le_left ht.le (one_le_pow₀ (by norm_num))))

theorem cz4_good_sq_le (hd : 𝒬.PairwiseDisjoint DyadicCube.toSet) (ht : 0 < t)
    (hf : AEStronglyMeasurable f volume)
    (hmax : ∀ Q ∈ 𝒬, ∫⁻ y in Q.toSet, ‖f y‖ₑ ≤ ENNReal.ofReal (2 ^ n * t) * volume Q.toSet)
    (hout : ∀ᵐ x, (∀ Q ∈ 𝒬, x ∉ Q.toSet) → |f x| ≤ t) :
    eLpNorm (cz4_good f 𝒬) 2 volume ^ 2 ≤ ENNReal.ofReal (2 ^ n * t) * eLpNorm f 1 volume := by
  rw [cz4_eLpNorm_two_sq (cz4_good_aesm hd hf), eLpNorm_one_eq_lintegral_enorm hf]
  calc ∫⁻ x, ‖cz4_good f 𝒬 x‖ₑ ^ 2
        ≤ ∫⁻ x, ENNReal.ofReal (2 ^ n * t) * ‖cz4_good f 𝒬 x‖ₑ := by
        refine lintegral_mono_ae ?_
        filter_upwards [cz4_good_bound hd ht hmax hout] with x hx
        rw [sq]
        gcongr
    _ = ENNReal.ofReal (2 ^ n * t) * ∫⁻ x, ‖cz4_good f 𝒬 x‖ₑ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (2 ^ n * t) * ∫⁻ x, ‖f x‖ₑ := by
        exact mul_le_mul_right (cz4_good_lintegral_le hd) _

theorem cz4_tsum_volume_le (hd : 𝒬.PairwiseDisjoint DyadicCube.toSet)
    (hf : AEStronglyMeasurable f volume)
    (hp : ∀ Q ∈ 𝒬, ENNReal.ofReal t * volume Q.toSet < ∫⁻ y in Q.toSet, ‖f y‖ₑ) :
    ENNReal.ofReal t * ∑' Q : 𝒬, volume (Q : DyadicCube n).toSet ≤ eLpNorm f 1 volume := by
  rw [← ENNReal.tsum_mul_left, eLpNorm_one_eq_lintegral_enorm hf]
  calc ∑' Q : 𝒬, ENNReal.ofReal t * volume (Q : DyadicCube n).toSet
        ≤ ∑' Q : 𝒬, ∫⁻ y in (Q : DyadicCube n).toSet, ‖f y‖ₑ :=
        ENNReal.tsum_le_tsum fun Q => (hp Q Q.2).le
    _ = ∫⁻ y in ⋃ Q : 𝒬, (Q : DyadicCube n).toSet, ‖f y‖ₑ := cz4_tsum_setLIntegral hd _
    _ ≤ ∫⁻ y, ‖f y‖ₑ := setLIntegral_le_lintegral _ _

theorem cz4_tsum_bad_le (hd : 𝒬.PairwiseDisjoint DyadicCube.toSet)
    (hf : AEStronglyMeasurable f volume) :
    ∑' Q : 𝒬, ∫⁻ y, ‖cz4_bad f Q y‖ₑ ≤ 2 * eLpNorm f 1 volume := by
  rw [eLpNorm_one_eq_lintegral_enorm hf]
  calc ∑' Q : 𝒬, ∫⁻ y, ‖cz4_bad f Q y‖ₑ
        ≤ ∑' Q : 𝒬, 2 * ∫⁻ y in (Q : DyadicCube n).toSet, ‖f y‖ₑ :=
        ENNReal.tsum_le_tsum fun Q => cz4_bad_lintegral_le f Q
    _ = 2 * ∫⁻ y in ⋃ Q : 𝒬, (Q : DyadicCube n).toSet, ‖f y‖ₑ := by
        rw [ENNReal.tsum_mul_left, cz4_tsum_setLIntegral hd]
    _ ≤ 2 * ∫⁻ y, ‖f y‖ₑ := mul_le_mul_right (setLIntegral_le_lintegral _ _) _

theorem cz4_identity (hd : 𝒬.PairwiseDisjoint DyadicCube.toSet) (hf2 : MemLp f 2)
    (hB2 : MemLp (cz4_B f 𝒬) 2) (φ : (Fin n → ℝ) → ℝ) (hφ : MemLp φ 2) :
    ∫ y, φ y * f y = (∫ y, φ y * cz4_good f 𝒬 y) + ∑' Q : 𝒬, ∫ y, φ y * cz4_bad f Q y := by
  have hf := hf2.aestronglyMeasurable
  have hg2 : MemLp (cz4_good f 𝒬) 2 := hf2.sub hB2
  have hφg : Integrable (fun y => φ y * cz4_good f 𝒬 y) := hφ.integrable_mul hg2
  have hφB : Integrable (fun y => φ y * cz4_B f 𝒬 y) := hφ.integrable_mul hB2
  have h1 : ∫ y, φ y * f y = (∫ y, φ y * cz4_good f 𝒬 y) + ∫ y, φ y * cz4_B f 𝒬 y := by
    rw [← integral_add hφg hφB]
    congr 1; funext y; simp only [cz4_good]; ring
  rw [h1]
  congr 1
  have h2 : ∀ y, φ y * cz4_B f 𝒬 y = ∑' Q : 𝒬, φ y * cz4_bad f Q y :=
    fun y => tsum_mul_left.symm
  simp_rw [h2]
  refine integral_tsum (fun Q => hφ.aestronglyMeasurable.mul (cz4_bad_aesm hf Q)) ?_
  have h4 : ∀ Q : 𝒬, AEMeasurable (fun a => ‖φ a * cz4_bad f Q a‖ₑ) volume :=
    fun Q => (hφ.aestronglyMeasurable.mul (cz4_bad_aesm hf Q)).enorm
  rw [← lintegral_tsum h4]
  have h3 : ∀ y, ∑' Q : 𝒬, ‖φ y * cz4_bad f Q y‖ₑ = ‖φ y * cz4_B f 𝒬 y‖ₑ := by
    intro y
    by_cases hy : ∃ Q ∈ 𝒬, y ∈ Q.toSet
    · obtain ⟨Q₀, hQ₀, hyQ⟩ := hy
      rw [cz4_tsum_eq_single hd hQ₀ hyQ (fun Q => ‖φ y * cz4_bad f Q y‖ₑ)
        (fun Q hyQ' => by rw [cz4_bad_zero f Q hyQ', mul_zero, enorm_zero]),
        cz4_B_of_mem hd hQ₀ hyQ, cz4_bad_of_mem f Q₀ hyQ]
    · have hy' : ∀ Q ∈ 𝒬, y ∉ Q.toSet := fun Q hQ hyQ => hy ⟨Q, hQ, hyQ⟩
      rw [cz4_tsum_eq_zero hy' (fun Q => ‖φ y * cz4_bad f Q y‖ₑ)
        (fun Q hyQ' => by rw [cz4_bad_zero f Q hyQ', mul_zero, enorm_zero]),
        cz4_B_of_not_mem hy', mul_zero, enorm_zero]
  simp_rw [h3]
  exact hφB.hasFiniteIntegral.ne

/-! ### The Calderón–Zygmund decomposition -/

/-- The Calderón–Zygmund decomposition of `f ∈ L¹ ∩ L²` at height `t`. -/
theorem cz_decomposition {n : ℕ} [NeZero n] {f : (Fin n → ℝ) → ℝ} (hf1 : MemLp f 1)
    (hf2 : MemLp f 2) {t : ℝ} (ht : 0 < t) :
    ∃ (𝒬 : Set (DyadicCube n)) (g : (Fin n → ℝ) → ℝ) (b : DyadicCube n → (Fin n → ℝ) → ℝ),
      𝒬.PairwiseDisjoint DyadicCube.toSet ∧
      ENNReal.ofReal t * ∑' Q : 𝒬, volume (Q : DyadicCube n).toSet ≤ eLpNorm f 1 volume ∧
      MemLp g 2 ∧
      eLpNorm g 2 volume ^ 2 ≤ ENNReal.ofReal (2 ^ n * t) * eLpNorm f 1 volume ∧
      (∀ Q ∈ 𝒬, Integrable (b Q) ∧ (∀ y ∉ Q.toSet, b Q y = 0) ∧ ∫ y, b Q y = 0) ∧
      ∑' Q : 𝒬, ∫⁻ y, ‖b Q y‖ₑ ≤ 2 * eLpNorm f 1 volume ∧
      ∀ φ : (Fin n → ℝ) → ℝ, MemLp φ 2 →
        ∫ y, φ y * f y = (∫ y, φ y * g y) + ∑' Q : 𝒬, ∫ y, φ y * b Q y := by
  classical
  obtain ⟨hcov, hdisj⟩ := DyadicCube.maximal_cover_disjoint
    (fun Q : DyadicCube n => ENNReal.ofReal t * volume Q.toSet < ∫⁻ y in Q.toSet, ‖f y‖ₑ)
    (cz4_scale_bound hf1 ht)
  set 𝒬 : Set (DyadicCube n) := {Q | DyadicCube.IsMaximal (fun Q : DyadicCube n =>
      ENNReal.ofReal t * volume Q.toSet < ∫⁻ y in Q.toSet, ‖f y‖ₑ) Q} with h𝒬
  have hd : 𝒬.PairwiseDisjoint DyadicCube.toSet := fun Q hQ R hR hne => hdisj Q R hQ hR hne
  have hmax : ∀ Q ∈ 𝒬, ∫⁻ y in Q.toSet, ‖f y‖ₑ ≤
      ENNReal.ofReal (2 ^ n * t) * volume Q.toSet :=
    fun Q hQ => cz4_lintegral_le_of_maximal ht hQ
  have hp : ∀ Q ∈ 𝒬, ENNReal.ofReal t * volume Q.toSet < ∫⁻ y in Q.toSet, ‖f y‖ₑ :=
    fun Q hQ => hQ.1
  have hout : ∀ᵐ x, (∀ Q ∈ 𝒬, x ∉ Q.toSet) → |f x| ≤ t := by
    filter_upwards [exists_cube_of_lt_abs hf1 ht] with x hx hxU
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨Q, hxQ, hQ⟩ := hx hlt
    obtain ⟨Q', hQ', hsub⟩ := hcov Q hQ
    exact hxU Q' hQ' (hsub hxQ)
  have hf := hf1.aestronglyMeasurable
  have hsq := cz4_good_sq_le hd ht hf hmax hout
  have hg2 : MemLp (cz4_good f 𝒬) 2 := by
    rw [memLp_iff, lt_top_iff_ne_top]
    intro htop
    rw [htop, sq, ENNReal.top_mul_top, top_le_iff] at hsq
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf1.ne hsq
  have hB2 : MemLp (cz4_B f 𝒬) 2 := by
    have : cz4_B f 𝒬 = f - cz4_good f 𝒬 := by
      funext x; simp only [cz4_good, Pi.sub_apply, sub_sub_cancel]
    rw [this]; exact hf2.sub hg2
  have hfi : Integrable f := memLp_one_iff_integrable.mp hf1
  exact ⟨𝒬, cz4_good f 𝒬, cz4_bad f, hd, cz4_tsum_volume_le hd hf hp, hg2, hsq,
    fun Q _ => ⟨cz4_bad_integrable hfi Q, fun y hy => cz4_bad_zero f Q hy,
      cz4_bad_integral hfi Q⟩,
    cz4_tsum_bad_le hd hf, fun φ hφ => cz4_identity hd hf2 hB2 φ hφ⟩

end

/-! ### The bad parts -/

section

lemma cz3_A_nonneg {n : ℕ} (hn : 0 < n) {A : ℝ} {K : (Fin n → ℝ) → (Fin n → ℝ) → ℝ}
    (hHol : ∀ x y y', x ≠ y → 2 * ‖y - y'‖ ≤ ‖x - y‖ →
      |K x y - K x y'| ≤ A * ‖y - y'‖ ^ (1 / 2 : ℝ) * ‖x - y‖ ^ (-(n : ℝ) - 1 / 2)) :
    0 ≤ A := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have h1 : ‖(fun _ : Fin n => (1:ℝ)) - 0‖ = 1 := by rw [sub_zero, pi_norm_const]; simp
  have h2 : ‖(fun _ : Fin n => (3:ℝ)) - fun _ => 1‖ = 2 := by
    have : (fun _ : Fin n => (3:ℝ)) - (fun _ => 1) = fun _ => 2 := by
      ext; simp only [Pi.sub_apply]; norm_num
    rw [this, pi_norm_const]; norm_num
  have hne : (fun _ : Fin n => (3:ℝ)) ≠ fun _ => 1 := by
    intro h; have := congrFun h ⟨0, hn⟩; norm_num at this
  have h := hHol (fun _ => 3) (fun _ => 1) 0 hne (by rw [h1, h2]; norm_num)
  rw [h1, h2, Real.one_rpow, mul_one] at h
  have hp : 0 < (2:ℝ) ^ (-(n:ℝ) - 1/2) := Real.rpow_pos_of_pos (by norm_num) _
  by_contra hneg
  rw [not_le] at hneg
  have : A * 2 ^ (-(n:ℝ) - 1/2) < 0 := mul_neg_of_neg_of_pos hneg hp
  linarith [abs_nonneg (K (fun _ => 3) (fun _ => 1) - K (fun _ => 3) 0)]

lemma cz3_J_ne_top (n : ℕ) :
    ∫⁻ w : Fin n → ℝ in {w | 1 < ‖w‖}, ENNReal.ofReal (‖w‖ ^ (-(n : ℝ) - 1 / 2)) ≠ ∞ := by
  have hfin : (Module.finrank ℝ (Fin n → ℝ) : ℝ) = n := by simp
  have hint : Integrable (fun w : Fin n → ℝ => (1 + ‖w‖) ^ (-((n : ℝ) + 1 / 2))) :=
    integrable_one_add_norm (by rw [hfin]; linarith)
  have hint2 := hint.const_mul ((2:ℝ) ^ ((n : ℝ) + 1 / 2))
  refine ne_of_lt (lt_of_le_of_lt ?_ hint2.lintegral_lt_top)
  refine le_trans (setLIntegral_mono' (measurableSet_lt measurable_const measurable_norm) ?_)
    (setLIntegral_le_lintegral _ _)
  intro w hw
  simp only [mem_ofPred_eq] at hw
  apply ENNReal.ofReal_le_ofReal
  have hw0 : 0 < ‖w‖ := by linarith
  have hr : -(n : ℝ) - 1 / 2 = -((n : ℝ) + 1 / 2) := by ring
  rw [hr]
  have key : (2 * ‖w‖) ^ (-((n : ℝ) + 1 / 2)) ≤ (1 + ‖w‖) ^ (-((n : ℝ) + 1 / 2)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith)
      (by have := (Nat.cast_nonneg n : (0:ℝ) ≤ n); linarith)
  rw [Real.mul_rpow (by norm_num) hw0.le] at key
  have h2 : (2:ℝ) ^ ((n : ℝ) + 1 / 2) * (2:ℝ) ^ (-((n : ℝ) + 1 / 2)) = 1 := by
    rw [← Real.rpow_add (by norm_num)]; simp
  have h2pos : 0 < (2:ℝ) ^ ((n : ℝ) + 1 / 2) := Real.rpow_pos_of_pos (by norm_num) _
  calc ‖w‖ ^ (-((n : ℝ) + 1 / 2))
      = (2:ℝ) ^ ((n : ℝ) + 1 / 2) * ((2:ℝ) ^ (-((n : ℝ) + 1 / 2)) * ‖w‖ ^ (-((n : ℝ) + 1 / 2))) := by
        rw [← mul_assoc, h2, one_mul]
    _ ≤ (2:ℝ) ^ ((n : ℝ) + 1 / 2) * (1 + ‖w‖) ^ (-((n : ℝ) + 1 / 2)) :=
        mul_le_mul_of_nonneg_left key h2pos.le

lemma cz3_lintegral_comp_smul {n : ℕ} (f : (Fin n → ℝ) → ℝ≥0∞) {R : ℝ} (hR : R ≠ 0) :
    ∫⁻ x, f (R • x) = ENNReal.ofReal |(R ^ n)⁻¹| * ∫⁻ x, f x := by
  calc ∫⁻ x, f (R • x) = ∫⁻ y, f y ∂(Measure.map (R • ·) volume) :=
        (lintegral_map_equiv f
          (Homeomorph.smul (isUnit_iff_ne_zero.2 hR).unit).toMeasurableEquiv).symm
    _ = _ := by
        rw [Measure.map_addHaar_smul volume hR, lintegral_smul_measure]
        simp

lemma cz3_region (n : ℕ) (c : Fin n → ℝ) {s : ℝ} (hs : 0 < s) :
    ∫⁻ x in (Metric.closedBall c s)ᶜ, ENNReal.ofReal (‖x - c‖ ^ (-(n : ℝ) - 1 / 2)) =
      ENNReal.ofReal (s ^ (-(1 / 2 : ℝ))) *
        ∫⁻ w : Fin n → ℝ in {w | 1 < ‖w‖}, ENNReal.ofReal (‖w‖ ^ (-(n : ℝ) - 1 / 2)) := by
  set p : ℝ := -(n : ℝ) - 1 / 2 with hp
  set φ : (Fin n → ℝ) → ℝ≥0∞ := fun w => ENNReal.ofReal (‖w‖ ^ p) with hφ
  set G : (Fin n → ℝ) → ℝ≥0∞ := {w | s < ‖w‖}.indicator φ with hG
  set H : (Fin n → ℝ) → ℝ≥0∞ := fun w => G (s • w) with hH
  have hS1 : MeasurableSet {w : Fin n → ℝ | 1 < ‖w‖} :=
    measurableSet_lt measurable_const measurable_norm
  have step1 : ∫⁻ x in (Metric.closedBall c s)ᶜ, ENNReal.ofReal (‖x - c‖ ^ p) =
      ∫⁻ x, G x := by
    rw [← lintegral_indicator Metric.isClosed_closedBall.measurableSet.compl]
    rw [← lintegral_sub_right_eq_self G c]
    apply lintegral_congr
    intro x
    simp only [hG, Set.indicator, mem_compl_iff, Metric.mem_closedBall, dist_eq_norm, not_le,
      mem_ofPred_eq, hφ]
  have step2 : ∫⁻ x, G x = ∫⁻ x, H (s⁻¹ • x) := by
    apply lintegral_congr
    intro x
    simp only [hH, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
  have step3 : ∀ w, H w = {w : Fin n → ℝ | 1 < ‖w‖}.indicator
      (fun w => ENNReal.ofReal (s ^ p) * φ w) w := by
    intro w
    simp only [hH, hG, Set.indicator, mem_ofPred_eq, norm_smul, Real.norm_eq_abs,
      abs_of_pos hs, hφ]
    by_cases hw : 1 < ‖w‖
    · rw [ite_eq_left ((lt_mul_iff_one_lt_right hs).mpr hw), ite_eq_left hw,
        Real.mul_rpow hs.le (norm_nonneg _),
        ENNReal.ofReal_mul (Real.rpow_nonneg hs.le _)]
    · rw [ite_eq_right (fun h => hw ((lt_mul_iff_one_lt_right hs).mp h)), ite_eq_right hw]
  rw [step1, step2, cz3_lintegral_comp_smul H (inv_ne_zero hs.ne'), lintegral_congr step3,
    lintegral_indicator hS1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [inv_pow, inv_inv, abs_of_pos (pow_pos hs n), ← mul_assoc,
    ← ENNReal.ofReal_mul (pow_pos hs n).le, ← Real.rpow_natCast, ← Real.rpow_add hs, hp]
  congr 3
  ring

/-- The cancellation estimate for one bad part. -/
theorem cz_bad_part (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : ℝ)
    (K : (Fin n → ℝ) → (Fin n → ℝ) → ℝ), Measurable (Function.uncurry K) →
    (∀ x y y', x ≠ y → 2 * ‖y - y'‖ ≤ ‖x - y‖ →
      |K x y - K x y'| ≤ A * ‖y - y'‖ ^ (1 / 2 : ℝ) * ‖x - y‖ ^ (-(n : ℝ) - 1 / 2)) →
    ∀ (Q : DyadicCube n) (b : (Fin n → ℝ) → ℝ), Integrable b → (∀ y ∉ Q.toSet, b y = 0) →
      ∫ y, b y = 0 →
      ∫⁻ x in (Q.dilate 2)ᶜ, ‖∫ y, K x y * b y‖ₑ ≤ ENNReal.ofReal (C * A) * ∫⁻ y, ‖b y‖ₑ := by
  set J := ∫⁻ w : Fin n → ℝ in {w | 1 < ‖w‖}, ENNReal.ofReal (‖w‖ ^ (-(n : ℝ) - 1 / 2))
    with hJ
  have hJfin : J ≠ ∞ := cz3_J_ne_top n
  refine ⟨J.toReal, ENNReal.toReal_nonneg, ?_⟩
  intro A K _hK hHol Q b hb hbQ hb0
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hsub : (Q.dilate 2)ᶜ = ∅ := by
      rw [compl_empty_iff]
      apply Set.eq_univ_of_forall
      intro x
      rw [Subsingleton.elim x Q.center]
      exact Metric.mem_closedBall_self (by linarith [Q.side_pos])
    rw [hsub, Measure.restrict_empty, lintegral_zero_measure]
    exact zero_le
  have hA : 0 ≤ A := cz3_A_nonneg hn hHol
  set c := Q.center with hc
  set s := Q.side with hs_def
  have hs : 0 < s := Q.side_pos
  have hdil : Q.dilate 2 = Metric.closedBall c s := by
    simp only [DyadicCube.dilate, hc, hs_def]; congr 1; ring
  set B := ∫⁻ y, ‖b y‖ₑ with hB
  set p : ℝ := -(n : ℝ) - 1 / 2 with hp
  have hpt : ∀ x ∈ (Metric.closedBall c s)ᶜ, ‖∫ y, K x y * b y‖ₑ ≤
      ENNReal.ofReal (A * s ^ (1 / 2 : ℝ)) * B * ENNReal.ofReal (‖x - c‖ ^ p) := by
    intro x hx
    rw [mem_compl_iff, Metric.mem_closedBall, not_le, dist_eq_norm] at hx
    have hxc : x ≠ c := by
      intro h; rw [h, sub_self, norm_zero] at hx; linarith
    by_cases hint : Integrable (fun y => K x y * b y)
    · have hi2 : Integrable (fun y => K x c * b y) := hb.const_mul _
      have h0 : ∫ y, K x c * b y = 0 := by rw [integral_const_mul, hb0, mul_zero]
      have h1 : ∫ y, K x y * b y = ∫ y, (K x y - K x c) * b y := by
        calc ∫ y, K x y * b y = (∫ y, K x y * b y) - ∫ y, K x c * b y := by rw [h0, sub_zero]
          _ = ∫ y, (K x y * b y - K x c * b y) := (integral_sub hint hi2).symm
          _ = ∫ y, (K x y - K x c) * b y := by congr 1; ext y; ring
      rw [h1]
      calc ‖∫ y, (K x y - K x c) * b y‖ₑ ≤ ∫⁻ y, ‖(K x y - K x c) * b y‖ₑ :=
            enorm_integral_le_lintegral_enorm _
        _ ≤ ∫⁻ y, ENNReal.ofReal (A * s ^ (1 / 2 : ℝ) * ‖x - c‖ ^ p) * ‖b y‖ₑ := by
            apply lintegral_mono
            intro y
            dsimp only
            by_cases hy : y ∈ Q.toSet
            · rw [enorm_mul]
              gcongr
              rw [Real.enorm_eq_ofReal_abs]
              apply ENNReal.ofReal_le_ofReal
              have hyc : ‖c - y‖ ≤ s / 2 := by
                have := Q.toSet_subset_closedBall_center hy
                rw [Metric.mem_closedBall, dist_eq_norm] at this
                rw [norm_sub_rev]; exact this
              have hH := hHol x c y hxc (by linarith)
              rw [abs_sub_comm]
              refine hH.trans ?_
              have hr : ‖c - y‖ ^ (1 / 2 : ℝ) ≤ s ^ (1 / 2 : ℝ) :=
                Real.rpow_le_rpow (norm_nonneg _) (by linarith) (by norm_num)
              have hq : 0 ≤ ‖x - c‖ ^ p := Real.rpow_nonneg (norm_nonneg _) _
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr hA) hq
            · rw [hbQ y hy, mul_zero, enorm_zero]; exact zero_le
        _ = ENNReal.ofReal (A * s ^ (1 / 2 : ℝ) * ‖x - c‖ ^ p) * B :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ = ENNReal.ofReal (A * s ^ (1 / 2 : ℝ)) * B * ENNReal.ofReal (‖x - c‖ ^ p) := by
            rw [ENNReal.ofReal_mul (mul_nonneg hA (Real.rpow_nonneg hs.le _))]; ring
    · rw [integral_undef hint, enorm_zero]; exact zero_le
  have hmeas : Measurable (fun x : Fin n → ℝ => ENNReal.ofReal (‖x - c‖ ^ p)) :=
    ((measurable_id.sub_const c).norm.pow_const _).ennreal_ofReal
  have hnn : 0 ≤ A * s ^ (1 / 2 : ℝ) := mul_nonneg hA (Real.rpow_nonneg hs.le _)
  rw [hdil]
  calc ∫⁻ x in (Metric.closedBall c s)ᶜ, ‖∫ y, K x y * b y‖ₑ
      ≤ ∫⁻ x in (Metric.closedBall c s)ᶜ,
          ENNReal.ofReal (A * s ^ (1 / 2 : ℝ)) * B * ENNReal.ofReal (‖x - c‖ ^ p) :=
        setLIntegral_mono' Metric.isClosed_closedBall.measurableSet.compl hpt
    _ = ENNReal.ofReal (A * s ^ (1 / 2 : ℝ)) * B *
          ∫⁻ x in (Metric.closedBall c s)ᶜ, ENNReal.ofReal (‖x - c‖ ^ p) :=
        lintegral_const_mul _ hmeas
    _ = ENNReal.ofReal (A * s ^ (1 / 2 : ℝ)) * B *
          (ENNReal.ofReal (s ^ (-(1 / 2 : ℝ))) * J) := by
        rw [hp, cz3_region n c hs]
    _ = ENNReal.ofReal (A * s ^ (1 / 2 : ℝ)) * ENNReal.ofReal (s ^ (-(1 / 2 : ℝ))) * J * B := by
        ring
    _ = ENNReal.ofReal (A * s ^ (1 / 2 : ℝ) * s ^ (-(1 / 2 : ℝ))) * J * B := by
        rw [← ENNReal.ofReal_mul hnn]
    _ = ENNReal.ofReal A * J * B := by
        rw [mul_assoc A, ← Real.rpow_add hs]; norm_num
    _ = ENNReal.ofReal (J.toReal * A) * B := by
        rw [mul_comm J.toReal, ENNReal.ofReal_mul hA, ENNReal.ofReal_toReal hJfin]

end

/-! ### Weak type `(1,1)` -/

section

/-- Measurability of `x ↦ ∫ K x y h y`. -/
theorem aestronglyMeasurable_kernelOp {n : ℕ} {K : (Fin n → ℝ) → (Fin n → ℝ) → ℝ}
    (hK : Measurable (Function.uncurry K)) {h : (Fin n → ℝ) → ℝ}
    (hh : AEStronglyMeasurable h volume) :
    AEStronglyMeasurable (fun x => ∫ y, K x y * h y) volume := by
  have : AEStronglyMeasurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => K p.1 p.2 * h p.2)
      (volume.prod volume) :=
    hK.aestronglyMeasurable.mul hh.comp_snd
  exact this.integral_prod_right'

/-- The weak type `(1,1)` bound. -/
theorem cz_weak_one_one (n : ℕ) [NeZero n] (A B : ℝ) :
    ∃ C₁ : ℝ, ∀ K : (Fin n → ℝ) → (Fin n → ℝ) → ℝ, Measurable (Function.uncurry K) →
      (∀ x y y', x ≠ y → 2 * ‖y - y'‖ ≤ ‖x - y‖ →
        |K x y - K x y'| ≤ A * ‖y - y'‖ ^ (1 / 2 : ℝ) * ‖x - y‖ ^ (-(n : ℝ) - 1 / 2)) →
      (∀ x, MemLp (K x) 2) →
      (∀ g : (Fin n → ℝ) → ℝ, MemLp g 2 →
        eLpNorm (fun x => ∫ y, K x y * g y) 2 volume ≤ ENNReal.ofReal B * eLpNorm g 2 volume) →
      ∀ f : (Fin n → ℝ) → ℝ, MemLp f 1 → MemLp f 2 → ∀ t : ℝ, 0 < t →
        ENNReal.ofReal t * volume {x | t < |∫ y, K x y * f y|} ≤
          ENNReal.ofReal C₁ * eLpNorm f 1 volume := by
  obtain ⟨Cb, hCb0, hbad⟩ := cz_bad_part n
  set A' := max A 0 with hA'
  have hA'0 : 0 ≤ A' := le_max_right _ _
  refine ⟨2 ^ n + 4 * B ^ 2 * 2 ^ n + 4 * (Cb * A'), ?_⟩
  intro K hK hHol hrow hL2 f hf1 hf2 t ht
  obtain ⟨𝒬, g, b, hdisj, hvol, hg2, hgnorm, hb, hbsum, hid⟩ := cz_decomposition hf1 hf2 ht
  set F := eLpNorm f 1 volume with hF
  have hdec : ∀ x, (∫ y, K x y * f y) = (∫ y, K x y * g y) + ∑' Q : 𝒬, ∫ y, K x y * b Q y :=
    fun x => hid (K x) (hrow x)
  -- the exceptional set
  set E := ⋃ Q ∈ 𝒬, Q.dilate 2 with hE
  have hEm : MeasurableSet E :=
    MeasurableSet.biUnion 𝒬.to_countable fun Q _ => measurableSet_closedBall
  set G : (Fin n → ℝ) → ℝ≥0∞ := fun x => ∑' Q : 𝒬, ‖(∫ y, K x y * b Q y)‖ₑ with hGdef
  have hsub : {x | t < |(∫ y, K x y * f y)|} ⊆ (E ∪ {x | ENNReal.ofReal (t / 2) ≤ ‖(∫ y, K x y * g y)‖ₑ}) ∪
      (Eᶜ ∩ {x | ENNReal.ofReal (t / 2) ≤ G x}) := by
    intro x hx
    have hx' : t < |(∫ y, K x y * f y)| := hx
    by_cases hxE : x ∈ E
    · exact Or.inl (Or.inl hxE)
    by_cases hgx : t / 2 < |(∫ y, K x y * g y)|
    · refine Or.inl (Or.inr ?_)
      show ENNReal.ofReal (t / 2) ≤ ‖(∫ y, K x y * g y)‖ₑ
      rw [Real.enorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal hgx.le
    · refine Or.inr ⟨hxE, ?_⟩
      show ENNReal.ofReal (t / 2) ≤ ∑' Q : 𝒬, ‖(∫ y, K x y * b Q y)‖ₑ
      rw [hdec x] at hx'
      have h1 : t / 2 < |∑' Q : 𝒬, (∫ y, K x y * b Q y)| := by
        have := abs_add_le ((∫ y, K x y * g y)) (∑' Q : 𝒬, (∫ y, K x y * b Q y))
        rw [not_lt] at hgx
        linarith
      calc ENNReal.ofReal (t / 2) ≤ ‖∑' Q : 𝒬, (∫ y, K x y * b Q y)‖ₑ := by
            rw [Real.enorm_eq_ofReal_abs]
            exact ENNReal.ofReal_le_ofReal h1.le
        _ ≤ _ := enorm_tsum_le_tsum_enorm
  -- (1) the exceptional set
  have h1 : ENNReal.ofReal t * volume E ≤ ENNReal.ofReal (2 ^ n) * F := by
    have hball : ∀ Q : DyadicCube n, volume (Q.dilate 2) =
        ENNReal.ofReal (2 ^ n) * volume Q.toSet := by
      intro Q
      rw [DyadicCube.dilate, Real.volume_pi_closedBall _ (by linarith [Q.side_pos]),
        DyadicCube.volume_toSet, Fintype.card_fin, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring
    calc ENNReal.ofReal t * volume E
        ≤ ENNReal.ofReal t * ∑' Q : 𝒬, volume ((Q : DyadicCube n).dilate 2) :=
          mul_le_mul_of_nonneg_left (measure_biUnion_le volume 𝒬.to_countable _) zero_le
      _ = ENNReal.ofReal (2 ^ n) * (ENNReal.ofReal t * ∑' Q : 𝒬, volume (Q : DyadicCube n).toSet) := by
          simp_rw [hball, ENNReal.tsum_mul_left]
          ring
      _ ≤ ENNReal.ofReal (2 ^ n) * F := mul_le_mul_of_nonneg_left hvol zero_le
  -- (2) the good part
  have h2 : ENNReal.ofReal t * volume {x | ENNReal.ofReal (t / 2) ≤ ‖(∫ y, K x y * g y)‖ₑ} ≤
      ENNReal.ofReal (4 * B ^ 2 * 2 ^ n) * F := by
    have hcheb := mul_meas_ge_le_pow_eLpNorm' (volume : Measure (Fin n → ℝ))
      (p := 2) two_ne_zero ENNReal.ofNat_ne_top (f := fun x => ∫ y, K x y * g y) (ENNReal.ofReal (t / 2))
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two] at hcheb
    have hB : eLpNorm (fun x => ∫ y, K x y * g y) 2 volume ^ 2 ≤ ENNReal.ofReal (B ^ 2) * (ENNReal.ofReal (2 ^ n * t) * F) := by
      calc eLpNorm (fun x => ∫ y, K x y * g y) 2 volume ^ 2 ≤ (ENNReal.ofReal B * eLpNorm g 2 volume) ^ 2 :=
            pow_le_pow_left₀ zero_le (hL2 g hg2) 2
        _ = ENNReal.ofReal B ^ 2 * eLpNorm g 2 volume ^ 2 := mul_pow _ _ _
        _ ≤ ENNReal.ofReal (B ^ 2) * (ENNReal.ofReal (2 ^ n * t) * F) := by
            gcongr
            calc ENNReal.ofReal B ^ 2 ≤ ENNReal.ofReal |B| ^ 2 :=
                  pow_le_pow_left₀ zero_le (ENNReal.ofReal_le_ofReal (le_abs_self B)) 2
              _ = ENNReal.ofReal (B ^ 2) := by
                  rw [← ENNReal.ofReal_pow (abs_nonneg B), sq_abs]
    have e1 : ENNReal.ofReal t = ENNReal.ofReal (4 / t) * ENNReal.ofReal (t / 2) ^ 2 := by
      rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp
      ring
    calc ENNReal.ofReal t * volume {x | ENNReal.ofReal (t / 2) ≤ ‖(∫ y, K x y * g y)‖ₑ}
        = ENNReal.ofReal (4 / t) * (ENNReal.ofReal (t / 2) ^ 2 *
            volume {x | ENNReal.ofReal (t / 2) ≤ ‖(∫ y, K x y * g y)‖ₑ}) := by rw [e1, mul_assoc]
      _ ≤ ENNReal.ofReal (4 / t) * (ENNReal.ofReal (B ^ 2) * (ENNReal.ofReal (2 ^ n * t) * F)) :=
          mul_le_mul_of_nonneg_left (hcheb.trans hB) zero_le
      _ = ENNReal.ofReal (4 * B ^ 2 * 2 ^ n) * F := by
          rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          field_simp
  -- (3) the bad part
  have hGm : AEMeasurable G (volume.restrict Eᶜ) := by
    refine AEMeasurable.tsum fun Q : 𝒬 => ?_
    exact (aestronglyMeasurable_kernelOp hK
      (hb (Q : DyadicCube n) Q.2).1.aestronglyMeasurable).enorm.restrict
  have h3 : ENNReal.ofReal t * volume (Eᶜ ∩ {x | ENNReal.ofReal (t / 2) ≤ G x}) ≤
      ENNReal.ofReal (4 * (Cb * A')) * F := by
    have hcheb := mul_meas_ge_le_lintegral₀ hGm (ENNReal.ofReal (t / 2))
    rw [Measure.restrict_apply' hEm.compl, inter_comm] at hcheb
    have hint : ∫⁻ x in Eᶜ, G x ≤ ENNReal.ofReal (Cb * A') * (2 * F) := by
      rw [lintegral_tsum fun Q : 𝒬 => (aestronglyMeasurable_kernelOp hK
        (hb (Q : DyadicCube n) Q.2).1.aestronglyMeasurable).enorm.restrict]
      calc ∑' Q : 𝒬, ∫⁻ x in Eᶜ, ‖(∫ y, K x y * b Q y)‖ₑ
          ≤ ∑' Q : 𝒬, ENNReal.ofReal (Cb * A') * ∫⁻ y, ‖b Q y‖ₑ := by
            refine ENNReal.tsum_le_tsum fun Q => ?_
            have hsub' : Eᶜ ⊆ ((Q : DyadicCube n).dilate 2)ᶜ :=
              compl_subset_compl.mpr (subset_biUnion_of_mem (u := fun Q => Q.dilate 2) Q.2)
            refine (lintegral_mono_set hsub').trans ?_
            obtain ⟨hbi, hbs, hbm⟩ := hb (Q : DyadicCube n) Q.2
            refine (hbad A K hK hHol Q (b Q) hbi hbs hbm).trans ?_
            gcongr
            exact le_max_left _ _
        _ = ENNReal.ofReal (Cb * A') * ∑' Q : 𝒬, ∫⁻ y, ‖b Q y‖ₑ := ENNReal.tsum_mul_left
        _ ≤ ENNReal.ofReal (Cb * A') * (2 * F) := mul_le_mul_of_nonneg_left hbsum zero_le
    have e2 : ENNReal.ofReal t = 2 * ENNReal.ofReal (t / 2) := by
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]
      congr 1
      ring
    calc ENNReal.ofReal t * volume (Eᶜ ∩ {x | ENNReal.ofReal (t / 2) ≤ G x})
        = 2 * (ENNReal.ofReal (t / 2) * volume (Eᶜ ∩ {x | ENNReal.ofReal (t / 2) ≤ G x})) := by
          rw [e2, mul_assoc]
      _ ≤ 2 * (ENNReal.ofReal (Cb * A') * (2 * F)) := mul_le_mul_of_nonneg_left (hcheb.trans hint) zero_le
      _ = ENNReal.ofReal (4 * (Cb * A')) * F := by
          rw [show ENNReal.ofReal (4 * (Cb * A')) = 4 * ENNReal.ofReal (Cb * A') by
            rw [ENNReal.ofReal_mul (by norm_num)]; simp]
          ring
  -- assembly
  calc ENNReal.ofReal t * volume {x | t < |(∫ y, K x y * f y)|}
      ≤ ENNReal.ofReal t * (volume E + volume {x | ENNReal.ofReal (t / 2) ≤ ‖(∫ y, K x y * g y)‖ₑ} +
          volume (Eᶜ ∩ {x | ENNReal.ofReal (t / 2) ≤ G x})) := by
        refine mul_le_mul_of_nonneg_left ((measure_mono hsub).trans ?_) zero_le
        exact (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
    _ = ENNReal.ofReal t * volume E +
          ENNReal.ofReal t * volume {x | ENNReal.ofReal (t / 2) ≤ ‖(∫ y, K x y * g y)‖ₑ} +
          ENNReal.ofReal t * volume (Eᶜ ∩ {x | ENNReal.ofReal (t / 2) ≤ G x}) := by ring
    _ ≤ ENNReal.ofReal (2 ^ n) * F + ENNReal.ofReal (4 * B ^ 2 * 2 ^ n) * F +
          ENNReal.ofReal (4 * (Cb * A')) * F := add_le_add (add_le_add h1 h2) h3
    _ = ENNReal.ofReal (2 ^ n + 4 * B ^ 2 * 2 ^ n + 4 * (Cb * A')) * F := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add (by positivity) (by positivity)]
        ring

end

/-! ### The theorem -/

section

/-- On `ℝ⁰` (a single point of mass one) all `Lᵖ` norms agree. -/
theorem eLpNorm_fin_zero (f : (Fin 0 → ℝ) → ℝ) {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞) :
    eLpNorm f p volume = ‖f (fun i => Fin.elim0 i)‖ₑ := by
  have hm : AEStronglyMeasurable f volume :=
    (Subsingleton.measurable (f := f)).aestronglyMeasurable
  have hvol : (volume : Measure (Fin 0 → ℝ)) = Measure.dirac (fun i => Fin.elim0 i) := by
    rw [volume_pi]
    exact Measure.pi_of_empty _ _
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp hm, hvol, lintegral_dirac,
    ← ENNReal.rpow_mul, mul_one_div_cancel (ENNReal.toReal_pos hp0 hp).ne', ENNReal.rpow_one]

/-- The Calderón–Zygmund theorem, `L² ⇒ L⁴`, for symmetric kernels. -/
theorem calderonZygmund_L4 {n : ℕ} (A B : ℝ) :
    ∃ U : ℝ, ∀ K : (Fin n → ℝ) → (Fin n → ℝ) → ℝ, Measurable (Function.uncurry K) →
      (∀ x y, K x y = K y x) →
      (∀ x y y', x ≠ y → 2 * ‖y - y'‖ ≤ ‖x - y‖ →
        |K x y - K x y'| ≤ A * ‖y - y'‖ ^ (1 / 2 : ℝ) * ‖x - y‖ ^ (-(n : ℝ) - 1 / 2)) →
      (∀ x, MemLp (K x) 2) →
      (∀ g h : (Fin n → ℝ) → ℝ, MemLp g 2 → MemLp h 2 →
        Integrable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => h p.1 * K p.1 p.2 * g p.2)
          (volume.prod volume)) →
      (∀ g : (Fin n → ℝ) → ℝ, MemLp g 2 →
        eLpNorm (fun x => ∫ y, K x y * g y) 2 volume ≤ ENNReal.ofReal B * eLpNorm g 2 volume) →
      ∀ g : (Fin n → ℝ) → ℝ, MemLp g 2 → MemLp g 4 →
        eLpNorm (fun x => ∫ y, K x y * g y) 4 volume ≤ ENNReal.ofReal U * eLpNorm g 4 volume := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨B, fun K _ _ _ _ _ hL2 g hg2 _ => ?_⟩
    have h := hL2 g hg2
    have h4 : (4 : ℝ≥0∞) ≠ 0 := by norm_num
    rw [eLpNorm_fin_zero (fun x => ∫ y, K x y * g y) two_ne_zero ENNReal.ofNat_ne_top,
      eLpNorm_fin_zero g two_ne_zero ENNReal.ofNat_ne_top] at h
    rw [eLpNorm_fin_zero (fun x => ∫ y, K x y * g y) h4 ENNReal.ofNat_ne_top,
      eLpNorm_fin_zero g h4 ENNReal.ofNat_ne_top]
    exact h
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨C₁, hweak⟩ := cz_weak_one_one n A B
  obtain ⟨C, hmar⟩ := marcinkiewicz_four_thirds (volume : Measure (Fin n → ℝ)) C₁ B
  refine ⟨C, fun K hK hsymm hHol hrow hfub hL2 g hg2 hg4 => ?_⟩
  let T : ((Fin n → ℝ) → ℝ) → (Fin n → ℝ) → ℝ := fun f x => ∫ y, K x y * f y
  have hmeas : ∀ f, MemLp f 2 → AEStronglyMeasurable (T f) volume :=
    fun f hf => aestronglyMeasurable_kernelOp hK hf.aestronglyMeasurable
  have hadd : ∀ f f', MemLp f 2 → MemLp f' 2 → T (f + f') =ᵐ[volume] T f + T f' := by
    intro f f' hf hf'
    refine Eventually.of_forall fun x => ?_
    have h1 : Integrable (fun y => K x y * f y) := (hrow x).integrable_mul hf
    have h2 : Integrable (fun y => K x y * f' y) := (hrow x).integrable_mul hf'
    show (∫ y, K x y * (f + f') y) = (∫ y, K x y * f y) + ∫ y, K x y * f' y
    rw [← integral_add h1 h2]
    simp only [Pi.add_apply, mul_add]
  have h43 := hmar T hmeas hadd (fun f hf1 hf2 t ht => hweak K hK hHol hrow hL2 f hf1 hf2 t ht)
    (fun f hf => hL2 f hf)
  have hT2 : ∀ f, MemLp f 2 → MemLp (T f) 2 := fun f hf =>
    (hL2 f hf).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf)
  have hadj : ∀ f h, MemLp f 2 → MemLp h 2 → ∫ x, T f x * h x = ∫ x, f x * T h x := by
    intro f h hf hh
    have hi := hfub f h hf hh
    calc ∫ x, T f x * h x = ∫ x, ∫ y, h x * K x y * f y := by
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          show (∫ y, K x y * f y) * h x = ∫ y, h x * K x y * f y
          rw [← integral_mul_const]
          congr 1
          funext y
          ring
      _ = ∫ y, ∫ x, h x * K x y * f y := integral_integral_swap hi
      _ = ∫ y, f y * T h y := by
          refine integral_congr_ae (Eventually.of_forall fun y => ?_)
          show (∫ x, h x * K x y * f y) = f y * ∫ x, K y x * h x
          rw [← integral_const_mul]
          congr 1
          funext x
          rw [hsymm y x]
          ring
  exact duality_four volume C T hT2 hadj h43 g hg2 hg4

end

end SFBelow
