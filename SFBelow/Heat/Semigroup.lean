import SFBelow.Heat.Kernel

/-!
# The two-parameter heat semigroup of an indicator (Section 6)

`u = (h_s ⊗ h_t) * 1_V` and its derivatives `D V a b`: bounds, integrability, differentiability in
`x`, `s` and `t`.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal Real Convolution

noncomputable section

namespace SFBelow
namespace Heat

theorem h2_heat_shift {s : ℝ} (hs : 0 < s) {z w : ℝ} (hw : |w| ≤ 1) :
    heat (2 * s) (z + w) ≤ Real.sqrt 2 * Real.exp (1 / (8 * s)) * heat (4 * s) z := by
  rw [heat_eq (by positivity), heat_eq (by positivity)]
  have h1 : (4 * π * (2 * s)) ^ (-(1 / 2 : ℝ)) =
      Real.sqrt 2 * (4 * π * (4 * s)) ^ (-(1 / 2 : ℝ)) := by
    have h2' : (2 * (4 * π * (2 * s))) ^ (-(1 / 2 : ℝ)) =
        2 ^ (-(1 / 2 : ℝ)) * (4 * π * (2 * s)) ^ (-(1 / 2 : ℝ)) :=
      Real.mul_rpow (by norm_num) (by positivity)
    rw [show 4 * π * (4 * s) = 2 * (4 * π * (2 * s)) by ring, h2', Real.sqrt_eq_rpow,
      ← mul_assoc ((2 : ℝ) ^ (1 / 2 : ℝ)), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have hw' := abs_le.1 hw
  have h2 : Real.exp (-((z + w) ^ 2) / (4 * (2 * s))) ≤
      Real.exp (1 / (8 * s)) * Real.exp (-(z ^ 2) / (4 * (4 * s))) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have h4 : 1 / (8 * s) + -(z ^ 2) / (4 * (4 * s)) - (-((z + w) ^ 2) / (4 * (2 * s))) =
        (2 + 2 * (z + w) ^ 2 - z ^ 2) / (16 * s) := by
      field_simp
      ring
    have h3 : 0 ≤ (2 + 2 * (z + w) ^ 2 - z ^ 2) / (16 * s) := by
      apply div_nonneg _ (by positivity)
      nlinarith [sq_nonneg (z + 2 * w), hw'.1, hw'.2]
    linarith
  rw [h1]
  calc _ ≤ Real.sqrt 2 * (4 * π * (4 * s)) ^ (-(1 / 2 : ℝ)) *
        (Real.exp (1 / (8 * s)) * Real.exp (-(z ^ 2) / (4 * (4 * s)))) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by ring

/-- Uniform bound on `heatD k s (z + w)` for `|w| ≤ 1`. -/
theorem h2_heatD_shift (k : ℕ) {s : ℝ} (hs : 0 < s) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ z w : ℝ, |w| ≤ 1 → |heatD k s (z + w)| ≤ C * heat (4 * s) z := by
  obtain ⟨C₀, hC₀, h₀⟩ := heatD_bound k
  refine ⟨C₀ * s ^ (-(k : ℝ) / 2) * (Real.sqrt 2 * Real.exp (1 / (8 * s))),
    by positivity, fun z w hw => ?_⟩
  calc |heatD k s (z + w)| ≤ C₀ * s ^ (-(k : ℝ) / 2) * heat (2 * s) (z + w) := h₀ s hs _
    _ ≤ C₀ * s ^ (-(k : ℝ) / 2) * (Real.sqrt 2 * Real.exp (1 / (8 * s)) * heat (4 * s) z) :=
        mul_le_mul_of_nonneg_left (h2_heat_shift hs hw) (by positivity)
    _ = _ := by ring

/-- Uniform bound on `heatD k s` for `s ∈ [s₀, s₁]`. -/
theorem h2_heatD_unif (k : ℕ) {s₀ s₁ : ℝ} (hs₀ : 0 < s₀) (_hs : s₀ ≤ s₁) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ s ∈ Icc s₀ s₁, ∀ z : ℝ, |heatD k s z| ≤ C * heat (2 * s₁) z := by
  obtain ⟨C₀, hC₀, h₀⟩ := heatD_bound k
  refine ⟨C₀ * s₀ ^ (-(k : ℝ) / 2) * Real.sqrt (2 * s₁ / (2 * s₀)), by positivity,
    fun s hs' z => ?_⟩
  have hspos : 0 < s := hs₀.trans_le hs'.1
  calc |heatD k s z| ≤ C₀ * s ^ (-(k : ℝ) / 2) * heat (2 * s) z := h₀ s hspos _
    _ ≤ C₀ * s₀ ^ (-(k : ℝ) / 2) * (Real.sqrt (2 * s₁ / (2 * s₀)) * heat (2 * s₁) z) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ hC₀)
          (heat_le_heat (by positivity) (by linarith [hs'.1]) (by linarith [hs'.2]) z)
          (heat_pos (by positivity) _).le (by positivity)
        exact Real.rpow_le_rpow_of_nonpos hs₀ hs'.1 (by
          have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
          linarith)
    _ = _ := by ring

variable {V : Set (ℝ × ℝ)} (hV : MeasurableSet V) (hfin : volume V ≠ ∞)
include hV hfin

omit hV hfin in
/-- The product kernel is integrable in `y`. -/
theorem h2_integrable_kernel (a b : ℕ) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x : ℝ × ℝ) :
    Integrable (fun y : ℝ × ℝ => heatD a s (x.1 - y.1) * heatD b t (x.2 - y.2)) :=
  ((integrable_heatD a hs).comp_sub_left x.1).mul_prod ((integrable_heatD b ht).comp_sub_left x.2)

theorem h2_integrable_ind : Integrable (V.indicator (1 : ℝ × ℝ → ℝ)) :=
  (integrableOn_const hfin).integrable_indicator hV

theorem h2_integrable (a b : ℕ) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x : ℝ × ℝ) :
    Integrable (fun y : ℝ × ℝ =>
      heatD a s (x.1 - y.1) * heatD b t (x.2 - y.2) * V.indicator 1 y) :=
  (h2_integrable_kernel a b hs ht x).mul_bdd (c := 1)
    (h2_integrable_ind hV hfin).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => by
      simp only [Real.norm_eq_abs]
      by_cases hy : y ∈ V <;> simp [hy])

set_option linter.unusedSectionVars false in
/-- `D` as a convolution. -/
theorem h2_D_eq_conv (a b : ℕ) (s t : ℝ) :
    D V a b s t = (V.indicator (1 : ℝ × ℝ → ℝ) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
      fun z : ℝ × ℝ => heatD a s z.1 * heatD b t z.2) := by
  funext x
  simp only [D, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul, Prod.fst_sub,
    Prod.snd_sub]
  congr 1; funext y; ring

theorem integrable_D (a b : ℕ) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    Integrable (D V a b s t) := by
  rw [h2_D_eq_conv hV hfin]
  exact (h2_integrable_ind hV hfin).integrable_convolution _
    ((integrable_heatD a hs).mul_prod (integrable_heatD b ht))

theorem integral_D_zero {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    ∫ x, D V 0 0 s t x = (volume V).toReal := by
  have hg : Integrable (fun z : ℝ × ℝ => heatD 0 s z.1 * heatD 0 t z.2) volume :=
    (integrable_heatD 0 hs).mul_prod (integrable_heatD 0 ht)
  rw [h2_D_eq_conv hV hfin, integral_convolution (μ := volume) (ν := volume)
    (ContinuousLinearMap.lsmul ℝ ℝ) (h2_integrable_ind hV hfin) hg]
  have hp : ∫ x : ℝ × ℝ, heatD 0 s x.1 * heatD 0 t x.2 =
      (∫ x, heatD 0 s x) * ∫ x, heatD 0 t x := integral_prod_mul _ _
  rw [hp, integral_heat hs, integral_heat ht, integral_indicator_one hV]
  simp [measureReal_def]

theorem h2_integrable_const_ind (c : ℝ) :
    Integrable (fun y : ℝ × ℝ => c * V.indicator 1 y) :=
  (h2_integrable_ind hV hfin).const_mul c

set_option linter.unusedSectionVars false in
theorem h2_integral_const_ind (c : ℝ) :
    ∫ y : ℝ × ℝ, c * V.indicator 1 y = c * (volume V).toReal := by
  rw [integral_const_mul, integral_indicator_one hV, measureReal_def]

omit hV hfin in
theorem h2_ind_nonneg (y : ℝ × ℝ) : 0 ≤ V.indicator (1 : ℝ × ℝ → ℝ) y :=
  Set.indicator_nonneg (fun _ _ => zero_le_one) y

omit hV hfin in
theorem h2_ind_le_one (y : ℝ × ℝ) : V.indicator (1 : ℝ × ℝ → ℝ) y ≤ 1 := by
  by_cases hy : y ∈ V <;> simp [hy]

omit hV hfin in
theorem h2_abs_mul_ind_le {p q A B : ℝ} (hp : |p| ≤ A) (hq : |q| ≤ B) (y : ℝ × ℝ) :
    |p * q * V.indicator 1 y| ≤ A * B * V.indicator 1 y := by
  rw [abs_mul, abs_mul, abs_of_nonneg (h2_ind_nonneg y)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul hp hq (abs_nonneg _) ((abs_nonneg _).trans hp)) (h2_ind_nonneg y)

omit hV hfin in
theorem h2_integral_kernel {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x : ℝ × ℝ) :
    ∫ y : ℝ × ℝ, heat s (x.1 - y.1) * heat t (x.2 - y.2) = 1 := by
  have hp : ∫ y : ℝ × ℝ, heat s (x.1 - y.1) * heat t (x.2 - y.2) =
      (∫ y, heat s (x.1 - y)) * ∫ y, heat t (x.2 - y) :=
    integral_prod_mul (fun y => heat s (x.1 - y)) (fun y => heat t (x.2 - y))
  rw [hp, integral_sub_left_eq_self, integral_sub_left_eq_self, integral_heat hs,
    integral_heat ht, mul_one]

set_option linter.unusedSectionVars false in
theorem D_zero_nonneg {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x : ℝ × ℝ) :
    0 ≤ D V 0 0 s t x :=
  integral_nonneg fun y => mul_nonneg (mul_nonneg (heat_pos hs _).le (heat_pos ht _).le)
    (h2_ind_nonneg y)

theorem D_zero_le_one {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x : ℝ × ℝ) :
    D V 0 0 s t x ≤ 1 := by
  rw [← h2_integral_kernel hs ht x]
  exact integral_mono (h2_integrable hV hfin 0 0 hs ht x) (h2_integrable_kernel 0 0 hs ht x)
    fun y => mul_le_of_le_one_right (mul_nonneg (heat_pos hs _).le (heat_pos ht _).le)
      (h2_ind_le_one y)

theorem D_zero_le {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x : ℝ × ℝ) :
    D V 0 0 s t x ≤ (4 * π * s) ^ (-(1 / 2 : ℝ)) * (4 * π * t) ^ (-(1 / 2 : ℝ)) *
      (volume V).toReal := by
  rw [← h2_integral_const_ind hV hfin]
  exact integral_mono (h2_integrable hV hfin 0 0 hs ht x) (h2_integrable_const_ind hV hfin _)
    fun y => mul_le_mul_of_nonneg_right
      (mul_le_mul (heat_le hs _) (heat_le ht _) (heat_pos ht _).le
        (Real.rpow_nonneg (by positivity) _)) (h2_ind_nonneg y)

omit hV hfin in
theorem h2_pow_split {s : ℝ} (hs : 0 < s) (a : ℕ) :
    s ^ (-(a : ℝ) / 2) * (4 * π * (2 * s)) ^ (-(1 / 2 : ℝ)) =
      (8 * π) ^ (-(1 / 2 : ℝ)) * s ^ (-((a : ℝ) + 1) / 2) := by
  rw [show 4 * π * (2 * s) = (8 * π) * s by ring, Real.mul_rpow (by positivity) hs.le,
    show -((a : ℝ) + 1) / 2 = -(a : ℝ) / 2 + -(1 / 2 : ℝ) by ring, Real.rpow_add hs]
  ring

theorem abs_D_le (a b : ℕ) : ∃ C : ℝ, ∀ s t : ℝ, 0 < s → 0 < t → ∀ x,
    |D V a b s t x| ≤ C * s ^ (-((a : ℝ) + 1) / 2) * t ^ (-((b : ℝ) + 1) / 2) := by
  obtain ⟨C₁, hC₁, h₁⟩ := heatD_bound a
  obtain ⟨C₂, hC₂, h₂⟩ := heatD_bound b
  refine ⟨C₁ * (8 * π) ^ (-(1 / 2 : ℝ)) * (C₂ * (8 * π) ^ (-(1 / 2 : ℝ))) * (volume V).toReal,
    fun s t hs ht x => ?_⟩
  have hs2 : 0 < 2 * s := by positivity
  have ht2 : 0 < 2 * t := by positivity
  have key : |D V a b s t x| ≤ ∫ y : ℝ × ℝ,
      (C₁ * s ^ (-(a : ℝ) / 2) * (4 * π * (2 * s)) ^ (-(1 / 2 : ℝ))) *
        (C₂ * t ^ (-(b : ℝ) / 2) * (4 * π * (2 * t)) ^ (-(1 / 2 : ℝ))) * V.indicator 1 y := by
    unfold D
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (h2_integrable_const_ind hV hfin _)
      (Filter.Eventually.of_forall fun y => ?_)
    simp only [Real.norm_eq_abs]
    refine h2_abs_mul_ind_le ?_ ?_ y
    · exact (h₁ s hs _).trans (mul_le_mul_of_nonneg_left (heat_le hs2 _) (by positivity))
    · exact (h₂ t ht _).trans (mul_le_mul_of_nonneg_left (heat_le ht2 _) (by positivity))
  rw [h2_integral_const_ind hV hfin] at key
  refine key.trans (le_of_eq ?_)
  rw [mul_assoc C₁, h2_pow_split hs, mul_assoc C₂, h2_pow_split ht]
  ring

theorem D_dominated (a b : ℕ) {s₀ s₁ t₀ t₁ : ℝ} (hs₀ : 0 < s₀) (hs : s₀ ≤ s₁) (ht₀ : 0 < t₀)
    (ht : t₀ ≤ t₁) : ∃ C : ℝ, ∀ s ∈ Icc s₀ s₁, ∀ t ∈ Icc t₀ t₁, ∀ x,
      |D V a b s t x| ≤ C * D V 0 0 (2 * s₁) (2 * t₁) x := by
  obtain ⟨C₁, hC₁, h₁⟩ := h2_heatD_unif a hs₀ hs
  obtain ⟨C₂, hC₂, h₂⟩ := h2_heatD_unif b ht₀ ht
  refine ⟨C₁ * C₂, fun s hs' t ht' x => ?_⟩
  have hs1 : 0 < 2 * s₁ := by linarith
  have ht1 : 0 < 2 * t₁ := by linarith
  unfold D
  rw [← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((h2_integrable hV hfin 0 0 hs1 ht1 x).const_mul _)
    (Filter.Eventually.of_forall fun y => ?_)
  simp only [Real.norm_eq_abs]
  refine (h2_abs_mul_ind_le (h₁ s hs' _) (h₂ t ht' _) y).trans (le_of_eq ?_)
  ring

omit hV hfin in
theorem h2_norm_smul_fst_le (c : ℝ) : ‖c • ContinuousLinearMap.fst ℝ ℝ ℝ‖ ≤ |c| := by
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ)

omit hV hfin in
theorem h2_norm_smul_snd_le (c : ℝ) : ‖c • ContinuousLinearMap.snd ℝ ℝ ℝ‖ ≤ |c| := by
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ)

theorem hasFDerivAt_D (a b : ℕ) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x : ℝ × ℝ) :
    HasFDerivAt (D V a b s t)
      (D V (a + 1) b s t x • ContinuousLinearMap.fst ℝ ℝ ℝ +
        D V a (b + 1) s t x • ContinuousLinearMap.snd ℝ ℝ ℝ) x := by
  obtain ⟨C₁, hC₁, h₁⟩ := h2_heatD_shift (a + 1) hs
  obtain ⟨C₂, hC₂, h₂⟩ := h2_heatD_shift b ht
  obtain ⟨C₃, hC₃, h₃⟩ := h2_heatD_shift a hs
  obtain ⟨C₄, hC₄, h₄⟩ := h2_heatD_shift (b + 1) ht
  have hs4 : 0 < 4 * s := by positivity
  have ht4 : 0 < 4 * t := by positivity
  let F : ℝ × ℝ → ℝ × ℝ → ℝ := fun x y =>
    heatD a s (x.1 - y.1) * heatD b t (x.2 - y.2) * V.indicator 1 y
  let F' : ℝ × ℝ → ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ) := fun x y =>
    (heatD (a + 1) s (x.1 - y.1) * heatD b t (x.2 - y.2) * V.indicator 1 y) •
        ContinuousLinearMap.fst ℝ ℝ ℝ +
      (heatD a s (x.1 - y.1) * heatD (b + 1) t (x.2 - y.2) * V.indicator 1 y) •
        ContinuousLinearMap.snd ℝ ℝ ℝ
  have hF : HasFDerivAt (fun x => ∫ y, F x y) (∫ y, F' x y) x := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (s := Metric.ball x 1)
      (bound := fun y => (C₁ * C₂ + C₃ * C₄) *
        (heat (4 * s) (x.1 - y.1) * heat (4 * t) (x.2 - y.2) * V.indicator 1 y))
      (Metric.ball_mem_nhds x one_pos) ?_ ?_ ?_ ?_ ?_ ?_
    · exact Filter.Eventually.of_forall fun x' =>
        (h2_integrable hV hfin a b hs ht x').aestronglyMeasurable
    · exact h2_integrable hV hfin a b hs ht x
    · exact ((h2_integrable hV hfin (a + 1) b hs ht x).smul_const _).aestronglyMeasurable.add
        ((h2_integrable hV hfin a (b + 1) hs ht x).smul_const _).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun y x' hx' => ?_
      have hd := Metric.mem_ball.1 hx'
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hd
      have hx1 : |x'.1 - x.1| ≤ 1 := hd.1.le
      have hx2 : |x'.2 - x.2| ≤ 1 := hd.2.le
      have e1 : x'.1 - y.1 = (x.1 - y.1) + (x'.1 - x.1) := by ring
      have e2 : x'.2 - y.2 = (x.2 - y.2) + (x'.2 - x.2) := by ring
      have hA : |heatD (a + 1) s (x'.1 - y.1) * heatD b t (x'.2 - y.2) * V.indicator 1 y| ≤
          (C₁ * heat (4 * s) (x.1 - y.1)) * (C₂ * heat (4 * t) (x.2 - y.2)) * V.indicator 1 y := by
        refine h2_abs_mul_ind_le ?_ ?_ y
        · rw [e1]; exact h₁ _ _ hx1
        · rw [e2]; exact h₂ _ _ hx2
      have hB : |heatD a s (x'.1 - y.1) * heatD (b + 1) t (x'.2 - y.2) * V.indicator 1 y| ≤
          (C₃ * heat (4 * s) (x.1 - y.1)) * (C₄ * heat (4 * t) (x.2 - y.2)) * V.indicator 1 y := by
        refine h2_abs_mul_ind_le ?_ ?_ y
        · rw [e1]; exact h₃ _ _ hx1
        · rw [e2]; exact h₄ _ _ hx2
      calc ‖F' x' y‖ ≤ ‖(heatD (a + 1) s (x'.1 - y.1) * heatD b t (x'.2 - y.2) * V.indicator 1 y) •
            ContinuousLinearMap.fst ℝ ℝ ℝ‖ +
            ‖(heatD a s (x'.1 - y.1) * heatD (b + 1) t (x'.2 - y.2) * V.indicator 1 y) •
            ContinuousLinearMap.snd ℝ ℝ ℝ‖ := norm_add_le _ _
        _ ≤ |heatD (a + 1) s (x'.1 - y.1) * heatD b t (x'.2 - y.2) * V.indicator 1 y| +
            |heatD a s (x'.1 - y.1) * heatD (b + 1) t (x'.2 - y.2) * V.indicator 1 y| :=
            add_le_add (h2_norm_smul_fst_le _) (h2_norm_smul_snd_le _)
        _ ≤ _ := add_le_add hA hB
        _ = _ := by ring
    · exact (h2_integrable hV hfin 0 0 hs4 ht4 x).const_mul _
    · refine Filter.Eventually.of_forall fun y x' _ => ?_
      have d1 : HasFDerivAt (fun x : ℝ × ℝ => heatD a s (x.1 - y.1))
          (heatD (a + 1) s (x'.1 - y.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) x' :=
        (hasDerivAt_heatD_x a hs _).comp_hasFDerivAt x' (hasFDerivAt_fst.sub_const y.1)
      have d2 : HasFDerivAt (fun x : ℝ × ℝ => heatD b t (x.2 - y.2))
          (heatD (b + 1) t (x'.2 - y.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) x' :=
        (hasDerivAt_heatD_x b ht _).comp_hasFDerivAt x' (hasFDerivAt_snd.sub_const y.2)
      refine ((d1.mul d2).mul_const (V.indicator 1 y)).congr_fderiv ?_
      refine ContinuousLinearMap.ext fun v => ?_
      simp only [F', add_apply, smul_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
      ring
  have hF' : (∫ y, F' x y) = D V (a + 1) b s t x • ContinuousLinearMap.fst ℝ ℝ ℝ +
      D V a (b + 1) s t x • ContinuousLinearMap.snd ℝ ℝ ℝ := by
    simp only [F']
    rw [integral_add ((h2_integrable hV hfin (a + 1) b hs ht x).smul_const _)
      ((h2_integrable hV hfin a (b + 1) hs ht x).smul_const _), integral_smul_const,
      integral_smul_const]
    rfl
  exact hF.congr_fderiv hF'

theorem continuous_D (a b : ℕ) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    Continuous (D V a b s t) :=
  continuous_iff_continuousAt.2 fun x => (hasFDerivAt_D hV hfin a b hs ht x).continuousAt

omit hV hfin in
theorem h2_ball_subset {s : ℝ} (hs : 0 < s) {σ : ℝ} (hσ : σ ∈ Metric.ball s (s / 2)) :
    σ ∈ Icc (s / 2) (2 * s) := by
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hσ
  constructor <;> linarith [hσ.1, hσ.2]

theorem hasDerivAt_D_s (a b : ℕ) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x : ℝ × ℝ) :
    HasDerivAt (fun s => D V a b s t x) (D V (a + 2) b s t x) s := by
  obtain ⟨C₁, hC₁, h₁⟩ := h2_heatD_unif (a + 2) (half_pos hs) (by linarith : s / 2 ≤ 2 * s)
  obtain ⟨C₂, hC₂, h₂⟩ := heatD_bound b
  have hs4 : 0 < 2 * (2 * s) := by positivity
  have ht2 : 0 < 2 * t := by positivity
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (s := Metric.ball s (s / 2))
    (F := fun σ y => heatD a σ (x.1 - y.1) * heatD b t (x.2 - y.2) * V.indicator 1 y)
    (F' := fun σ y => heatD (a + 2) σ (x.1 - y.1) * heatD b t (x.2 - y.2) * V.indicator 1 y)
    (bound := fun y => (C₁ * (C₂ * t ^ (-(b : ℝ) / 2))) *
      (heat (2 * (2 * s)) (x.1 - y.1) * heat (2 * t) (x.2 - y.2) * V.indicator 1 y))
    (Metric.ball_mem_nhds s (half_pos hs)) ?_ ?_ ?_ ?_ ?_ ?_
  · exact key.2
  · exact (eventually_gt_nhds hs).mono fun σ hσ =>
      (h2_integrable hV hfin a b hσ ht x).aestronglyMeasurable
  · exact h2_integrable hV hfin a b hs ht x
  · exact (h2_integrable hV hfin (a + 2) b hs ht x).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun y σ hσ => ?_
    simp only [Real.norm_eq_abs]
    refine (h2_abs_mul_ind_le (h₁ σ (h2_ball_subset hs hσ) _) (h₂ t ht _) y).trans
      (le_of_eq ?_)
    ring
  · exact (h2_integrable hV hfin 0 0 hs4 ht2 x).const_mul _
  · refine Filter.Eventually.of_forall fun y σ hσ => ?_
    have hσpos : 0 < σ := (half_pos hs).trans_le (h2_ball_subset hs hσ).1
    exact ((hasDerivAt_heatD_s a hσpos _).mul_const _).mul_const _

theorem hasDerivAt_D_t (a b : ℕ) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x : ℝ × ℝ) :
    HasDerivAt (fun t => D V a b s t x) (D V a (b + 2) s t x) t := by
  obtain ⟨C₁, hC₁, h₁⟩ := heatD_bound a
  obtain ⟨C₂, hC₂, h₂⟩ := h2_heatD_unif (b + 2) (half_pos ht) (by linarith : t / 2 ≤ 2 * t)
  have hs2 : 0 < 2 * s := by positivity
  have ht4 : 0 < 2 * (2 * t) := by positivity
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (s := Metric.ball t (t / 2))
    (F := fun τ y => heatD a s (x.1 - y.1) * heatD b τ (x.2 - y.2) * V.indicator 1 y)
    (F' := fun τ y => heatD a s (x.1 - y.1) * heatD (b + 2) τ (x.2 - y.2) * V.indicator 1 y)
    (bound := fun y => ((C₁ * s ^ (-(a : ℝ) / 2)) * C₂) *
      (heat (2 * s) (x.1 - y.1) * heat (2 * (2 * t)) (x.2 - y.2) * V.indicator 1 y))
    (Metric.ball_mem_nhds t (half_pos ht)) ?_ ?_ ?_ ?_ ?_ ?_
  · exact key.2
  · exact (eventually_gt_nhds ht).mono fun τ hτ =>
      (h2_integrable hV hfin a b hs hτ x).aestronglyMeasurable
  · exact h2_integrable hV hfin a b hs ht x
  · exact (h2_integrable hV hfin a (b + 2) hs ht x).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun y τ hτ => ?_
    simp only [Real.norm_eq_abs]
    refine (h2_abs_mul_ind_le (h₁ s hs _) (h₂ τ (h2_ball_subset ht hτ) _) y).trans
      (le_of_eq ?_)
    ring
  · exact (h2_integrable hV hfin 0 0 hs2 ht4 x).const_mul _
  · refine Filter.Eventually.of_forall fun y τ hτ => ?_
    have hτpos : 0 < τ := (half_pos ht).trans_le (h2_ball_subset ht hτ).1
    exact (((hasDerivAt_heatD_s b hτpos _).const_mul _).mul_const _)

end Heat
end SFBelow
