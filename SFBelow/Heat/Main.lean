import SFBelow.Heat.Mixed
import SFBelow.Heat.Limits

/-!
# The continuous two-parameter square function: Theorem 6.3

The energy identity `∫∫∫ (∂₁∂₂u)² = |V|/4`, the identities for the area function `A`, the
profile `Ψ_ε`, the completed square of Lemma 6.9, and the lower bounds (6.4) and (6.5).
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal Real

noncomputable section

namespace SFBelow
namespace Heat

/-! ### Joint continuity of the heat kernel -/

theorem contDiff_gauss : ContDiff ℝ ⊤ gauss := by
  unfold gauss
  fun_prop

theorem continuous_iteratedDeriv_gauss (k : ℕ) : Continuous (iteratedDeriv k gauss) :=
  contDiff_gauss.continuous_iteratedDeriv k le_top

theorem continuousOn_heatD_st (k : ℕ) :
    ContinuousOn (fun p : ℝ × ℝ => heatD k p.1 p.2) (Ioi 0 ×ˢ univ) := by
  unfold heatD
  refine ContinuousOn.mul ?_ ?_
  · exact ContinuousOn.rpow_const continuousOn_fst fun p hp => Or.inl (ne_of_gt hp.1)
  · refine (continuous_iteratedDeriv_gauss k).comp_continuousOn ?_
    refine ContinuousOn.div continuousOn_snd (continuousOn_fst.sqrt) fun p hp => ?_
    exact (Real.sqrt_pos.mpr hp.1).ne'

/-! ### The triple integrals as integrals over a product measure -/

/-- The parameter set `(0,∞) × (0,∞) × ℝ²`. -/
abbrev S : Set (ℝ × ℝ × (ℝ × ℝ)) := Ioi 0 ×ˢ Ioi 0 ×ˢ univ

theorem measurableSet_S : MeasurableSet S :=
  measurableSet_Ioi.prod (measurableSet_Ioi.prod MeasurableSet.univ)

theorem volume_restrict_S :
    (volume : Measure (ℝ × ℝ × (ℝ × ℝ))).restrict S =
      (volume.restrict (Ioi 0)).prod ((volume.restrict (Ioi 0)).prod volume) := by
  rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
  conv_rhs => rw [← Measure.restrict_univ (μ := (volume : Measure (ℝ × ℝ)))]
  rw [Measure.prod_restrict, Measure.prod_restrict]

theorem triple_eq (F : ℝ × ℝ × (ℝ × ℝ) → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ s in Ioi 0, ∫⁻ t in Ioi 0, ∫⁻ x, F (s, t, x) = ∫⁻ p in S, F p := by
  rw [volume_restrict_S, lintegral_prod _ hF.aemeasurable]
  refine lintegral_congr fun s => ?_
  exact (lintegral_prod _ (hF.comp measurable_prodMk_left).aemeasurable).symm

/-- `heatD k` is jointly measurable in `(s, x)` (on all of `ℝ × ℝ`, with junk values for `s ≤ 0`). -/
theorem measurable_heatD_st (k : ℕ) : Measurable (fun p : ℝ × ℝ => heatD k p.1 p.2) := by
  unfold heatD
  refine Measurable.mul ?_ ?_
  · exact measurable_fst.pow_const _
  · exact (continuous_iteratedDeriv_gauss k).measurable.comp (measurable_snd.div measurable_fst.sqrt)

/-- `D V a b` is jointly measurable in `(s, t, x)`. -/
theorem measurable_D_st (V : Set (ℝ × ℝ)) (hV : MeasurableSet V) (a b : ℕ) :
    Measurable (fun p : ℝ × ℝ × (ℝ × ℝ) => D V a b p.1 p.2.1 p.2.2) := by
  unfold D
  have h : Measurable (fun q : (ℝ × ℝ × (ℝ × ℝ)) × (ℝ × ℝ) =>
      heatD a q.1.1 (q.1.2.2.1 - q.2.1) * heatD b q.1.2.1 (q.1.2.2.2 - q.2.2) * V.indicator 1 q.2) := by
    refine Measurable.mul (Measurable.mul ?_ ?_) ?_
    · exact (measurable_heatD_st a).comp (measurable_fst.fst.prodMk (measurable_fst.snd.snd.fst.sub measurable_snd.fst))
    · exact (measurable_heatD_st b).comp (measurable_fst.snd.fst.prodMk (measurable_fst.snd.snd.snd.sub measurable_snd.snd))
    · exact (measurable_const.indicator hV).comp measurable_snd
  exact h.stronglyMeasurable.integral_prod_right'.measurable

/-- Iterated lintegrals of a function of `(u, ∂₁∂₂u)` as one integral over `S`. -/
theorem triple_D (V : Set (ℝ × ℝ)) (hV : MeasurableSet V) (f : ℝ → ℝ → ℝ)
    (hf : Measurable (Function.uncurry f)) :
    ∫⁻ s in Ioi 0, ∫⁻ t in Ioi 0, ∫⁻ x, ENNReal.ofReal (f (D V 0 0 s t x) (D V 1 1 s t x)) =
      ∫⁻ p in S, ENNReal.ofReal (f (D V 0 0 p.1 p.2.1 p.2.2) (D V 1 1 p.1 p.2.1 p.2.2)) :=
  triple_eq (fun p => ENNReal.ofReal (f (D V 0 0 p.1 p.2.1 p.2.2) (D V 1 1 p.1 p.2.1 p.2.2)))
    (ENNReal.measurable_ofReal.comp (hf.comp ((measurable_D_st V hV 0 0).prodMk (measurable_D_st V hV 1 1))))

end Heat
end SFBelow

namespace SFBelow
namespace Heat

variable {V : Set (ℝ × ℝ)} (hV : MeasurableSet V) (hfin : volume V ≠ ∞)
include hV hfin

/-- `(∂₁∂₂u)²` is integrable. -/
theorem integrable_D_sq {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    Integrable (fun x => D V 1 1 s t x ^ 2) := by
  obtain ⟨C, hC⟩ := abs_D_le hV hfin 1 1
  refine (integrable_D hV hfin 1 1 hs ht).mul_bdd (c := C * s ^ (-(((1:ℕ):ℝ) + 1) / 2) * t ^ (-(((1:ℕ):ℝ) + 1) / 2))
    (continuous_D hV hfin 1 1 hs ht).aestronglyMeasurable (Eventually.of_forall fun x => ?_) |>.congr
    (Eventually.of_forall fun x => by simp [sq])
  rw [Real.norm_eq_abs]
  exact hC s t hs ht x

omit hV hfin in
/-- The kernel `heat s (x₁ - y₁) heat t (x₂ - y₂)` as a function of `y`, for fixed `x`. -/
theorem integrable_kernel {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x : ℝ × ℝ) :
    Integrable (fun y : ℝ × ℝ => heat s (x.1 - y.1) * heat t (x.2 - y.2)) := by
  have h1 : Integrable (fun y : ℝ => heat s (x.1 - y)) :=
    (integrable_heatD 0 hs).comp_sub_left x.1
  have h2 : Integrable (fun y : ℝ => heat t (x.2 - y)) :=
    (integrable_heatD 0 ht).comp_sub_left x.2
  have := h1.mul_prod h2
  rwa [← Measure.volume_eq_prod] at this

omit hV hfin in
/-- The kernel as a function of `x`, for fixed `y`. -/
theorem integrable_kernel' {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (y : ℝ × ℝ) :
    Integrable (fun x : ℝ × ℝ => heat s (x.1 - y.1) * heat t (x.2 - y.2)) := by
  have h1 : Integrable (fun x : ℝ => heat s (x - y.1)) :=
    (integrable_heatD 0 hs).comp_sub_right y.1
  have h2 : Integrable (fun x : ℝ => heat t (x - y.2)) :=
    (integrable_heatD 0 ht).comp_sub_right y.2
  have := h1.mul_prod h2
  rwa [← Measure.volume_eq_prod] at this

omit hV hfin in
theorem integral_kernel {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x : ℝ × ℝ) :
    ∫ y : ℝ × ℝ, heat s (x.1 - y.1) * heat t (x.2 - y.2) = 1 := by
  rw [Measure.volume_eq_prod]
  have := integral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    (fun a => heat s (x.1 - a)) (fun b => heat t (x.2 - b))
  rw [this, integral_sub_left_eq_self (heat s) volume x.1, integral_sub_left_eq_self (heat t) volume x.2,
    integral_heat hs, integral_heat ht, one_mul]

omit hV hfin in
theorem kernel_nonneg {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x y : ℝ × ℝ) :
    0 ≤ heat s (x.1 - y.1) * heat t (x.2 - y.2) :=
  mul_nonneg (heat_pos hs _).le (heat_pos ht _).le

omit hV hfin in
theorem kernel_le {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x y : ℝ × ℝ) :
    heat s (x.1 - y.1) * heat t (x.2 - y.2) ≤ (4 * π * s) ^ (-(1 / 2 : ℝ)) * (4 * π * t) ^ (-(1 / 2 : ℝ)) :=
  mul_le_mul (heat_le hs _) (heat_le ht _) (heat_pos ht _).le (by positivity)

/-- The integrand of the area function is integrable in `y`. -/
theorem integrable_kernel_D_sq {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x : ℝ × ℝ) :
    Integrable (fun y : ℝ × ℝ => heat s (x.1 - y.1) * heat t (x.2 - y.2) * D V 1 1 s t y ^ 2) := by
  refine (integrable_D_sq hV hfin hs ht).bdd_mul (c := (4 * π * s) ^ (-(1 / 2 : ℝ)) * (4 * π * t) ^ (-(1 / 2 : ℝ)))
    ?_ (Eventually.of_forall fun y => ?_)
  · exact ((continuous_heatD 0 hs).comp (continuous_const.sub continuous_fst) |>.mul
      ((continuous_heatD 0 ht).comp (continuous_const.sub continuous_snd))).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (kernel_nonneg hs ht x y)]
    exact kernel_le hs ht x y

omit hfin in
/-- `∫_V heat s (x₁ - y₁) heat t (x₂ - y₂) dx = u(y)`. -/
theorem setIntegral_kernel (s t : ℝ) (y : ℝ × ℝ) :
    ∫ x in V, heat s (x.1 - y.1) * heat t (x.2 - y.2) = D V 0 0 s t y := by
  classical
  rw [← integral_indicator hV]
  unfold D
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [heat]
  rw [Set.indicator_apply, Set.indicator_apply]
  split_ifs <;> simp [← heat_even s (y.1 - x.1), ← heat_even t (y.2 - x.2), neg_sub]

/-- The area function as one integral over `S`, for each `x`. -/
theorem areaFunSq_eq (x : ℝ × ℝ) :
    areaFunSq V x = 4 * ∫⁻ q in S, ENNReal.ofReal
      (heat q.1 (x.1 - q.2.2.1) * heat q.2.1 (x.2 - q.2.2.2) * D V 1 1 q.1 q.2.1 q.2.2 ^ 2) := by
  unfold areaFunSq
  congr 1
  have e : ∀ s ∈ Ioi (0:ℝ), ∀ t ∈ Ioi (0:ℝ),
      ENNReal.ofReal (∫ y, heat s (x.1 - y.1) * heat t (x.2 - y.2) * D V 1 1 s t y ^ 2) =
        ∫⁻ y, ENNReal.ofReal (heat s (x.1 - y.1) * heat t (x.2 - y.2) * D V 1 1 s t y ^ 2) := by
    intro s hs t ht
    exact ofReal_integral_eq_lintegral_ofReal (integrable_kernel_D_sq hV hfin hs ht x)
      (Eventually.of_forall fun y => mul_nonneg (kernel_nonneg hs ht x y) (sq_nonneg _))
  rw [setLIntegral_congr_fun measurableSet_Ioi (fun s hs => setLIntegral_congr_fun measurableSet_Ioi
    (fun t ht => e s hs t ht))]
  exact triple_eq (fun q => ENNReal.ofReal (heat q.1 (x.1 - q.2.2.1) * heat q.2.1 (x.2 - q.2.2.2) *
    D V 1 1 q.1 q.2.1 q.2.2 ^ 2)) (by
    refine ENNReal.measurable_ofReal.comp (Measurable.mul (Measurable.mul ?_ ?_) ((measurable_D_st V hV 1 1).pow_const 2))
    · exact (measurable_heatD_st 0).comp (measurable_fst.prodMk (measurable_const.sub measurable_snd.snd.fst))
    · exact (measurable_heatD_st 0).comp (measurable_snd.fst.prodMk (measurable_const.sub measurable_snd.snd.snd)))

omit hfin in
/-- The joint integrand `(x, q) ↦ K_q(x - y) (∂₁∂₂u)²(q)` is measurable. -/
theorem measurable_joint :
    Measurable (fun z : (ℝ × ℝ) × (ℝ × ℝ × (ℝ × ℝ)) => ENNReal.ofReal
      (heat z.2.1 (z.1.1 - z.2.2.2.1) * heat z.2.2.1 (z.1.2 - z.2.2.2.2) * D V 1 1 z.2.1 z.2.2.1 z.2.2.2 ^ 2)) := by
  refine ENNReal.measurable_ofReal.comp (Measurable.mul (Measurable.mul ?_ ?_)
    (((measurable_D_st V hV 1 1).comp measurable_snd).pow_const 2))
  · exact (measurable_heatD_st 0).comp (measurable_snd.fst.prodMk (measurable_fst.fst.sub measurable_snd.snd.snd.fst))
  · exact (measurable_heatD_st 0).comp (measurable_snd.snd.fst.prodMk (measurable_fst.snd.sub measurable_snd.snd.snd.snd))

/-- `∫_V (A 1_V)² = 4 ∫∫∫ u (∂₁∂₂u)²` (6.2). -/
theorem setLIntegral_areaFunSq :
    ∫⁻ x in V, areaFunSq V x =
      4 * ∫⁻ s in Ioi 0, ∫⁻ t in Ioi 0, ∫⁻ x, ENNReal.ofReal (D V 0 0 s t x * D V 1 1 s t x ^ 2) := by
  have h1 : ∫⁻ x in V, areaFunSq V x = 4 * ∫⁻ x in V, ∫⁻ q in S, ENNReal.ofReal
      (heat q.1 (x.1 - q.2.2.1) * heat q.2.1 (x.2 - q.2.2.2) * D V 1 1 q.1 q.2.1 q.2.2 ^ 2) := by
    simp_rw [areaFunSq_eq hV hfin]
    exact lintegral_const_mul' _ _ (by norm_num)
  rw [h1, triple_D V hV (fun u q => u * q ^ 2) (measurable_fst.mul (measurable_snd.pow_const 2))]
  congr 1
  rw [lintegral_lintegral_swap (measurable_joint hV).aemeasurable]
  refine setLIntegral_congr_fun measurableSet_S (fun q hq => ?_)
  obtain ⟨hs, ht, -⟩ := hq
  simp only [mem_Ioi] at hs ht
  have e : ∀ x : ℝ × ℝ, ENNReal.ofReal (heat q.1 (x.1 - q.2.2.1) * heat q.2.1 (x.2 - q.2.2.2) *
      D V 1 1 q.1 q.2.1 q.2.2 ^ 2) = ENNReal.ofReal (heat q.1 (x.1 - q.2.2.1) * heat q.2.1 (x.2 - q.2.2.2)) *
      ENNReal.ofReal (D V 1 1 q.1 q.2.1 q.2.2 ^ 2) :=
    fun x => ENNReal.ofReal_mul (kernel_nonneg hs ht x q.2.2)
  simp_rw [e]
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_kernel' hs ht q.2.2).integrableOn
      (Eventually.of_forall fun x => kernel_nonneg hs ht x q.2.2),
    setIntegral_kernel hV q.1 q.2.1 q.2.2, ← ENNReal.ofReal_mul (D_zero_nonneg hV hfin hs ht _)]

/-! ### The energy `∫ (∂₁∂₂u)² dx` on boxes -/

/-- `∫ (∂₁∂₂u)² dx` as a function of `(s, t)`. -/
def Qsq (V : Set (ℝ × ℝ)) (s t : ℝ) : ℝ := ∫ x, D V 1 1 s t x ^ 2

omit hfin in
theorem measurable_Qsq : Measurable (fun p : ℝ × ℝ => Qsq V p.1 p.2) := by
  unfold Qsq
  have h : Measurable (fun q : (ℝ × ℝ) × (ℝ × ℝ) => D V 1 1 q.1.1 q.1.2 q.2 ^ 2) :=
    ((measurable_D_st V hV 1 1).comp
      (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))).pow_const 2
  exact h.stronglyMeasurable.integral_prod_right'.measurable

set_option linter.unusedSectionVars false in
theorem Qsq_nonneg (s t : ℝ) : 0 ≤ Qsq V s t := integral_nonneg fun _ => sq_nonneg _

theorem lintegral_D_sq {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    ∫⁻ x, ENNReal.ofReal (D V 1 1 s t x ^ 2) = ENNReal.ofReal (Qsq V s t) :=
  (ofReal_integral_eq_lintegral_ofReal (integrable_D_sq hV hfin hs ht)
    (Eventually.of_forall fun _ => sq_nonneg _)).symm

/-- `∫ (∂₁∂₂u)² dx` is bounded on compact boxes. -/
theorem Qsq_bound {a b c d : ℝ} (ha : 0 < a) (hab : a ≤ b) (hc : 0 < c) (hcd : c ≤ d) :
    ∃ M : ℝ, ∀ s ∈ Icc a b, ∀ t ∈ Icc c d, Qsq V s t ≤ M := by
  obtain ⟨C₁, hC₁⟩ := D_dominated hV hfin 1 1 ha hab hc hcd
  obtain ⟨C₂, hC₂⟩ := abs_D_le hV hfin 1 1
  set K := |C₂| * a ^ (-(((1:ℕ):ℝ) + 1) / 2) * c ^ (-(((1:ℕ):ℝ) + 1) / 2) with hK
  refine ⟨|C₁| * K * (volume V).toReal, fun s hs t ht => ?_⟩
  have hs0 : 0 < s := ha.trans_le hs.1
  have ht0 : 0 < t := hc.trans_le ht.1
  have hb2 : 0 < 2 * b := by linarith
  have hd2 : 0 < 2 * d := by linarith
  have hQ : ∀ x, |D V 1 1 s t x| ≤ K := fun x => by
    have h1 : s ^ (-(((1:ℕ):ℝ) + 1) / 2) ≤ a ^ (-(((1:ℕ):ℝ) + 1) / 2) :=
      Real.rpow_le_rpow_of_nonpos ha hs.1 (by norm_num)
    have h2 : t ^ (-(((1:ℕ):ℝ) + 1) / 2) ≤ c ^ (-(((1:ℕ):ℝ) + 1) / 2) :=
      Real.rpow_le_rpow_of_nonpos hc ht.1 (by norm_num)
    refine (hC₂ s t hs0 ht0 x).trans ?_
    rw [hK]
    exact mul_le_mul (mul_le_mul (le_abs_self C₂) h1 (Real.rpow_nonneg hs0.le _) (abs_nonneg _)) h2
      (Real.rpow_nonneg ht0.le _) (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg ha.le _))
  have hpt : ∀ x, D V 1 1 s t x ^ 2 ≤ |C₁| * K * D V 0 0 (2 * b) (2 * d) x := fun x => by
    have h0 : 0 ≤ D V 0 0 (2 * b) (2 * d) x := D_zero_nonneg hV hfin hb2 hd2 x
    have hA : |D V 1 1 s t x| ≤ |C₁| * D V 0 0 (2 * b) (2 * d) x :=
      (hC₁ s hs t ht x).trans (mul_le_mul_of_nonneg_right (le_abs_self _) h0)
    calc D V 1 1 s t x ^ 2 = |D V 1 1 s t x| * |D V 1 1 s t x| := by rw [← sq_abs, sq]
      _ ≤ (|C₁| * D V 0 0 (2 * b) (2 * d) x) * K :=
          mul_le_mul hA (hQ x) (abs_nonneg _) (mul_nonneg (abs_nonneg _) h0)
      _ = |C₁| * K * D V 0 0 (2 * b) (2 * d) x := by ring
  calc Qsq V s t ≤ ∫ x, |C₁| * K * D V 0 0 (2 * b) (2 * d) x :=
        integral_mono (integrable_D_sq hV hfin hs0 ht0)
          ((integrable_D hV hfin 0 0 hb2 hd2).const_mul _) hpt
    _ = |C₁| * K * (volume V).toReal := by
        rw [integral_const_mul, integral_D_zero hV hfin hb2 hd2]

omit hV hfin in
/-- The box `[a,b] × [c,d] × ℝ²`. -/
abbrev box (a b c d : ℝ) : Set (ℝ × ℝ × (ℝ × ℝ)) := Icc a b ×ˢ Icc c d ×ˢ univ

omit hV hfin in
theorem measurableSet_box (a b c d : ℝ) : MeasurableSet (box a b c d) :=
  measurableSet_Icc.prod (measurableSet_Icc.prod MeasurableSet.univ)

theorem integrableOn_Qsq {a b c d : ℝ} (_ha : 0 < a) (_hab : a ≤ b) (_hc : 0 < c) (_hcd : c ≤ d)
    {M : ℝ} (hM : ∀ s ∈ Icc a b, ∀ t ∈ Icc c d, Qsq V s t ≤ M) {s : ℝ} (hs : s ∈ Icc a b) :
    IntegrableOn (fun t => Qsq V s t) (Ioc c d) := by
  refine (integrableOn_const (C := M) (by simp)).mono' ?_ ?_
  · exact ((measurable_Qsq hV).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (Qsq_nonneg hV hfin s t)]
    exact hM s hs t (Ioc_subset_Icc_self ht)

/-- Inner conversion: `∫⁻ t in [c,d], ∫⁻ x, (∂₁∂₂u)² = ofReal (∫_c^d Qsq)`. -/
theorem lintegral_inner {a b c d : ℝ} (ha : 0 < a) (hab : a ≤ b) (hc : 0 < c) (hcd : c ≤ d)
    {M : ℝ} (hM : ∀ s ∈ Icc a b, ∀ t ∈ Icc c d, Qsq V s t ≤ M) {s : ℝ} (hs : s ∈ Icc a b) :
    ∫⁻ t in Icc c d, ∫⁻ x, ENNReal.ofReal (D V 1 1 s t x ^ 2) =
      ENNReal.ofReal (∫ t in c..d, Qsq V s t) := by
  have hs0 : 0 < s := ha.trans_le hs.1
  have e : ∀ t ∈ Icc c d, (fun t => ∫⁻ x, ENNReal.ofReal (D V 1 1 s t x ^ 2)) t =
      (fun t => ENNReal.ofReal (Qsq V s t)) t :=
    fun t ht => lintegral_D_sq hV hfin hs0 (hc.trans_le ht.1)
  rw [setLIntegral_congr_fun measurableSet_Icc e, intervalIntegral.integral_of_le hcd,
    ← integral_Icc_eq_integral_Ioc]
  exact (ofReal_integral_eq_lintegral_ofReal
    ((integrableOn_Icc_iff_integrableOn_Ioc' (by simp)).mpr (integrableOn_Qsq hV hfin ha hab hc hcd hM hs))
    (Eventually.of_forall fun t => Qsq_nonneg hV hfin s t)).symm

theorem integrableOn_inner {a b c d : ℝ} (ha : 0 < a) (hab : a ≤ b) (hc : 0 < c) (hcd : c ≤ d)
    {M : ℝ} (hM : ∀ s ∈ Icc a b, ∀ t ∈ Icc c d, Qsq V s t ≤ M) :
    IntegrableOn (fun s => ∫ t in c..d, Qsq V s t) (Icc a b) := by
  refine (integrableOn_const (C := M * (d - c)) (by simp)).mono' ?_ ?_
  · have h := ((measurable_Qsq hV).stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Ioc c d))).measurable
    have e : (fun s => ∫ t in c..d, Qsq V s t) = fun s => ∫ t in Ioc c d, Qsq V s t :=
      funext fun s => intervalIntegral.integral_of_le hcd
    rw [e]
    exact h.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [Real.norm_eq_abs, abs_of_nonneg (intervalIntegral.integral_nonneg hcd fun t _ => Qsq_nonneg hV hfin s t)]
    calc ∫ t in c..d, Qsq V s t ≤ ∫ t in c..d, M :=
          intervalIntegral.integral_mono_on hcd
            ((intervalIntegrable_iff_integrableOn_Ioc_of_le hcd).mpr
              (integrableOn_Qsq hV hfin ha hab hc hcd hM hs)) (by simp)
            fun t ht => hM s hs t ht
      _ = M * (d - c) := by simp [mul_comm]

omit hV hfin in
theorem volume_restrict_box (a b c d : ℝ) :
    (volume : Measure (ℝ × ℝ × (ℝ × ℝ))).restrict (box a b c d) =
      (volume.restrict (Icc a b)).prod ((volume.restrict (Icc c d)).prod volume) := by
  rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
  conv_rhs => rw [← Measure.restrict_univ (μ := (volume : Measure (ℝ × ℝ)))]
  rw [Measure.prod_restrict, Measure.prod_restrict]

set_option maxHeartbeats 800000 in
/-- The lintegral of `(∂₁∂₂u)²` over a box equals the real iterated integral. -/
theorem lintegral_box {a b c d : ℝ} (ha : 0 < a) (hab : a ≤ b) (hc : 0 < c) (hcd : c ≤ d) :
    ∫⁻ p in box a b c d, ENNReal.ofReal (D V 1 1 p.1 p.2.1 p.2.2 ^ 2) =
      ENNReal.ofReal (∫ s in a..b, ∫ t in c..d, Qsq V s t) := by
  have hmeas : Measurable (fun p : ℝ × ℝ × (ℝ × ℝ) => ENNReal.ofReal (D V 1 1 p.1 p.2.1 p.2.2 ^ 2)) :=
    ENNReal.measurable_ofReal.comp ((measurable_D_st V hV 1 1).pow_const 2)
  have hm : AEMeasurable (fun p : ℝ × ℝ × (ℝ × ℝ) => ENNReal.ofReal (D V 1 1 p.1 p.2.1 p.2.2 ^ 2))
      ((volume.restrict (Icc a b)).prod ((volume.restrict (Icc c d)).prod volume)) :=
    hmeas.aemeasurable
  rw [volume_restrict_box]
  rw [lintegral_prod _ hm]
  show ∫⁻ s in Icc a b, ∫⁻ q : ℝ × (ℝ × ℝ), ENNReal.ofReal (D V 1 1 s q.1 q.2 ^ 2)
    ∂((volume.restrict (Icc c d)).prod volume) = _
  obtain ⟨M, hM⟩ := Qsq_bound hV hfin ha hab hc hcd
  have h2 : ∀ s ∈ Icc a b, (fun s => ∫⁻ q : ℝ × (ℝ × ℝ), ENNReal.ofReal (D V 1 1 s q.1 q.2 ^ 2)
      ∂((volume.restrict (Icc c d)).prod volume)) s =
      (fun s => ENNReal.ofReal (∫ t in c..d, Qsq V s t)) s := by
    intro s hs
    have hm2' : AEMeasurable (fun q : ℝ × (ℝ × ℝ) => ENNReal.ofReal (D V 1 1 s q.1 q.2 ^ 2))
        ((volume.restrict (Icc c d)).prod volume) := (hmeas.comp measurable_prodMk_left).aemeasurable
    show ∫⁻ q : ℝ × (ℝ × ℝ), ENNReal.ofReal (D V 1 1 s q.1 q.2 ^ 2)
      ∂((volume.restrict (Icc c d)).prod volume) = _
    rw [lintegral_prod _ hm2']
    show ∫⁻ t in Icc c d, ∫⁻ x, ENNReal.ofReal (D V 1 1 s t x ^ 2) = _
    exact lintegral_inner hV hfin ha hab hc hcd hM hs
  rw [setLIntegral_congr_fun measurableSet_Icc h2, intervalIntegral.integral_of_le hab,
    ← integral_Icc_eq_integral_Ioc]
  exact (ofReal_integral_eq_lintegral_ofReal (integrableOn_inner hV hfin ha hab hc hcd hM)
    (Eventually.of_forall fun s => intervalIntegral.integral_nonneg hcd fun t _ =>
      Qsq_nonneg hV hfin s t)).symm


/-! ### The energy identity (Lemma 6.1 for indicators) -/

omit hV hfin in
theorem sq_isC4On : IsC4On (fun y : ℝ => y ^ 2) (fun y => 2 * y) (fun _ => 2) (fun _ => 0) (fun _ => 0) univ where
  isOpen := isOpen_univ
  subset := subset_univ _
  d1 := fun y _ => by simpa using (hasDerivAt_pow 2 y)
  d2 := fun y _ => by simpa using (hasDerivAt_id y).const_mul 2
  d3 := fun y _ => hasDerivAt_const y 2
  d4 := fun y _ => hasDerivAt_const y 0
  cont4 := continuousOn_const

set_option linter.unusedSectionVars false in
theorem PhiST_sq {s t : ℝ} (_hs : 0 < s) (_ht : 0 < t) :
    PhiST (fun _ => 2) (fun _ => 0) (fun _ => 0) V s t = 4 * Qsq V s t := by
  unfold PhiST mixedIntegrand Qsq
  rw [← integral_const_mul]
  congr 1
  funext x
  ring

/-- `Φ` for `Ψ = y²`. -/
abbrev Phi2 (V : Set (ℝ × ℝ)) (s t : ℝ) : ℝ := Phi (fun y => y ^ 2) V s t

theorem Phi2_box {a b c d : ℝ} (ha : 0 < a) (hab : a ≤ b) (hc : 0 < c) (hcd : c ≤ d) :
    ∫⁻ p in box a b c d, ENNReal.ofReal (D V 1 1 p.1 p.2.1 p.2.2 ^ 2) =
      ENNReal.ofReal ((Phi2 V a c - Phi2 V a d - Phi2 V b c + Phi2 V b d) / 4) := by
  rw [lintegral_box hV hfin ha hab hc hcd, Phi_box hV hfin sq_isC4On (by simp) ha hab hc hcd]
  congr 1
  have e : ∀ s ∈ Icc a b, ∫ t in c..d, PhiST (fun _ => 2) (fun _ => 0) (fun _ => 0) V s t =
      4 * ∫ t in c..d, Qsq V s t := by
    intro s hs
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht => ?_
    exact PhiST_sq hV hfin (ha.trans_le hs.1) (hc.trans_le ((uIcc_of_le hcd ▸ ht).1))
  rw [intervalIntegral.integral_congr (fun s hs => e s (uIcc_of_le hab ▸ hs)),
    intervalIntegral.integral_const_mul]
  ring

omit hV hfin in
theorem Phi2_hyp : (∀ y ∈ Icc (0 : ℝ) 1, 0 ≤ (fun y : ℝ => y ^ 2) y) ∧
    (∀ M ∈ Ioc (0 : ℝ) 1, ∀ y ∈ Icc 0 M, (fun y : ℝ => y ^ 2) y ≤ (fun y : ℝ => y ^ 2) M / M * y) ∧
    Tendsto (fun M => (fun y : ℝ => y ^ 2) M / M) (𝓝[>] 0) (𝓝 0) ∧
    ContinuousOn (fun y : ℝ => y ^ 2) (Icc 0 1) := by
  refine ⟨fun y _ => sq_nonneg y, fun M hM y hy => ?_, ?_, (continuous_pow 2).continuousOn⟩
  · simp only
    rw [show M ^ 2 / M = M by field_simp]
    nlinarith [hy.1, hy.2]
  · have : (fun M : ℝ => M ^ 2 / M) =ᶠ[𝓝[>] 0] fun M => M := by
      filter_upwards [self_mem_nhdsWithin] with M hM
      simp only [mem_Ioi] at hM
      field_simp
    exact (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).congr' this.symm

/-- First limit: `b, d → ∞` with `a, c` fixed. -/
theorem lintegral_Ici {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    ∫⁻ p in Ici a ×ˢ Ici c ×ˢ univ, ENNReal.ofReal (D V 1 1 p.1 p.2.1 p.2.2 ^ 2) =
      ENNReal.ofReal (Phi2 V a c / 4) := by
  obtain ⟨h0, h1, h2, h3⟩ := Phi2_hyp
  set F : ℝ × ℝ × (ℝ × ℝ) → ℝ≥0∞ := fun p => ENNReal.ofReal (D V 1 1 p.1 p.2.1 p.2.2 ^ 2) with hF
  have hFm : Measurable F := ENNReal.measurable_ofReal.comp ((measurable_D_st V hV 1 1).pow_const 2)
  set B : ℕ → Set (ℝ × ℝ × (ℝ × ℝ)) := fun n => box a (a + n) c (c + n) with hB
  have hBm : ∀ n, MeasurableSet (B n) := fun n => measurableSet_box _ _ _ _
  have hmono : Monotone B := by
    intro m n hmn
    have hmn' : (m : ℝ) ≤ n := Nat.cast_le.mpr hmn
    refine prod_mono (Icc_subset_Icc le_rfl (by linarith))
      (prod_mono (Icc_subset_Icc le_rfl (by linarith)) le_rfl)
  have hU : (⋃ n, B n) = Ici a ×ˢ Ici c ×ˢ univ := by
    ext ⟨s, t, x⟩
    simp only [mem_iUnion, hB, box, mem_prod, mem_Icc, mem_Ici, mem_univ, and_true]
    constructor
    · rintro ⟨n, ⟨h1, -⟩, ⟨h2, -⟩⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨n, hn⟩ := exists_nat_ge (max (s - a) (t - c))
      exact ⟨n, ⟨h1, by linarith [le_max_left (s - a) (t - c)]⟩, ⟨h2, by linarith [le_max_right (s - a) (t - c)]⟩⟩
  -- monotone convergence
  have hsup : ∫⁻ p in ⋃ n, B n, F p = ⨆ n, ∫⁻ p in B n, F p := by
    have : ∀ n, ∫⁻ p in B n, F p = ∫⁻ p, (B n).indicator F p := fun n => (lintegral_indicator (hBm n) F).symm
    simp_rw [this, ← lintegral_indicator (MeasurableSet.iUnion hBm) F]
    rw [← lintegral_iSup (fun n => hFm.indicator (hBm n))
      (fun m n hmn => indicator_le_indicator_of_subset (hmono hmn) (fun _ => zero_le))]
    congr 1
    funext p
    by_cases hp : p ∈ ⋃ n, B n
    · obtain ⟨n, hn⟩ := mem_iUnion.mp hp
      rw [indicator_of_mem hp]
      refine le_antisymm (le_iSup_of_le n (by rw [indicator_of_mem hn]))
        (iSup_le fun m => indicator_le_self' (fun _ _ => zero_le) p)
    · rw [indicator_of_notMem hp]
      refine le_antisymm zero_le (iSup_le fun m => ?_)
      rw [indicator_of_notMem (fun h => hp (mem_iUnion.mpr ⟨m, h⟩))]
  rw [← hU, hsup]
  -- the values on the boxes and their limit
  have hval : ∀ n : ℕ, ∫⁻ p in B n, F p = ENNReal.ofReal
      ((Phi2 V a c - Phi2 V a (c + n) - Phi2 V (a + n) c + Phi2 V (a + n) (c + n)) / 4) :=
    fun n => Phi2_box hV hfin ha (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]) hc
      (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])
  have hlim : Tendsto (fun n : ℕ => ∫⁻ p in B n, F p) atTop (𝓝 (ENNReal.ofReal (Phi2 V a c / 4))) := by
    have e : (fun n : ℕ => ∫⁻ p in B n, F p) = fun n : ℕ => ENNReal.ofReal
        ((Phi2 V a c - Phi2 V a (c + (n:ℝ)) - Phi2 V (a + (n:ℝ)) c + Phi2 V (a + (n:ℝ)) (c + (n:ℝ))) / 4) :=
      funext hval
    rw [e]
    refine ENNReal.tendsto_ofReal ?_
    have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have ha' : Tendsto (fun n : ℕ => a + (n : ℝ)) atTop atTop := tendsto_atTop_add_const_left _ a hn
    have hc' : Tendsto (fun n : ℕ => c + (n : ℝ)) atTop atTop := tendsto_atTop_add_const_left _ c hn
    have t1 : Tendsto (fun n : ℕ => Phi2 V a (c + n)) atTop (𝓝 0) :=
      (tendsto_Phi_atTop_t (Ψ := fun y => y ^ 2) hV hfin h0 h1 h2 h3 ha).comp hc'
    have t2 : Tendsto (fun n : ℕ => Phi2 V (a + n) c) atTop (𝓝 0) :=
      (tendsto_Phi_atTop_s (Ψ := fun y => y ^ 2) hV hfin h0 h1 h2 h3 hc).comp ha'
    have t3 : Tendsto (fun n : ℕ => Phi2 V (a + n) (c + n)) atTop (𝓝 0) := by
      have h := (tendsto_Phi_atTop_prod (Ψ := fun y => y ^ 2) hV hfin h0 h1 h2 h3).comp
        (ha'.prodMk hc')
      exact h
    have := (((tendsto_const_nhds (x := Phi2 V a c)).sub t1).sub t2).add t3
    rw [sub_zero, sub_zero, add_zero] at this
    exact this.div_const 4
  have hmono' : Monotone (fun n : ℕ => ∫⁻ p in B n, F p) := fun m n hmn => lintegral_mono_set (hmono hmn)
  exact tendsto_nhds_unique (tendsto_atTop_iSup hmono') hlim

omit hV hfin in
/-- Monotone convergence along an increasing sequence of measurable sets. -/
theorem lintegral_iUnion_mono {α : Type*} [MeasurableSpace α] {μ : Measure α} {F : α → ℝ≥0∞}
    (hF : Measurable F) {B : ℕ → Set α} (hBm : ∀ n, MeasurableSet (B n)) (hmono : Monotone B) :
    ∫⁻ p in ⋃ n, B n, F p ∂μ = ⨆ n, ∫⁻ p in B n, F p ∂μ := by
  have : ∀ n, ∫⁻ p in B n, F p ∂μ = ∫⁻ p, (B n).indicator F p ∂μ :=
    fun n => (lintegral_indicator (hBm n) F).symm
  simp_rw [this, ← lintegral_indicator (MeasurableSet.iUnion hBm) F]
  rw [← lintegral_iSup (fun n => hF.indicator (hBm n))
    (fun m n hmn => indicator_le_indicator_of_subset (hmono hmn) (fun _ => zero_le))]
  congr 1
  funext p
  by_cases hp : p ∈ ⋃ n, B n
  · obtain ⟨n, hn⟩ := mem_iUnion.mp hp
    rw [indicator_of_mem hp]
    exact le_antisymm (le_iSup_of_le n (by rw [indicator_of_mem hn]))
      (iSup_le fun m => indicator_le_self' (fun _ _ => zero_le) p)
  · rw [indicator_of_notMem hp]
    refine le_antisymm zero_le (iSup_le fun m => ?_)
    rw [indicator_of_notMem (fun h => hp (mem_iUnion.mpr ⟨m, h⟩))]

omit hV hfin in
theorem tendsto_inv_succ_prod : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1), 1 / ((n : ℝ) + 1)))
    atTop (𝓝[>] 0 ×ˢ 𝓝[>] 0) := by
  have h : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n => by simp only [mem_Ioi]; positivity⟩
  exact h.prodMk h

/-- Second limit: `a, c → 0`. -/
theorem lintegral_S_sq :
    ∫⁻ p in S, ENNReal.ofReal (D V 1 1 p.1 p.2.1 p.2.2 ^ 2) = volume V / 4 := by
  set F : ℝ × ℝ × (ℝ × ℝ) → ℝ≥0∞ := fun p => ENNReal.ofReal (D V 1 1 p.1 p.2.1 p.2.2 ^ 2) with hF
  have hFm : Measurable F := ENNReal.measurable_ofReal.comp ((measurable_D_st V hV 1 1).pow_const 2)
  set C : ℕ → Set (ℝ × ℝ × (ℝ × ℝ)) := fun n => Ici (1 / ((n : ℝ) + 1)) ×ˢ Ici (1 / ((n : ℝ) + 1)) ×ˢ univ
    with hC
  have hCm : ∀ n, MeasurableSet (C n) := fun n => measurableSet_Ici.prod (measurableSet_Ici.prod MeasurableSet.univ)
  have hmono : Monotone C := by
    intro m n hmn
    have hmn' : (m : ℝ) ≤ n := Nat.cast_le.mpr hmn
    have : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    exact prod_mono (Ici_subset_Ici.mpr this) (prod_mono (Ici_subset_Ici.mpr this) le_rfl)
  have hU : (⋃ n, C n) = S := by
    ext ⟨s, t, x⟩
    simp only [mem_iUnion, hC, mem_prod, mem_Ici, mem_univ, and_true, S, mem_Ioi]
    constructor
    · rintro ⟨n, h1, h2⟩
      exact ⟨lt_of_lt_of_le (by positivity) h1, lt_of_lt_of_le (by positivity) h2⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min h1 h2)
      exact ⟨n, (hn.le.trans (min_le_left _ _)), (hn.le.trans (min_le_right _ _))⟩
  rw [← hU, lintegral_iUnion_mono hFm hCm hmono]
  have hval : ∀ n : ℕ, ∫⁻ p in C n, F p = ENNReal.ofReal (Phi2 V (1 / ((n : ℝ) + 1)) (1 / ((n : ℝ) + 1)) / 4) :=
    fun n => lintegral_Ici hV hfin (by positivity) (by positivity)
  have hlim : Tendsto (fun n : ℕ => ∫⁻ p in C n, F p) atTop (𝓝 (volume V / 4)) := by
    have e : (fun n : ℕ => ∫⁻ p in C n, F p) =
        fun n : ℕ => ENNReal.ofReal (Phi2 V (1 / ((n : ℝ) + 1)) (1 / ((n : ℝ) + 1)) / 4) := funext hval
    rw [e]
    have hL : ∀ y ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (0 : ℝ) 1, |(fun y : ℝ => y ^ 2) y - (fun y : ℝ => y ^ 2) z| ≤ 2 * |y - z| := by
      intro y hy z hz
      simp only
      calc |y ^ 2 - z ^ 2| = |y + z| * |y - z| := by rw [sq_sub_sq, abs_mul]
        _ ≤ 2 * |y - z| := by
          have h : |y + z| ≤ 2 := by rw [abs_le]; constructor <;> linarith [hy.1, hy.2, hz.1, hz.2]
          exact mul_le_mul_of_nonneg_right h (abs_nonneg _)
    have h := (tendsto_Phi_zero (Ψ := fun y => y ^ 2) hV hfin hL (by simp)).comp tendsto_inv_succ_prod
    simp only [one_pow, one_mul] at h
    have h2 : Tendsto (fun n : ℕ => Phi2 V (1 / ((n : ℝ) + 1)) (1 / ((n : ℝ) + 1)) / 4) atTop
        (𝓝 ((volume V).toReal / 4)) := h.div_const 4
    have h3 := ENNReal.tendsto_ofReal h2
    rwa [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_toReal hfin,
      show ENNReal.ofReal 4 = 4 by norm_num] at h3
  have hmono' : Monotone (fun n : ℕ => ∫⁻ p in C n, F p) := fun m n hmn => lintegral_mono_set (hmono hmn)
  exact tendsto_nhds_unique (tendsto_atTop_iSup hmono') hlim

/-- The energy `∫∫∫ (∂₁∂₂u)² = |V| / 4` (Lemma 6.1 for indicators). -/
theorem energy_eq :
    ∫⁻ s in Ioi 0, ∫⁻ t in Ioi 0, ∫⁻ x, ENNReal.ofReal (D V 1 1 s t x ^ 2) = volume V / 4 := by
  rw [triple_D V hV (fun _ q => q ^ 2) (measurable_snd.pow_const 2)]
  exact lintegral_S_sq hV hfin

theorem lintegral_areaFunSq : ∫⁻ x, areaFunSq V x = volume V := by
  have h1 : ∫⁻ x, areaFunSq V x = 4 * ∫⁻ x : ℝ × ℝ, ∫⁻ q in S, ENNReal.ofReal
      (heat q.1 (x.1 - q.2.2.1) * heat q.2.1 (x.2 - q.2.2.2) * D V 1 1 q.1 q.2.1 q.2.2 ^ 2) := by
    simp_rw [areaFunSq_eq hV hfin]
    exact lintegral_const_mul' _ _ (by norm_num)
  rw [h1, lintegral_lintegral_swap (measurable_joint hV).aemeasurable]
  have h2 : ∫⁻ q in S, ∫⁻ x : ℝ × ℝ, ENNReal.ofReal
      (heat q.1 (x.1 - q.2.2.1) * heat q.2.1 (x.2 - q.2.2.2) * D V 1 1 q.1 q.2.1 q.2.2 ^ 2) =
      ∫⁻ p in S, ENNReal.ofReal (D V 1 1 p.1 p.2.1 p.2.2 ^ 2) := by
    refine setLIntegral_congr_fun measurableSet_S (fun q hq => ?_)
    obtain ⟨hs, ht, -⟩ := hq
    simp only [mem_Ioi] at hs ht
    have e : ∀ x : ℝ × ℝ, ENNReal.ofReal (heat q.1 (x.1 - q.2.2.1) * heat q.2.1 (x.2 - q.2.2.2) *
        D V 1 1 q.1 q.2.1 q.2.2 ^ 2) = ENNReal.ofReal (heat q.1 (x.1 - q.2.2.1) * heat q.2.1 (x.2 - q.2.2.2)) *
        ENNReal.ofReal (D V 1 1 q.1 q.2.1 q.2.2 ^ 2) :=
      fun x => ENNReal.ofReal_mul (kernel_nonneg hs ht x q.2.2)
    simp_rw [e]
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_kernel' hs ht q.2.2)
        (Eventually.of_forall fun x => kernel_nonneg hs ht x q.2.2)]
    have e2 : ∫ x : ℝ × ℝ, heat q.1 (x.1 - q.2.2.1) * heat q.2.1 (x.2 - q.2.2.2) = 1 := by
      rw [← integral_kernel hs ht q.2.2]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only
      rw [← heat_even q.1 (q.2.2.1 - x.1), ← heat_even q.2.1 (q.2.2.2 - x.2), neg_sub, neg_sub]
    rw [e2, ENNReal.ofReal_one, one_mul]
  rw [h2, lintegral_S_sq hV hfin, ENNReal.mul_div_cancel (by norm_num) (by norm_num)]

/-- Theorem 6.3, (6.5), from (6.4) by Cauchy–Schwarz. -/
theorem lower_bound_of_sqrt (hsq : ENNReal.ofReal (2 / 45) * volume V ≤
      ∫⁻ s in Ioi 0, ∫⁻ t in Ioi 0, ∫⁻ x,
        ENNReal.ofReal (Real.sqrt (D V 0 0 s t x) * D V 1 1 s t x ^ 2)) :
    ENNReal.ofReal (64 / 2025) * volume V ≤ ∫⁻ x in V, areaFunSq V x := by
  rw [setLIntegral_areaFunSq hV hfin, triple_D V hV (fun u q => u * q ^ 2)
    (measurable_fst.mul (measurable_snd.pow_const 2))]
  rw [triple_D V hV (fun u q => Real.sqrt u * q ^ 2)
    (show Measurable (fun p : ℝ × ℝ => Real.sqrt p.1 * p.2 ^ 2) from
      measurable_fst.sqrt.mul (measurable_snd.pow_const 2))] at hsq
  have hE := lintegral_S_sq hV hfin
  set X := ∫⁻ p in S, ENNReal.ofReal (D V 0 0 p.1 p.2.1 p.2.2 * D V 1 1 p.1 p.2.1 p.2.2 ^ 2) with hX
  set A := ∫⁻ p in S, ENNReal.ofReal (Real.sqrt (D V 0 0 p.1 p.2.1 p.2.2) * D V 1 1 p.1 p.2.1 p.2.2 ^ 2) with hA
  -- Cauchy–Schwarz
  have hCS : A ^ 2 ≤ X * (volume V / 4) := by
    rw [← hE]
    have hf : AEMeasurable (fun p : ℝ × ℝ × (ℝ × ℝ) => ENNReal.ofReal
        (Real.sqrt (D V 0 0 p.1 p.2.1 p.2.2) * |D V 1 1 p.1 p.2.1 p.2.2|)) (volume.restrict S) :=
      (ENNReal.measurable_ofReal.comp ((measurable_D_st V hV 0 0).sqrt.mul (measurable_D_st V hV 1 1).abs)).aemeasurable
    have hg : AEMeasurable (fun p : ℝ × ℝ × (ℝ × ℝ) => ENNReal.ofReal |D V 1 1 p.1 p.2.1 p.2.2|)
        (volume.restrict S) := (ENNReal.measurable_ofReal.comp (measurable_D_st V hV 1 1).abs).aemeasurable
    have h := lintegral_mul_sq_le hf hg
    have e1 : ∀ p ∈ S, ENNReal.ofReal (Real.sqrt (D V 0 0 p.1 p.2.1 p.2.2) * |D V 1 1 p.1 p.2.1 p.2.2|) *
        ENNReal.ofReal |D V 1 1 p.1 p.2.1 p.2.2| =
        ENNReal.ofReal (Real.sqrt (D V 0 0 p.1 p.2.1 p.2.2) * D V 1 1 p.1 p.2.1 p.2.2 ^ 2) := by
      intro p _
      rw [← ENNReal.ofReal_mul (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _))]
      congr 1
      rw [mul_assoc, abs_mul_abs_self, sq]
    have e2 : ∀ p ∈ S, ENNReal.ofReal (Real.sqrt (D V 0 0 p.1 p.2.1 p.2.2) * |D V 1 1 p.1 p.2.1 p.2.2|) ^ 2 =
        ENNReal.ofReal (D V 0 0 p.1 p.2.1 p.2.2 * D V 1 1 p.1 p.2.1 p.2.2 ^ 2) := by
      intro p hp
      obtain ⟨hs, ht, -⟩ := hp
      rw [← ENNReal.ofReal_pow (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)), mul_pow,
        Real.sq_sqrt (D_zero_nonneg hV hfin hs ht _), sq_abs]
    have e3 : ∀ p ∈ S, ENNReal.ofReal |D V 1 1 p.1 p.2.1 p.2.2| ^ 2 =
        ENNReal.ofReal (D V 1 1 p.1 p.2.1 p.2.2 ^ 2) := by
      intro p _
      rw [← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    rw [setLIntegral_congr_fun measurableSet_S e1, setLIntegral_congr_fun measurableSet_S e2,
      setLIntegral_congr_fun measurableSet_S e3] at h
    exact h
  -- conclude
  by_cases hV0 : volume V = 0
  · rw [hV0, mul_zero]; exact zero_le
  have hv : volume V ≠ ∞ := hfin
  have h1 : (ENNReal.ofReal (2 / 45) * volume V) ^ 2 ≤ X * (volume V / 4) := (pow_le_pow_left₀ zero_le hsq 2).trans hCS
  have h2 : ENNReal.ofReal (2 / 45) ^ 2 * volume V * volume V ≤ (X / 4) * volume V := by
    calc ENNReal.ofReal (2 / 45) ^ 2 * volume V * volume V = (ENNReal.ofReal (2 / 45) * volume V) ^ 2 := by ring
      _ ≤ X * (volume V / 4) := h1
      _ = (X / 4) * volume V := by rw [← mul_div_assoc, ENNReal.mul_div_right_comm]
  have h3 : ENNReal.ofReal (2 / 45) ^ 2 * volume V ≤ X / 4 := by
    calc ENNReal.ofReal (2 / 45) ^ 2 * volume V
        = ENNReal.ofReal (2 / 45) ^ 2 * volume V * volume V / volume V :=
          (ENNReal.mul_div_cancel_right hV0 hv).symm
      _ ≤ (X / 4) * volume V / volume V := ENNReal.div_le_div_right h2 _
      _ = X / 4 := ENNReal.mul_div_cancel_right hV0 hv
  have h4 : 4 * (ENNReal.ofReal (2 / 45) ^ 2 * volume V) ≤ X := by
    calc 4 * (ENNReal.ofReal (2 / 45) ^ 2 * volume V) ≤ 4 * (X / 4) := mul_le_mul_of_nonneg_left h3 zero_le
      _ = X := ENNReal.mul_div_cancel (by norm_num) (by norm_num)
  calc ENNReal.ofReal (64 / 2025) * volume V = 4 * (4 * (ENNReal.ofReal (2 / 45) ^ 2 * volume V)) := by
        rw [← ENNReal.ofReal_pow (by norm_num), show ((2:ℝ) / 45) ^ 2 = 4 / 2025 by norm_num,
          show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by simp, ← mul_assoc, ← mul_assoc,
          ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
        norm_num
    _ ≤ 4 * X := mul_le_mul_of_nonneg_left h4 zero_le


/-! ### The profile `Ψ_ε` -/
omit hV hfin

/-! ### The profile `Ψ_ε` and its derivatives -/

/-- `Ψ_ε(y) = (y + ε)^{5/2} - ε^{5/2} - (5/2) ε^{3/2} y`. -/
def psiE (ε y : ℝ) : ℝ := (y + ε) ^ (5 / 2 : ℝ) - ε ^ (5 / 2 : ℝ) - 5 / 2 * ε ^ (3 / 2 : ℝ) * y
def psiE1 (ε y : ℝ) : ℝ := 5 / 2 * (y + ε) ^ (3 / 2 : ℝ) - 5 / 2 * ε ^ (3 / 2 : ℝ)
def psiE2 (ε y : ℝ) : ℝ := 15 / 4 * (y + ε) ^ (1 / 2 : ℝ)
def psiE3 (ε y : ℝ) : ℝ := 15 / 8 * (y + ε) ^ (-(1 / 2 : ℝ))
def psiE4 (ε y : ℝ) : ℝ := -(15 / 16) * (y + ε) ^ (-(3 / 2 : ℝ))

theorem hasDerivAt_rpow_add {r ε y : ℝ} (hy : -ε < y) :
    HasDerivAt (fun y => (y + ε) ^ r) (r * (y + ε) ^ (r - 1)) y := by
  have h2 : HasDerivAt (fun y => y + ε) 1 y := (hasDerivAt_id y).add_const ε
  have := h2.rpow_const (p := r) (Or.inl (by simp; linarith))
  convert this using 1
  ring

theorem psiE_isC4On {ε : ℝ} (hε : 0 < ε) :
    IsC4On (psiE ε) (psiE1 ε) (psiE2 ε) (psiE3 ε) (psiE4 ε) (Ioi (-ε)) where
  isOpen := isOpen_Ioi
  subset := fun y hy => by simp only [mem_Ioi]; linarith [hy.1]
  d1 := fun y hy => by
    have h := (hasDerivAt_rpow_add (r := 5 / 2) hy).sub_const (ε ^ (5 / 2 : ℝ))
    have h2 := h.sub ((hasDerivAt_id y).const_mul (5 / 2 * ε ^ (3 / 2 : ℝ)))
    convert h2 using 1
    · funext z; simp [psiE]
    · simp only [psiE1]; norm_num
  d2 := fun y hy => by
    have h := (hasDerivAt_rpow_add (r := 3 / 2) hy).const_mul (5 / 2)
    have h2 := h.sub_const (5 / 2 * ε ^ (3 / 2 : ℝ))
    convert h2 using 1
    · funext z; simp [psiE1]
    · simp only [psiE2]; norm_num; ring
  d3 := fun y hy => by
    have h := (hasDerivAt_rpow_add (r := 1 / 2) hy).const_mul (15 / 4)
    convert h using 1
    · funext z; simp [psiE2]
    · simp only [psiE3]; norm_num; ring
  d4 := fun y hy => by
    have h := (hasDerivAt_rpow_add (r := -(1 / 2)) hy).const_mul (15 / 8)
    convert h using 1
    · funext z; simp [psiE3]
    · simp only [psiE4]; norm_num; ring
  cont4 := by
    refine ContinuousOn.mul continuousOn_const ?_
    refine ContinuousOn.rpow_const (continuousOn_id.add continuousOn_const) fun y hy => ?_
    left; simp only [mem_Ioi] at hy; exact ne_of_gt (by linarith)

theorem psiE_zero (ε : ℝ) : psiE ε 0 = 0 := by simp [psiE]

theorem psiE1_zero (ε : ℝ) : psiE1 ε 0 = 0 := by simp [psiE1]

/-- `Ψ_ε` is convex on `[0, ∞)` with `Ψ_ε(0) = Ψ_ε'(0) = 0`: hence `Ψ_ε ≥ 0`,
`Ψ_ε(y) ≤ Ψ_ε(M) y / M` on `[0, M]`, and `Ψ_ε(M)/M → 0`. -/
theorem psiE1_nonneg {ε y : ℝ} (hε : 0 < ε) (hy : 0 ≤ y) : 0 ≤ psiE1 ε y := by
  unfold psiE1
  have : ε ^ (3 / 2 : ℝ) ≤ (y + ε) ^ (3 / 2 : ℝ) :=
    Real.rpow_le_rpow hε.le (by linarith) (by norm_num)
  linarith

theorem psiE1_mono {ε : ℝ} (hε : 0 < ε) : MonotoneOn (psiE1 ε) (Ici 0) := by
  intro a ha b hb hab
  unfold psiE1
  have : (a + ε) ^ (3 / 2 : ℝ) ≤ (b + ε) ^ (3 / 2 : ℝ) :=
    Real.rpow_le_rpow (by linarith [mem_Ici.mp ha]) (by linarith) (by norm_num)
  linarith

theorem psiE_nonneg {ε y : ℝ} (hε : 0 < ε) (hy : 0 ≤ y) : 0 ≤ psiE ε y := by
  have hmono : MonotoneOn (psiE ε) (Icc 0 y) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 y) ?_ ?_ ?_
    · exact HasDerivAt.continuousOn fun z hz => (psiE_isC4On hε).d1 z (by
        simp only [mem_Ioi]; linarith [hz.1])
    · exact fun z hz => ((psiE_isC4On hε).d1 z (by
        simp only [mem_Ioi, interior_Icc] at hz ⊢; linarith [hz.1])).differentiableAt.differentiableWithinAt
    · intro z hz
      rw [interior_Icc] at hz
      rw [((psiE_isC4On hε).d1 z (by simp only [mem_Ioi]; linarith [hz.1])).deriv]
      exact psiE1_nonneg hε hz.1.le
  have := hmono (left_mem_Icc.mpr hy) (right_mem_Icc.mpr hy) hy
  rwa [psiE_zero] at this

theorem psiE_convexOn {ε : ℝ} (hε : 0 < ε) : ConvexOn ℝ (Ici 0) (psiE ε) := by
  refine MonotoneOn.convexOn_of_deriv (convex_Ici 0) ?_ ?_ ?_
  · exact HasDerivAt.continuousOn fun z hz => (psiE_isC4On hε).d1 z (by
      simp only [mem_Ioi]; linarith [mem_Ici.mp hz])
  · exact fun z hz => ((psiE_isC4On hε).d1 z (by
      simp only [mem_Ioi, interior_Ici] at hz ⊢; linarith)).differentiableAt.differentiableWithinAt
  · rw [interior_Ici]
    intro a ha b hb hab
    rw [((psiE_isC4On hε).d1 a (by simp only [mem_Ioi] at ha ⊢; linarith)).deriv,
      ((psiE_isC4On hε).d1 b (by simp only [mem_Ioi] at hb ⊢; linarith)).deriv]
    exact psiE1_mono hε (mem_Ici.mpr (le_of_lt ha)) (mem_Ici.mpr (le_of_lt hb)) hab

theorem psiE_le_linear {ε M y : ℝ} (hε : 0 < ε) (hM : 0 < M) (hy : y ∈ Icc 0 M) :
    psiE ε y ≤ psiE ε M / M * y := by
  obtain ⟨hy0, hyM⟩ := hy
  have h := (psiE_convexOn hε).2 (mem_Ici.mpr le_rfl) (mem_Ici.mpr hM.le)
    (show 0 ≤ 1 - y / M by rw [sub_nonneg]; exact div_le_one_of_le₀ hyM hM.le)
    (show 0 ≤ y / M by positivity) (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, psiE_zero] at h
  have e : y / M * M = y := by field_simp
  rw [e] at h
  calc psiE ε y ≤ y / M * psiE ε M := h
    _ = psiE ε M / M * y := by ring

theorem tendsto_psiE_div {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun M => psiE ε M / M) (𝓝[>] 0) (𝓝 0) := by
  have hd := (psiE_isC4On hε).d1 0 (by simp [hε])
  rw [psiE1_zero] at hd
  have := hd.tendsto_slope_zero_right
  simp only [psiE_zero, sub_zero, zero_add] at this
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with M hM
  simp only [mem_Ioi] at hM
  rw [smul_eq_mul, inv_mul_eq_div]

theorem psiE_lipschitz {ε : ℝ} (hε : 0 < ε) : ∀ y ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (0 : ℝ) 1,
    |psiE ε y - psiE ε z| ≤ psiE1 ε 1 * |y - z| := by
  intro y hy z hz
  have hd : ∀ w ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (psiE ε) (psiE1 ε w) (Icc 0 1) w := fun w hw =>
    ((psiE_isC4On hε).d1 w (by simp only [mem_Ioi]; linarith [hw.1])).hasDerivWithinAt
  have hb : ∀ w ∈ Icc (0 : ℝ) 1, ‖psiE1 ε w‖ ≤ psiE1 ε 1 := fun w hw => by
    rw [Real.norm_eq_abs, abs_of_nonneg (psiE1_nonneg hε hw.1)]
    exact psiE1_mono hε (mem_Ici.mpr hw.1) (mem_Ici.mpr zero_le_one) hw.2
  have := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb hz hy
  simpa [Real.norm_eq_abs] using this

theorem psiE_one_pos {ε : ℝ} (hε : 0 < ε) : 0 < psiE ε 1 := by
  have hcont : ContinuousOn (psiE ε) (Icc 0 1) := HasDerivAt.continuousOn fun w hw =>
    (psiE_isC4On hε).d1 w (by simp only [mem_Ioi]; linarith [hw.1])
  have hdiff : ∀ w ∈ Ioo (0 : ℝ) 1, HasDerivAt (psiE ε) (psiE1 ε w) w := fun w hw =>
    (psiE_isC4On hε).d1 w (by simp only [mem_Ioi]; linarith [hw.1])
  obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope (psiE ε) (psiE1 ε) zero_lt_one hcont hdiff
  rw [psiE_zero, sub_zero, sub_zero, div_one] at hceq
  rw [← hceq]
  unfold psiE1
  have : ε ^ (3 / 2 : ℝ) < (c + ε) ^ (3 / 2 : ℝ) :=
    Real.rpow_lt_rpow hε.le (by linarith [hc.1]) (by norm_num)
  linarith

theorem tendsto_psiE_one : Tendsto (fun ε => psiE ε 1) (𝓝[>] 0) (𝓝 1) := by
  have hc : Continuous (fun ε : ℝ => (1 + ε) ^ (5 / 2 : ℝ) - ε ^ (5 / 2 : ℝ) -
      5 / 2 * ε ^ (3 / 2 : ℝ) * 1) := by
    have h1 : Continuous fun ε : ℝ => (1 + ε) ^ (5 / 2 : ℝ) :=
      (Real.continuous_rpow_const (by norm_num)).comp (continuous_const.add continuous_id)
    have h2 : Continuous fun ε : ℝ => ε ^ (5 / 2 : ℝ) := Real.continuous_rpow_const (by norm_num)
    have h3 : Continuous fun ε : ℝ => ε ^ (3 / 2 : ℝ) := Real.continuous_rpow_const (by norm_num)
    exact (h1.sub h2).sub ((continuous_const.mul h3).mul continuous_const)
  have := hc.tendsto 0
  simp only [add_zero, Real.one_rpow, Real.zero_rpow (by norm_num : (5 / 2 : ℝ) ≠ 0),
    Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0), sub_zero, mul_zero, zero_mul] at this
  exact tendsto_nhdsWithin_of_tendsto_nhds this



theorem psi_eps_integrand_le {ε y P Q : ℝ} (hε : 0 < ε) (hy : 0 ≤ y) :
    (-(15 / 16) * (y + ε) ^ (-(3 / 2 : ℝ))) * P ^ 2 +
      4 * ((15 / 8) * (y + ε) ^ (-(1 / 2 : ℝ))) * P * Q +
      2 * ((15 / 4) * (y + ε) ^ (1 / 2 : ℝ)) * Q ^ 2 ≤
    45 / 2 * Real.sqrt (y + ε) * Q ^ 2 := by
  have hz0 : 0 < y + ε := by linarith
  set r := Real.sqrt (y + ε) with hr
  have hr0 : 0 < r := Real.sqrt_pos.mpr hz0
  have hr2 : r ^ 2 = y + ε := Real.sq_sqrt hz0.le
  have e1 : (y + ε) ^ (1 / 2 : ℝ) = r := by rw [hr, Real.sqrt_eq_rpow]
  have e2 : (y + ε) ^ (-(1 / 2 : ℝ)) = r⁻¹ := by rw [Real.rpow_neg hz0.le, e1]
  have e3 : (y + ε) ^ (-(3 / 2 : ℝ)) = r⁻¹ ^ 3 := by
    rw [Real.rpow_neg hz0.le, inv_pow, ← e1, ← Real.rpow_natCast, ← Real.rpow_mul hz0.le]
    norm_num
  rw [e1, e2, e3]
  -- with z = r²: the left side is (15/16) r⁻³ [24 r⁴ Q² - (P - 4 r² Q)²]
  have key : (-(15 / 16) * r⁻¹ ^ 3) * P ^ 2 + 4 * ((15 / 8) * r⁻¹) * P * Q +
      2 * ((15 / 4) * r) * Q ^ 2 = 45 / 2 * r * Q ^ 2 - (15 / 16) * r⁻¹ ^ 3 * (P - 4 * r ^ 2 * Q) ^ 2 := by
    field_simp
    ring
  rw [key]
  have : 0 ≤ (15 / 16) * r⁻¹ ^ 3 * (P - 4 * r ^ 2 * Q) ^ 2 := by positivity
  linarith


/-! ### Generic box conversion -/

include hV hfin

/-- Hypotheses on an integrand `g(u, ∂₁∂₂u)`: measurable and `0 ≤ g(u,q) ≤ K q²` for `u ∈ [0,1]`. -/
structure GoodIntegrand (g : ℝ → ℝ → ℝ) (K : ℝ) : Prop where
  meas : Measurable (Function.uncurry g)
  nonneg : ∀ u ∈ Icc (0:ℝ) 1, ∀ q : ℝ, 0 ≤ g u q
  le : ∀ u ∈ Icc (0:ℝ) 1, ∀ q : ℝ, g u q ≤ K * q ^ 2

/-- `∫ g(u, ∂₁∂₂u) dx`. -/
def Gint (g : ℝ → ℝ → ℝ) (V : Set (ℝ × ℝ)) (s t : ℝ) : ℝ := ∫ x, g (D V 0 0 s t x) (D V 1 1 s t x)

variable {g : ℝ → ℝ → ℝ} {K : ℝ}

omit hfin in
theorem measurable_Gint (hg : GoodIntegrand g K) : Measurable (fun p : ℝ × ℝ => Gint g V p.1 p.2) := by
  unfold Gint
  have h : Measurable (fun q : (ℝ × ℝ) × (ℝ × ℝ) => g (D V 0 0 q.1.1 q.1.2 q.2) (D V 1 1 q.1.1 q.1.2 q.2)) := by
    have hm : Measurable (fun q : (ℝ × ℝ) × (ℝ × ℝ) => (q.1.1, q.1.2, q.2)) :=
      measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)
    exact hg.meas.comp (((measurable_D_st V hV 0 0).comp hm).prodMk ((measurable_D_st V hV 1 1).comp hm))
  exact h.stronglyMeasurable.integral_prod_right'.measurable

theorem integrable_g (hg : GoodIntegrand g K) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    Integrable (fun x => g (D V 0 0 s t x) (D V 1 1 s t x)) := by
  have hu : ∀ x, D V 0 0 s t x ∈ Icc (0:ℝ) 1 := fun x =>
    ⟨D_zero_nonneg hV hfin hs ht x, D_zero_le_one hV hfin hs ht x⟩
  refine ((integrable_D_sq hV hfin hs ht).const_mul K).mono' ?_ (Eventually.of_forall fun x => ?_)
  · have hm : Measurable (fun x : ℝ × ℝ => (D V 0 0 s t x, D V 1 1 s t x)) :=
      (continuous_D hV hfin 0 0 hs ht).measurable.prodMk (continuous_D hV hfin 1 1 hs ht).measurable
    exact (hg.meas.comp hm).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (hg.nonneg _ (hu x) _)]
    exact hg.le _ (hu x) _

theorem Gint_nonneg (hg : GoodIntegrand g K) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) : 0 ≤ Gint g V s t :=
  integral_nonneg fun x => hg.nonneg _ ⟨D_zero_nonneg hV hfin hs ht x, D_zero_le_one hV hfin hs ht x⟩ _

theorem Gint_le (hg : GoodIntegrand g K) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    Gint g V s t ≤ K * Qsq V s t := by
  unfold Gint Qsq
  rw [← integral_const_mul]
  exact integral_mono (integrable_g hV hfin hg hs ht) ((integrable_D_sq hV hfin hs ht).const_mul K)
    fun x => hg.le _ ⟨D_zero_nonneg hV hfin hs ht x, D_zero_le_one hV hfin hs ht x⟩ _

theorem lintegral_g (hg : GoodIntegrand g K) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    ∫⁻ x, ENNReal.ofReal (g (D V 0 0 s t x) (D V 1 1 s t x)) = ENNReal.ofReal (Gint g V s t) :=
  (ofReal_integral_eq_lintegral_ofReal (integrable_g hV hfin hg hs ht) (Eventually.of_forall fun x =>
    hg.nonneg _ ⟨D_zero_nonneg hV hfin hs ht x, D_zero_le_one hV hfin hs ht x⟩ _)).symm

theorem Gint_bound (hg : GoodIntegrand g K) {a b c d : ℝ} (ha : 0 < a) (hab : a ≤ b) (hc : 0 < c) (hcd : c ≤ d) :
    ∃ M : ℝ, ∀ s ∈ Icc a b, ∀ t ∈ Icc c d, Gint g V s t ≤ M := by
  obtain ⟨M, hM⟩ := Qsq_bound hV hfin ha hab hc hcd
  refine ⟨|K| * M, fun s hs t ht => ?_⟩
  have hs0 : 0 < s := ha.trans_le hs.1
  have ht0 : 0 < t := hc.trans_le ht.1
  calc Gint g V s t ≤ K * Qsq V s t := Gint_le hV hfin hg hs0 ht0
    _ ≤ |K| * M := mul_le_mul (le_abs_self K) (hM s hs t ht) (Qsq_nonneg hV hfin s t) (abs_nonneg _)

theorem integrableOn_Gint (hg : GoodIntegrand g K) {a b c d : ℝ} (ha : 0 < a) (_hab : a ≤ b) (hc : 0 < c) (_hcd : c ≤ d)
    {M : ℝ} (hM : ∀ s ∈ Icc a b, ∀ t ∈ Icc c d, Gint g V s t ≤ M) {s : ℝ} (hs : s ∈ Icc a b) :
    IntegrableOn (fun t => Gint g V s t) (Ioc c d) := by
  have hs0 : 0 < s := ha.trans_le hs.1
  refine (integrableOn_const (C := M) (by simp)).mono' ?_ ?_
  · exact ((measurable_Gint hV hg).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (Gint_nonneg hV hfin hg hs0 (hc.trans_le ht.1.le))]
    exact hM s hs t (Ioc_subset_Icc_self ht)

theorem lintegral_inner_g (hg : GoodIntegrand g K) {a b c d : ℝ} (ha : 0 < a) (hab : a ≤ b) (hc : 0 < c) (hcd : c ≤ d)
    {M : ℝ} (hM : ∀ s ∈ Icc a b, ∀ t ∈ Icc c d, Gint g V s t ≤ M) {s : ℝ} (hs : s ∈ Icc a b) :
    ∫⁻ t in Icc c d, ∫⁻ x, ENNReal.ofReal (g (D V 0 0 s t x) (D V 1 1 s t x)) =
      ENNReal.ofReal (∫ t in c..d, Gint g V s t) := by
  have hs0 : 0 < s := ha.trans_le hs.1
  have e : ∀ t ∈ Icc c d, (fun t => ∫⁻ x, ENNReal.ofReal (g (D V 0 0 s t x) (D V 1 1 s t x))) t =
      (fun t => ENNReal.ofReal (Gint g V s t)) t :=
    fun t ht => lintegral_g hV hfin hg hs0 (hc.trans_le ht.1)
  rw [setLIntegral_congr_fun measurableSet_Icc e, intervalIntegral.integral_of_le hcd,
    ← integral_Icc_eq_integral_Ioc]
  exact (ofReal_integral_eq_lintegral_ofReal
    ((integrableOn_Icc_iff_integrableOn_Ioc' (by simp)).mpr (integrableOn_Gint hV hfin hg ha hab hc hcd hM hs))
    ((ae_restrict_mem measurableSet_Icc).mono fun t ht => Gint_nonneg hV hfin hg hs0 (hc.trans_le ht.1))).symm

theorem integrableOn_inner_g (hg : GoodIntegrand g K) {a b c d : ℝ} (ha : 0 < a) (hab : a ≤ b) (hc : 0 < c) (hcd : c ≤ d)
    {M : ℝ} (hM : ∀ s ∈ Icc a b, ∀ t ∈ Icc c d, Gint g V s t ≤ M) :
    IntegrableOn (fun s => ∫ t in c..d, Gint g V s t) (Icc a b) := by
  refine (integrableOn_const (C := M * (d - c)) (by simp)).mono' ?_ ?_
  · have h := ((measurable_Gint hV hg).stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Ioc c d))).measurable
    have e : (fun s => ∫ t in c..d, Gint g V s t) = fun s => ∫ t in Ioc c d, Gint g V s t :=
      funext fun s => intervalIntegral.integral_of_le hcd
    rw [e]
    exact h.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have hs0 : 0 < s := ha.trans_le hs.1
    have hnn : ∀ t ∈ uIcc c d, 0 ≤ Gint g V s t := fun t ht =>
      Gint_nonneg hV hfin hg hs0 (hc.trans_le ((uIcc_of_le hcd ▸ ht).1))
    rw [Real.norm_eq_abs, abs_of_nonneg (intervalIntegral.integral_nonneg hcd fun t ht =>
      hnn t (uIcc_of_le hcd ▸ ht))]
    calc ∫ t in c..d, Gint g V s t ≤ ∫ t in c..d, M :=
          intervalIntegral.integral_mono_on hcd
            ((intervalIntegrable_iff_integrableOn_Ioc_of_le hcd).mpr
              (integrableOn_Gint hV hfin hg ha hab hc hcd hM hs)) (by simp)
            fun t ht => hM s hs t ht
      _ = M * (d - c) := by simp [mul_comm]

set_option maxHeartbeats 800000 in
/-- The lintegral of `g(u, ∂₁∂₂u)` over a box equals the real iterated integral. -/
theorem lintegral_box_g (hg : GoodIntegrand g K) {a b c d : ℝ} (ha : 0 < a) (hab : a ≤ b) (hc : 0 < c) (hcd : c ≤ d) :
    ∫⁻ p in box a b c d, ENNReal.ofReal (g (D V 0 0 p.1 p.2.1 p.2.2) (D V 1 1 p.1 p.2.1 p.2.2)) =
      ENNReal.ofReal (∫ s in a..b, ∫ t in c..d, Gint g V s t) := by
  have hmeas : Measurable (fun p : ℝ × ℝ × (ℝ × ℝ) =>
      ENNReal.ofReal (g (D V 0 0 p.1 p.2.1 p.2.2) (D V 1 1 p.1 p.2.1 p.2.2))) :=
    ENNReal.measurable_ofReal.comp (hg.meas.comp ((measurable_D_st V hV 0 0).prodMk (measurable_D_st V hV 1 1)))
  have hm : AEMeasurable (fun p : ℝ × ℝ × (ℝ × ℝ) =>
      ENNReal.ofReal (g (D V 0 0 p.1 p.2.1 p.2.2) (D V 1 1 p.1 p.2.1 p.2.2)))
      ((volume.restrict (Icc a b)).prod ((volume.restrict (Icc c d)).prod volume)) :=
    hmeas.aemeasurable
  rw [volume_restrict_box, lintegral_prod _ hm]
  show ∫⁻ s in Icc a b, ∫⁻ q : ℝ × (ℝ × ℝ), ENNReal.ofReal (g (D V 0 0 s q.1 q.2) (D V 1 1 s q.1 q.2))
    ∂((volume.restrict (Icc c d)).prod volume) = _
  obtain ⟨M, hM⟩ := Gint_bound hV hfin hg ha hab hc hcd
  have h2 : ∀ s ∈ Icc a b, (fun s => ∫⁻ q : ℝ × (ℝ × ℝ), ENNReal.ofReal (g (D V 0 0 s q.1 q.2) (D V 1 1 s q.1 q.2))
      ∂((volume.restrict (Icc c d)).prod volume)) s =
      (fun s => ENNReal.ofReal (∫ t in c..d, Gint g V s t)) s := by
    intro s hs
    have hm2' : AEMeasurable (fun q : ℝ × (ℝ × ℝ) => ENNReal.ofReal (g (D V 0 0 s q.1 q.2) (D V 1 1 s q.1 q.2)))
        ((volume.restrict (Icc c d)).prod volume) := (hmeas.comp measurable_prodMk_left).aemeasurable
    show ∫⁻ q : ℝ × (ℝ × ℝ), ENNReal.ofReal (g (D V 0 0 s q.1 q.2) (D V 1 1 s q.1 q.2))
      ∂((volume.restrict (Icc c d)).prod volume) = _
    rw [lintegral_prod _ hm2']
    show ∫⁻ t in Icc c d, ∫⁻ x, ENNReal.ofReal (g (D V 0 0 s t x) (D V 1 1 s t x)) = _
    exact lintegral_inner_g hV hfin hg ha hab hc hcd hM hs
  rw [setLIntegral_congr_fun measurableSet_Icc h2, intervalIntegral.integral_of_le hab,
    ← integral_Icc_eq_integral_Ioc]
  exact (ofReal_integral_eq_lintegral_ofReal (integrableOn_inner_g hV hfin hg ha hab hc hcd hM)
    ((ae_restrict_mem measurableSet_Icc).mono fun s hs => intervalIntegral.integral_nonneg hcd fun t ht =>
      Gint_nonneg hV hfin hg (ha.trans_le hs.1) (hc.trans_le ht.1))).symm


/-! ### The integrands for Theorem 6.3 -/

omit hV hfin in
theorem good_sq : GoodIntegrand (fun _ q : ℝ => q ^ 2) 1 where
  meas := show Measurable (fun p : ℝ × ℝ => p.2 ^ 2) from measurable_snd.pow_const 2
  nonneg := fun _ _ q => sq_nonneg q
  le := fun _ _ q => by simp

omit hV hfin in
theorem good_sqrt {ε : ℝ} (_hε : 0 ≤ ε) :
    GoodIntegrand (fun u q : ℝ => Real.sqrt (u + ε) * q ^ 2) (Real.sqrt (1 + ε)) where
  meas := show Measurable (fun p : ℝ × ℝ => Real.sqrt (p.1 + ε) * p.2 ^ 2) from
    (measurable_fst.add_const ε).sqrt.mul (measurable_snd.pow_const 2)
  nonneg := fun _ _ q => mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg q)
  le := fun u hu q => mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith [hu.2])) (sq_nonneg q)

omit hV hfin in
theorem good_sqrt0 : GoodIntegrand (fun u q : ℝ => Real.sqrt u * q ^ 2) 1 := by
  have h := good_sqrt (le_refl (0:ℝ))
  simpa using h

omit hV hfin in
/-- Bounds for `Ψ_ε^{(k)}` on `[0, 1]`. -/
theorem psiE2_abs_le {ε u : ℝ} (_hε : 0 < ε) (hu : u ∈ Icc (0:ℝ) 1) :
    |psiE2 ε u| ≤ 15 / 4 * (1 + ε) ^ (1 / 2 : ℝ) := by
  unfold psiE2
  rw [abs_of_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith [hu.1]) _))]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith [hu.1]) (by linarith [hu.2]) (by norm_num))
    (by norm_num)

omit hV hfin in
theorem psiE3_abs_le {ε u : ℝ} (hε : 0 < ε) (hu : u ∈ Icc (0:ℝ) 1) :
    |psiE3 ε u| ≤ 15 / 8 * ε ^ (-(1 / 2 : ℝ)) := by
  unfold psiE3
  rw [abs_of_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith [hu.1]) _))]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hε (by linarith [hu.1]) (by norm_num))
    (by norm_num)

omit hV hfin in
theorem psiE4_abs_le {ε u : ℝ} (hε : 0 < ε) (hu : u ∈ Icc (0:ℝ) 1) :
    |psiE4 ε u| ≤ 15 / 16 * ε ^ (-(3 / 2 : ℝ)) := by
  unfold psiE4
  rw [abs_of_nonpos (by
    have : (0:ℝ) ≤ (u + ε) ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg (by linarith [hu.1]) _
    nlinarith), neg_mul, neg_neg]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hε (by linarith [hu.1]) (by norm_num))
    (by norm_num)

/-- The pointwise bound of Lemma 6.9, integrated: `∂_s∂_tΦ_ε ≤ (45/2) ∫ √(u+ε) (∂₁∂₂u)²`. -/
theorem PhiST_le {ε : ℝ} (hε : 0 < ε) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    PhiST (psiE2 ε) (psiE3 ε) (psiE4 ε) V s t ≤
      45 / 2 * Gint (fun u q => Real.sqrt (u + ε) * q ^ 2) V s t := by
  unfold PhiST Gint
  rw [← integral_const_mul]
  by_cases hint : Integrable (mixedIntegrand (psiE2 ε) (psiE3 ε) (psiE4 ε) V s t)
  · refine integral_mono hint ((integrable_g hV hfin (good_sqrt hε.le) hs ht).const_mul _) fun x => ?_
    unfold mixedIntegrand psiE2 psiE3 psiE4
    exact (psi_eps_integrand_le hε (D_zero_nonneg hV hfin hs ht x)).trans_eq (mul_assoc _ _ _)
  · rw [integral_undef hint]
    exact integral_nonneg fun x => mul_nonneg (by norm_num) (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _))

omit hV hfin in
/-- An interval integral inequality that needs integrability only of the larger function. -/
theorem intervalIntegral_le_of_le {f g : ℝ → ℝ} {c d : ℝ} (hcd : c ≤ d) (hg : IntervalIntegrable g volume c d)
    (hg0 : ∀ t ∈ Icc c d, 0 ≤ g t) (hfg : ∀ t ∈ Icc c d, f t ≤ g t) :
    ∫ t in c..d, f t ≤ ∫ t in c..d, g t := by
  by_cases hf : IntervalIntegrable f volume c d
  · exact intervalIntegral.integral_mono_on hcd hf hg hfg
  · rw [intervalIntegral.integral_undef hf]
    exact intervalIntegral.integral_nonneg hcd hg0

theorem Phi_eps_nonneg {ε : ℝ} (hε : 0 < ε) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    0 ≤ Phi (psiE ε) V s t :=
  integral_nonneg fun x => psiE_nonneg hε (D_zero_nonneg hV hfin hs ht x)

omit hV hfin in
theorem psiE_contOn {ε : ℝ} (hε : 0 < ε) : ContinuousOn (psiE ε) (Icc 0 1) :=
  HasDerivAt.continuousOn fun y hy => (psiE_isC4On hε).d1 y (by simp only [mem_Ioi]; linarith [hy.1])

/-- `Γ_ε = ∫∫∫ √(u+ε) (∂₁∂₂u)²` is finite. -/
theorem Gamma_lt_top {ε : ℝ} (hε : 0 ≤ ε) :
    ∫⁻ p in S, ENNReal.ofReal (Real.sqrt (D V 0 0 p.1 p.2.1 p.2.2 + ε) * D V 1 1 p.1 p.2.1 p.2.2 ^ 2) < ∞ := by
  calc ∫⁻ p in S, ENNReal.ofReal (Real.sqrt (D V 0 0 p.1 p.2.1 p.2.2 + ε) * D V 1 1 p.1 p.2.1 p.2.2 ^ 2)
      ≤ ∫⁻ p in S, ENNReal.ofReal (Real.sqrt (1 + ε)) * ENNReal.ofReal (D V 1 1 p.1 p.2.1 p.2.2 ^ 2) := by
        refine setLIntegral_mono' measurableSet_S fun p hp => ?_
        obtain ⟨hs, ht, -⟩ := hp
        rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
        exact ENNReal.ofReal_le_ofReal ((good_sqrt hε).le _
          ⟨D_zero_nonneg hV hfin hs ht _, D_zero_le_one hV hfin hs ht _⟩ _)
    _ = ENNReal.ofReal (Real.sqrt (1 + ε)) * (volume V / 4) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_S_sq hV hfin]
    _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.div_lt_top hfin (by norm_num))

/-- The master inequality for fixed `ε`: `Ψ_ε(1) |V| ≤ (45/2) Γ_ε`. -/
theorem sqrt_bound_eps {ε : ℝ} (hε : 0 < ε) :
    ENNReal.ofReal (psiE ε 1 * (volume V).toReal) ≤ ENNReal.ofReal (45 / 2) *
      ∫⁻ p in S, ENNReal.ofReal (Real.sqrt (D V 0 0 p.1 p.2.1 p.2.2 + ε) * D V 1 1 p.1 p.2.1 p.2.2 ^ 2) := by
  set Γ := ∫⁻ p in S, ENNReal.ofReal (Real.sqrt (D V 0 0 p.1 p.2.1 p.2.2 + ε) * D V 1 1 p.1 p.2.1 p.2.2 ^ 2)
    with hΓ
  have hΓfin : Γ ≠ ∞ := (Gamma_lt_top hV hfin hε.le).ne
  have hG := good_sqrt hε.le
  set g : ℝ → ℝ → ℝ := fun u q => Real.sqrt (u + ε) * q ^ 2 with hg
  -- Step 1: `Φ_ε(a, c) ≤ (45/2) Γ.toReal` for all `a, c > 0`.
  have step1 : ∀ a c : ℝ, 0 < a → 0 < c → Phi (psiE ε) V a c ≤ 45 / 2 * Γ.toReal := by
    intro a c ha hc
    have key : ∀ n : ℕ, Phi (psiE ε) V a c ≤
        45 / 2 * Γ.toReal + Phi (psiE ε) V a (c + n) + Phi (psiE ε) V (a + n) c := by
      intro n
      have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
      have hab : a ≤ a + n := by linarith
      have hcd : c ≤ c + n := by linarith
      have hbox := Phi_box hV hfin (psiE_isC4On hε) (psiE_zero ε) ha hab hc hcd
      obtain ⟨M, hM⟩ := Gint_bound hV hfin hG ha hab hc hcd
      -- the double integral of `PhiST` is at most `(45/2)` times that of `Gint`
      have hle : ∫ s in a..(a + n), ∫ t in c..(c + n), PhiST (psiE2 ε) (psiE3 ε) (psiE4 ε) V s t ≤
          ∫ s in a..(a + n), ∫ t in c..(c + n), 45 / 2 * Gint g V s t := by
        refine intervalIntegral_le_of_le hab ?_ ?_ ?_
        · have hi : IntervalIntegrable (fun s => ∫ t in c..(c + n), Gint g V s t) volume a (a + n) :=
            (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
              ((integrableOn_inner_g hV hfin hG ha hab hc hcd hM).mono_set Ioc_subset_Icc_self)
          have e : (fun s => ∫ t in c..(c + n), 45 / 2 * Gint g V s t) =
              fun s => 45 / 2 * ∫ t in c..(c + n), Gint g V s t :=
            funext fun s => intervalIntegral.integral_const_mul _ _
          rw [e]
          exact hi.const_mul _
        · intro s hs
          exact intervalIntegral.integral_nonneg hcd fun t ht => mul_nonneg (by norm_num)
            (Gint_nonneg hV hfin hG (ha.trans_le hs.1) (hc.trans_le ht.1))
        · intro s hs
          refine intervalIntegral_le_of_le hcd ?_ ?_ ?_
          · exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hcd).mpr
              (integrableOn_Gint hV hfin hG ha hab hc hcd hM hs)).const_mul _
          · intro t ht
            exact mul_nonneg (by norm_num) (Gint_nonneg hV hfin hG (ha.trans_le hs.1) (hc.trans_le ht.1))
          · intro t ht
            exact PhiST_le hV hfin hε (ha.trans_le hs.1) (hc.trans_le ht.1)
      have hGint : ∫ s in a..(a + n), ∫ t in c..(c + n), Gint g V s t ≤ Γ.toReal := by
        have h1 := lintegral_box_g hV hfin hG ha hab hc hcd
        have h2 : ∫⁻ p in box a (a + n) c (c + n), ENNReal.ofReal (g (D V 0 0 p.1 p.2.1 p.2.2) (D V 1 1 p.1 p.2.1 p.2.2)) ≤ Γ := by
          refine lintegral_mono_set ?_
          rintro ⟨s, t, x⟩ ⟨hs, ht, -⟩
          exact ⟨ha.trans_le hs.1, hc.trans_le ht.1, mem_univ _⟩
        rw [h1] at h2
        exact (ENNReal.ofReal_le_iff_le_toReal hΓfin).mp h2
      have hnn : 0 ≤ Phi (psiE ε) V (a + n) (c + n) := Phi_eps_nonneg hV hfin hε (by linarith) (by linarith)
      have e : ∫ s in a..(a + n), ∫ t in c..(c + n), 45 / 2 * Gint g V s t =
          45 / 2 * ∫ s in a..(a + n), ∫ t in c..(c + n), Gint g V s t := by
        simp_rw [intervalIntegral.integral_const_mul]
      rw [e] at hle
      linarith
    have t1 : Tendsto (fun n : ℕ => Phi (psiE ε) V a (c + n)) atTop (𝓝 0) :=
      (tendsto_Phi_atTop_t (Ψ := psiE ε) hV hfin (fun y hy => psiE_nonneg hε hy.1)
        (fun M hM y hy => psiE_le_linear hε hM.1 hy) (tendsto_psiE_div hε) (psiE_contOn hε) ha).comp
        (tendsto_atTop_add_const_left _ c tendsto_natCast_atTop_atTop)
    have t2 : Tendsto (fun n : ℕ => Phi (psiE ε) V (a + n) c) atTop (𝓝 0) :=
      (tendsto_Phi_atTop_s (Ψ := psiE ε) hV hfin (fun y hy => psiE_nonneg hε hy.1)
        (fun M hM y hy => psiE_le_linear hε hM.1 hy) (tendsto_psiE_div hε) (psiE_contOn hε) hc).comp
        (tendsto_atTop_add_const_left _ a tendsto_natCast_atTop_atTop)
    have hlim : Tendsto (fun n : ℕ => 45 / 2 * Γ.toReal + Phi (psiE ε) V a (c + n) + Phi (psiE ε) V (a + n) c)
        atTop (𝓝 (45 / 2 * Γ.toReal + 0 + 0)) := (tendsto_const_nhds.add t1).add t2
    rw [add_zero, add_zero] at hlim
    exact ge_of_tendsto' hlim key
  -- Step 2: `a, c → 0`.
  have hL := psiE_lipschitz hε
  have h := (tendsto_Phi_zero (Ψ := psiE ε) hV hfin hL (psiE_zero ε)).comp tendsto_inv_succ_prod
  have hle : psiE ε 1 * (volume V).toReal ≤ 45 / 2 * Γ.toReal :=
    le_of_tendsto' h fun n => step1 _ _ (by positivity) (by positivity)
  calc ENNReal.ofReal (psiE ε 1 * (volume V).toReal) ≤ ENNReal.ofReal (45 / 2 * Γ.toReal) :=
        ENNReal.ofReal_le_ofReal hle
    _ = ENNReal.ofReal (45 / 2) * Γ := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_toReal hΓfin]

/-- Theorem 6.3, (6.4). -/
theorem sqrt_energy_bound :
    ENNReal.ofReal (2 / 45) * volume V ≤
      ∫⁻ s in Ioi 0, ∫⁻ t in Ioi 0, ∫⁻ x,
        ENNReal.ofReal (Real.sqrt (D V 0 0 s t x) * D V 1 1 s t x ^ 2) := by
  rw [triple_D V hV (fun u q => Real.sqrt u * q ^ 2)
    (show Measurable (fun p : ℝ × ℝ => Real.sqrt p.1 * p.2 ^ 2) from
      measurable_fst.sqrt.mul (measurable_snd.pow_const 2))]
  set Γ0 := ∫⁻ p in S, ENNReal.ofReal (Real.sqrt (D V 0 0 p.1 p.2.1 p.2.2) * D V 1 1 p.1 p.2.1 p.2.2 ^ 2) with hΓ0
  set ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hε
  have hεpos : ∀ n, 0 < ε n := fun n => by simp only [hε]; positivity
  have hεle : ∀ n, ε n ≤ 1 := fun n => by
    simp only [hε]
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  have hε0 : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  -- the left side converges to `|V|`
  have hL : Tendsto (fun n => ENNReal.ofReal (psiE (ε n) 1 * (volume V).toReal)) atTop (𝓝 (volume V)) := by
    have h1 : Tendsto (fun n => psiE (ε n) 1) atTop (𝓝 1) :=
      tendsto_psiE_one.comp (tendsto_nhdsWithin_iff.mpr ⟨hε0, Eventually.of_forall fun n => hεpos n⟩)
    have h2 := ENNReal.tendsto_ofReal (h1.mul_const (volume V).toReal)
    rwa [one_mul, ENNReal.ofReal_toReal hfin] at h2
  -- the right side converges to `(45/2) Γ₀` by dominated convergence
  have hR : Tendsto (fun n => ENNReal.ofReal (45 / 2) * ∫⁻ p in S,
      ENNReal.ofReal (Real.sqrt (D V 0 0 p.1 p.2.1 p.2.2 + ε n) * D V 1 1 p.1 p.2.1 p.2.2 ^ 2)) atTop
      (𝓝 (ENNReal.ofReal (45 / 2) * Γ0)) := by
    refine ENNReal.Tendsto.const_mul ?_ (Or.inr ENNReal.ofReal_ne_top)
    refine tendsto_lintegral_of_dominated_convergence
      (fun p : ℝ × ℝ × (ℝ × ℝ) => ENNReal.ofReal (Real.sqrt 2) * ENNReal.ofReal (D V 1 1 p.1 p.2.1 p.2.2 ^ 2))
      ?_ ?_ ?_ ?_
    · intro n
      exact ENNReal.measurable_ofReal.comp (((measurable_D_st V hV 0 0).add_const _).sqrt.mul
        ((measurable_D_st V hV 1 1).pow_const 2))
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_S] with p hp
      obtain ⟨hs, ht, -⟩ := hp
      rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) (sq_nonneg _))
      linarith [D_zero_le_one hV hfin hs ht p.2.2, hεle n]
    · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_S_sq hV hfin]
      exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.div_lt_top hfin (by norm_num))).ne
    · refine Eventually.of_forall fun p => ?_
      refine ENNReal.tendsto_ofReal (Tendsto.mul_const _ ?_)
      have : Tendsto (fun n => D V 0 0 p.1 p.2.1 p.2.2 + ε n) atTop (𝓝 (D V 0 0 p.1 p.2.1 p.2.2 + 0)) :=
        tendsto_const_nhds.add hε0
      rw [add_zero] at this
      exact (Real.continuous_sqrt.tendsto _).comp this
  have hineq : ∀ n, ENNReal.ofReal (psiE (ε n) 1 * (volume V).toReal) ≤ ENNReal.ofReal (45 / 2) *
      ∫⁻ p in S, ENNReal.ofReal (Real.sqrt (D V 0 0 p.1 p.2.1 p.2.2 + ε n) * D V 1 1 p.1 p.2.1 p.2.2 ^ 2) :=
    fun n => sqrt_bound_eps hV hfin (hεpos n)
  have hV45 : volume V ≤ ENNReal.ofReal (45 / 2) * Γ0 := le_of_tendsto_of_tendsto' hL hR hineq
  calc ENNReal.ofReal (2 / 45) * volume V ≤ ENNReal.ofReal (2 / 45) * (ENNReal.ofReal (45 / 2) * Γ0) :=
        mul_le_mul_of_nonneg_left hV45 zero_le
    _ = Γ0 := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
        norm_num

/-- Theorem 6.3, (6.5). -/
theorem lower_bound : ENNReal.ofReal (64 / 2025) * volume V ≤ ∫⁻ x in V, areaFunSq V x :=
  lower_bound_of_sqrt hV hfin (sqrt_energy_bound hV hfin)

end Heat
end SFBelow
