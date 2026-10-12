import SFBelow.Wavelet.Kernel
import SFBelow.Wavelet.Projection
import SFBelow.Wavelet.Cubic

/-!
# Large coefficients and the lower bound (paper, Lemma 4.12 and Theorem 4.2)

The master inequality is proved with finite truncations of the small-coefficient part,
which avoids passing the cubic estimate to an `L³` limit.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

noncomputable section

namespace SFBelow

/-- Change of variables `∫ g((x - c)/s) dx = sⁿ ∫ g`. -/
theorem integral_comp_affine {n : ℕ} (g : (Fin n → ℝ) → ℝ) (c : Fin n → ℝ) {s : ℝ} (hs : 0 < s) :
    ∫ x, g (s⁻¹ • (x - c)) = s ^ n * ∫ z, g z := by
  rw [integral_sub_right_eq_self (fun x => g (s⁻¹ • x)) c, Measure.integral_comp_inv_smul,
    Module.finrank_fin_fun, abs_of_pos (pow_pos hs n), smul_eq_mul]

/-- Cauchy–Schwarz on a set of finite measure. -/
theorem sq_setIntegral_abs_le {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : MemLp f 2)
    {A : Set (Fin n → ℝ)} (hAf : volume A ≠ ∞) :
    (∫ x in A, |f x|) ^ 2 ≤ volume.real A * ∫ x in A, f x ^ 2 := by
  have : IsFiniteMeasure (volume.restrict A) := isFiniteMeasure_restrict.mpr hAf
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume.restrict A)
    Real.HolderConjugate.two_two (f := fun _ => (1 : ℝ)) (g := fun x => |f x|)
    (Eventually.of_forall fun _ => zero_le_one) (Eventually.of_forall fun x => abs_nonneg _)
    (by rw [ENNReal.ofReal_ofNat]; exact memLp_const 1)
    (by rw [ENNReal.ofReal_ofNat]; exact hf.restrict A |>.abs)
  simp only [one_mul, integral_const, smul_eq_mul, Real.rpow_two, one_pow, mul_one,
    sq_abs, measureReal_restrict_apply_univ] at h
  have h0 : 0 ≤ ∫ x in A, |f x| := integral_nonneg fun _ => abs_nonneg _
  have ha : 0 ≤ volume.real A := measureReal_nonneg
  have hb : 0 ≤ ∫ x in A, f x ^ 2 := integral_nonneg fun _ => sq_nonneg _
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at h
  calc (∫ x in A, |f x|) ^ 2 ≤ (Real.sqrt (volume.real A) * Real.sqrt (∫ x in A, f x ^ 2)) ^ 2 :=
        pow_le_pow_left₀ h0 h 2
    _ = volume.real A * ∫ x in A, f x ^ 2 := by
        rw [mul_pow, Real.sq_sqrt ha, Real.sq_sqrt hb]

namespace WaveletSystem

variable {n : ℕ} {Λ : Type*} [Fintype Λ] (W : WaveletSystem n Λ)

theorem integrable_ψ (j : Λ) : Integrable (W.ψ j) := by
  rw [← memLp_one_iff_integrable]
  refine memLp_of_decay (W.continuous_ψ j).aestronglyMeasurable (fun r _ => ?_) 1
  obtain ⟨C, _, hC⟩ := W.decay_uniform r
  exact ⟨C, hC j⟩

/-- Tails of the generators: `∫_{‖z‖ > D/√δ} |ψ| ≤ δ/2`. -/
theorem tail_bound : ∃ D : ℝ, 1 ≤ D ∧ ∀ δ : ℝ, 0 < δ → ∀ j,
    ∫ z in {z : Fin n → ℝ | D / Real.sqrt δ < ‖z‖}, |W.ψ j z| ≤ δ / 2 := by
  obtain ⟨C₀, hC₀0, hC₀⟩ := W.decay_uniform ((n : ℝ) + 3)
  obtain ⟨Ct, hCt⟩ := tail_integral_le (n := n) (N := (n : ℝ) + 3) (by linarith)
  set Ct' := max Ct 0
  set D := max 1 (Real.sqrt (2 * C₀ * Ct'))
  have hD1 : 1 ≤ D := le_max_left _ _
  have hD2 : 2 * C₀ * Ct' ≤ D ^ 2 := by
    have h1 := le_max_right 1 (Real.sqrt (2 * C₀ * Ct'))
    have h2 := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * C₀ * Ct')
    nlinarith [Real.sqrt_nonneg (2 * C₀ * Ct')]
  refine ⟨D, hD1, fun δ hδ j => ?_⟩
  set R := D / Real.sqrt δ
  have hsq : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ
  have hR : 0 < R := div_pos (by linarith) hsq
  have hS : MeasurableSet {z : Fin n → ℝ | R < ‖z‖} := measurableSet_lt measurable_const measurable_norm
  have h1 : ∫ z in {z | R < ‖z‖}, |W.ψ j z| ≤
      ∫ z in {z | R < ‖z‖}, C₀ * (1 + ‖z‖) ^ (-((n : ℝ) + 3)) :=
    setIntegral_mono_on (W.integrable_ψ j).abs.integrableOn
      ((integrable_one_add_norm (by rw [Module.finrank_fin_fun]; linarith)).const_mul C₀).integrableOn
      hS (fun z _ => hC₀ j z)
  rw [integral_const_mul] at h1
  have h2 := hCt R hR.le
  have h3 : (1 + R) ^ (-(((n : ℝ) + 3) - n - 1)) ≤ δ / D ^ 2 := by
    rw [show ((n : ℝ) + 3) - n - 1 = 2 by ring, Real.rpow_neg (by positivity), Real.rpow_two]
    have hR2 : R ^ 2 = D ^ 2 / δ := by
      simp only [R]
      rw [div_pow, Real.sq_sqrt hδ.le]
    calc ((1 + R) ^ 2)⁻¹ ≤ (R ^ 2)⁻¹ :=
          inv_anti₀ (by positivity) (pow_le_pow_left₀ hR.le (by linarith) 2)
      _ = δ / D ^ 2 := by rw [hR2, inv_div]
  have hint0 : 0 ≤ ∫ z in {z : Fin n → ℝ | R < ‖z‖}, (1 + ‖z‖) ^ (-((n : ℝ) + 3)) :=
    integral_nonneg fun z => by positivity
  calc ∫ z in {z | R < ‖z‖}, |W.ψ j z|
      ≤ C₀ * ∫ z in {z | R < ‖z‖}, (1 + ‖z‖) ^ (-((n : ℝ) + 3)) := h1
    _ ≤ C₀ * (Ct' * (δ / D ^ 2)) := by
        refine mul_le_mul_of_nonneg_left (h2.trans ?_) hC₀0
        exact mul_le_mul (le_max_left _ _) h3 (by positivity) (le_max_right _ _)
    _ ≤ δ / 2 := by
        rw [show C₀ * (Ct' * (δ / D ^ 2)) = (2 * C₀ * Ct') * δ / (2 * D ^ 2) by
          field_simp]
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [mul_le_mul_of_nonneg_right hD2 hδ.le]

/-- The tail of `|w_I|` outside `closedBall c_I (R ℓ(I))`. -/
theorem setIntegral_abs_w_tail (I : DyadicCube n × Λ) {R : ℝ} :
    ∫ x in {x : Fin n → ℝ | R * I.1.side < ‖x - I.1.center‖}, |W.w I x| =
      Real.sqrt (I.1.side ^ n) * ∫ z in {z : Fin n → ℝ | R < ‖z‖}, |W.ψ I.2 z| := by
  have hs := I.1.side_pos
  have hS : MeasurableSet {x : Fin n → ℝ | R * I.1.side < ‖x - I.1.center‖} :=
    measurableSet_lt measurable_const (measurable_id.sub measurable_const).norm
  have hT : MeasurableSet {z : Fin n → ℝ | R < ‖z‖} := measurableSet_lt measurable_const measurable_norm
  rw [← integral_indicator hS]
  have hpt : ∀ x, {x : Fin n → ℝ | R * I.1.side < ‖x - I.1.center‖}.indicator (fun x => |W.w I x|) x
      = {z : Fin n → ℝ | R < ‖z‖}.indicator
          (fun z => (Real.sqrt (I.1.side ^ n))⁻¹ * |W.ψ I.2 z|) (I.1.side⁻¹ • (x - I.1.center)) := by
    intro x
    have hiff : R * I.1.side < ‖x - I.1.center‖ ↔ R < ‖I.1.side⁻¹ • (x - I.1.center)‖ := by
      rw [norm_smul_sub, lt_div_iff₀ hs]
    by_cases hx : R * I.1.side < ‖x - I.1.center‖
    · rw [Set.indicator_of_mem (show x ∈ {x : Fin n → ℝ | R * I.1.side < ‖x - I.1.center‖} from hx),
        Set.indicator_of_mem (show I.1.side⁻¹ • (x - I.1.center) ∈ {z : Fin n → ℝ | R < ‖z‖} from
          hiff.mp hx), w, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    · rw [Set.indicator_of_notMem (show x ∉ {x : Fin n → ℝ | R * I.1.side < ‖x - I.1.center‖} from hx),
        Set.indicator_of_notMem (show I.1.side⁻¹ • (x - I.1.center) ∉ {z : Fin n → ℝ | R < ‖z‖} from
          fun h => hx (hiff.mpr h))]
  simp_rw [hpt]
  rw [integral_comp_affine _ _ hs, integral_indicator hT, integral_const_mul, ← mul_assoc,
    ← div_eq_mul_inv, Real.div_sqrt]

/-- A large coefficient forces `∫_V w_I²` to be large. -/
theorem large_lower {D : ℝ} (hD : 1 ≤ D)
    (htail : ∀ δ : ℝ, 0 < δ → ∀ j,
      ∫ z in {z : Fin n → ℝ | D / Real.sqrt δ < ‖z‖}, |W.ψ j z| ≤ δ / 2)
    {δ : ℝ} (hδ : 0 < δ) {V : Set (Fin n → ℝ)} (hV : MeasurableSet V) (_hfin : volume V ≠ ∞)
    {I : DyadicCube n × Λ} (hI : δ * Real.sqrt (I.1.side ^ n) ≤ |W.coeff (V.indicator 1) I|) :
    δ ^ 2 * Real.sqrt δ ^ n / (4 * (2 * D) ^ n) ≤ ∫ x in V, W.w I x ^ 2 := by
  have hs := I.1.side_pos
  set s := I.1.side
  set c := I.1.center
  set R := D / Real.sqrt δ
  have hsqd : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ
  have hR : 0 < R := div_pos (by linarith) hsqd
  set E := Metric.closedBall c (R * s)
  have hEm : MeasurableSet E := Metric.isClosed_closedBall.measurableSet
  have hEvol : volume.real E = (2 * (R * s)) ^ n := by
    rw [measureReal_def, Real.volume_pi_closedBall _ (by positivity), Fintype.card_fin,
      ENNReal.toReal_ofReal (by positivity)]
  have hEf : volume E ≠ ∞ := measure_closedBall_lt_top.ne
  have hwint : Integrable fun x => |W.w I x| := (W.memLp_w I 1 |> memLp_one_iff_integrable.mp).abs
  -- the coefficient is an integral over `V`
  have hcoeff : W.coeff (V.indicator 1) I = ∫ x in V, W.w I x := by
    rw [coeff, ← integral_indicator hV]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ V <;> simp [hx]
  -- the tail outside `E`
  have htailI : ∫ x in {x : Fin n → ℝ | R * s < ‖x - c‖}, |W.w I x| ≤ Real.sqrt (s ^ n) * (δ / 2) := by
    rw [W.setIntegral_abs_w_tail I]
    exact mul_le_mul_of_nonneg_left (htail δ hδ I.2) (Real.sqrt_nonneg _)
  have hsplit : ∫ x in V, |W.w I x| ≤
      (∫ x in V ∩ E, |W.w I x|) + ∫ x in {x : Fin n → ℝ | R * s < ‖x - c‖}, |W.w I x| := by
    rw [← integral_inter_add_sdiff hEm hwint.integrableOn]
    refine add_le_add le_rfl (setIntegral_mono_set hwint.integrableOn
      (Eventually.of_forall fun x => abs_nonneg _) (Eventually.of_forall fun x hx => ?_))
    have hx' : x ∉ E := hx.2
    simp only [E, Metric.mem_closedBall, dist_eq_norm, not_le] at hx'
    exact hx'
  have hmain : δ * Real.sqrt (s ^ n) / 2 ≤ ∫ x in V ∩ E, |W.w I x| := by
    have h1 : |W.coeff (V.indicator 1) I| ≤ ∫ x in V, |W.w I x| := by
      rw [hcoeff]
      exact abs_integral_le_integral_abs
    linarith
  -- Cauchy–Schwarz on `V ∩ E`
  have hCS := sq_setIntegral_abs_le (W.memLp_w I 2) (A := V ∩ E)
    (ne_top_of_le_ne_top hEf (measure_mono inter_subset_right))
  have hvol : volume.real (V ∩ E) ≤ (2 * (R * s)) ^ n := by
    rw [← hEvol]
    exact measureReal_mono inter_subset_right hEf
  have hw2 : ∫ x in V ∩ E, W.w I x ^ 2 ≤ ∫ x in V, W.w I x ^ 2 :=
    setIntegral_mono_set (W.memLp_w I 2).integrable_sq.integrableOn
      (Eventually.of_forall fun x => sq_nonneg _) (Eventually.of_forall inter_subset_left)
  have hw2nn : 0 ≤ ∫ x in V ∩ E, W.w I x ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hchain : (δ * Real.sqrt (s ^ n) / 2) ^ 2 ≤ (2 * (R * s)) ^ n * ∫ x in V, W.w I x ^ 2 := by
    calc (δ * Real.sqrt (s ^ n) / 2) ^ 2 ≤ (∫ x in V ∩ E, |W.w I x|) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hmain 2
      _ ≤ volume.real (V ∩ E) * ∫ x in V ∩ E, W.w I x ^ 2 := hCS
      _ ≤ (2 * (R * s)) ^ n * ∫ x in V, W.w I x ^ 2 :=
          mul_le_mul hvol hw2 hw2nn (by positivity)
  -- rearrange
  have hsn : Real.sqrt (s ^ n) ^ 2 = s ^ n := Real.sq_sqrt (by positivity)
  have hRn : (2 * (R * s)) ^ n = (2 * D) ^ n * s ^ n / Real.sqrt δ ^ n := by
    simp only [R]
    rw [show 2 * (D / Real.sqrt δ * s) = (2 * D * s) / Real.sqrt δ by ring, div_pow, mul_pow]
  rw [hRn, div_pow, mul_pow δ (Real.sqrt (s ^ n)) 2, hsn] at hchain
  have hspos : 0 < s ^ n := pow_pos hs n
  have hsqn : 0 < Real.sqrt δ ^ n := pow_pos hsqd n
  rw [div_le_iff₀ (by positivity)]
  have key : δ ^ 2 * Real.sqrt δ ^ n * s ^ n ≤
      (∫ x in V, W.w I x ^ 2) * (4 * (2 * D) ^ n) * s ^ n := by
    calc δ ^ 2 * Real.sqrt δ ^ n * s ^ n = (4 * Real.sqrt δ ^ n) * (δ ^ 2 * s ^ n / 2 ^ 2) := by
          ring
      _ ≤ (4 * Real.sqrt δ ^ n) * ((2 * D) ^ n * s ^ n / Real.sqrt δ ^ n *
            ∫ x in V, W.w I x ^ 2) := mul_le_mul_of_nonneg_left hchain (by positivity)
      _ = (∫ x in V, W.w I x ^ 2) * (4 * (2 * D) ^ n) * s ^ n := by
          field_simp
  exact le_of_mul_le_mul_right key hspos

/-- Lemma 4.12 (large coefficients). -/
theorem large_coefficients : ∃ C > 0, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ V : Set (Fin n → ℝ),
    MeasurableSet V → volume V ≠ ∞ →
      ∑' I : {I : DyadicCube n × Λ // δ * Real.sqrt (I.1.side ^ n) ≤ |W.coeff (V.indicator 1) I|},
          ENNReal.ofReal (W.coeff (V.indicator 1) I ^ 2) ≤
        ENNReal.ofReal (C * δ ^ (-(2 + (n : ℝ) / 2))) * ∫⁻ x in V, W.sqFunSq (V.indicator 1) x := by
  obtain ⟨D, hD, htail⟩ := W.tail_bound
  refine ⟨4 * (2 * D) ^ n, by positivity, fun δ hδ _ V hV hfin => ?_⟩
  rw [W.lintegral_sqFunSq_on hV hfin]
  have h1 : Real.sqrt δ ^ n = δ ^ ((n : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hδ.le]
    congr 1
    ring
  have hδpow : δ ^ 2 * Real.sqrt δ ^ n = δ ^ (2 + (n : ℝ) / 2) := by
    rw [h1, Real.rpow_add hδ, ← Real.rpow_natCast δ 2]
    norm_num
  have hinv : δ ^ (-(2 + (n : ℝ) / 2)) * δ ^ (2 + (n : ℝ) / 2) = 1 := by
    rw [Real.rpow_neg hδ.le, inv_mul_cancel₀ (Real.rpow_pos_of_pos hδ _).ne']
  have hterm : ∀ I : {I : DyadicCube n × Λ // δ * Real.sqrt (I.1.side ^ n) ≤
      |W.coeff (V.indicator 1) I|}, ENNReal.ofReal (W.coeff (V.indicator 1) I.1 ^ 2) ≤
      ENNReal.ofReal (4 * (2 * D) ^ n * δ ^ (-(2 + (n : ℝ) / 2))) *
        ENNReal.ofReal (W.coeff (V.indicator 1) I.1 ^ 2 * ∫ x in V, W.w I.1 x ^ 2) := by
    intro I
    have hl := W.large_lower hD htail hδ hV hfin I.2
    rw [hδpow, div_le_iff₀ (by positivity)] at hl
    have hK : 1 ≤ 4 * (2 * D) ^ n * δ ^ (-(2 + (n : ℝ) / 2)) * ∫ x in V, W.w I.1 x ^ 2 := by
      have hp := Real.rpow_pos_of_pos hδ (-(2 + (n : ℝ) / 2))
      have := mul_le_mul_of_nonneg_left hl hp.le
      rw [hinv] at this
      linarith
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have ha := sq_nonneg (W.coeff (V.indicator 1) I.1)
    nlinarith [mul_le_mul_of_nonneg_left hK ha]
  calc ∑' I : {I : DyadicCube n × Λ // δ * Real.sqrt (I.1.side ^ n) ≤
        |W.coeff (V.indicator 1) I|}, ENNReal.ofReal (W.coeff (V.indicator 1) I.1 ^ 2)
      ≤ ∑' I : {I : DyadicCube n × Λ // δ * Real.sqrt (I.1.side ^ n) ≤
          |W.coeff (V.indicator 1) I|},
          ENNReal.ofReal (4 * (2 * D) ^ n * δ ^ (-(2 + (n : ℝ) / 2))) *
            ENNReal.ofReal (W.coeff (V.indicator 1) I.1 ^ 2 * ∫ x in V, W.w I.1 x ^ 2) :=
        ENNReal.tsum_le_tsum hterm
    _ = ENNReal.ofReal (4 * (2 * D) ^ n * δ ^ (-(2 + (n : ℝ) / 2))) *
          ∑' I : {I : DyadicCube n × Λ // δ * Real.sqrt (I.1.side ^ n) ≤
            |W.coeff (V.indicator 1) I|},
            ENNReal.ofReal (W.coeff (V.indicator 1) I.1 ^ 2 * ∫ x in V, W.w I.1 x ^ 2) :=
        ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal (4 * (2 * D) ^ n * δ ^ (-(2 + (n : ℝ) / 2))) *
          ∑' I, ENNReal.ofReal (W.coeff (V.indicator 1) I ^ 2 * ∫ x in V, W.w I x ^ 2) := by
        gcongr
        exact ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective
          (fun I => ENNReal.ofReal (W.coeff (V.indicator 1) I ^ 2 * ∫ x in V, W.w I x ^ 2))

end WaveletSystem
end SFBelow

namespace SFBelow

/-- Cauchy–Schwarz for real `L²` functions. -/
theorem abs_integral_mul_le_sqrt {n : ℕ} {u v : (Fin n → ℝ) → ℝ} (hu : MemLp u 2) (hv : MemLp v 2) :
    |∫ x, u x * v x| ≤ Real.sqrt (∫ x, u x ^ 2) * Real.sqrt (∫ x, v x ^ 2) := by
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := (volume : Measure (Fin n → ℝ)))
    Real.HolderConjugate.two_two (f := fun x => |u x|) (g := fun x => |v x|)
    (Eventually.of_forall fun x => abs_nonneg _) (Eventually.of_forall fun x => abs_nonneg _)
    (by rw [ENNReal.ofReal_ofNat]; exact hu.abs) (by rw [ENNReal.ofReal_ofNat]; exact hv.abs)
  simp only [Real.rpow_two, sq_abs] at h
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at h
  calc |∫ x, u x * v x| ≤ ∫ x, |u x * v x| := abs_integral_le_integral_abs
    _ = ∫ x, |u x| * |v x| := by simp_rw [abs_mul]
    _ ≤ _ := h

/-- `‖g‖₄⁴ = ∫ g⁴` in `[0, ∞]`. -/
theorem eLpNorm_four_pow {n : ℕ} {g : (Fin n → ℝ) → ℝ} (hg : AEStronglyMeasurable g) :
    eLpNorm g 4 volume ^ 4 = ∫⁻ x, ENNReal.ofReal (g x ^ 4) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hg]
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num
  refine lintegral_congr fun x => ?_
  rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), pow_abs,
    abs_of_nonneg (by positivity)]

theorem integrable_pow_of_memLp {n : ℕ} {h : (Fin n → ℝ) → ℝ} {k : ℕ} (hk : k ≠ 0)
    (hh : MemLp h k) : Integrable fun x => h x ^ k := by
  have hi := hh.integrable_norm_rpow (by exact_mod_cast hk) (ENNReal.natCast_ne_top k)
  refine hi.mono' (hh.aestronglyMeasurable.pow k) (Eventually.of_forall fun x => ?_)
  simp [norm_pow, ENNReal.toReal_natCast, Real.rpow_natCast]

theorem sqrt_add_le' {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (x + y) ≤ Real.sqrt x + Real.sqrt y := by
  have h1 := Real.sq_sqrt hx
  have h2 := Real.sq_sqrt hy
  have h3 := mul_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y)
  have h : x + y ≤ (Real.sqrt x + Real.sqrt y) ^ 2 := by nlinarith
  calc Real.sqrt (x + y) ≤ Real.sqrt ((Real.sqrt x + Real.sqrt y) ^ 2) := Real.sqrt_le_sqrt h
    _ = Real.sqrt x + Real.sqrt y := Real.sqrt_sq (by positivity)

theorem real_le_of_forall_pos_le_add' {a b : ℝ} (h : ∀ ε > 0, a ≤ b + ε) : a ≤ b := by
  by_contra hab
  rw [not_le] at hab
  have := h ((a - b) / 2) (by linarith)
  linarith

namespace WaveletSystem

variable {n : ℕ} {Λ : Type*} [Fintype Λ] (W : WaveletSystem n Λ)

theorem uniformL4Bound_mono {U U' : ℝ} (hU : W.UniformL4Bound U) (h : U ≤ U') :
    W.UniformL4Bound U' :=
  fun F ε hε f hf => (hU F ε hε f hf).trans (by gcongr)

theorem memLp_finsum (F : Finset (DyadicCube n × Λ)) (a : DyadicCube n × Λ → ℝ) (p : ℝ≥0∞) :
    MemLp (fun x => ∑ I ∈ F, a I * W.w I x) p :=
  memLp_finsetSum F fun I _ => (W.memLp_w I p).const_mul (a I)

theorem memLp_w_sq (I : DyadicCube n × Λ) : MemLp (fun x => W.w I x ^ 2) 2 := by
  refine (memLp_two_iff_integrable_sq ((W.measurable_w I).pow_const 2).aestronglyMeasurable).mpr ?_
  exact (integrable_pow_of_memLp (k := 4) (by norm_num) (W.memLp_w I _)).congr
    (Eventually.of_forall fun x => by ring)

theorem memLp_finsum_sq (F : Finset (DyadicCube n × Λ)) (a : DyadicCube n × Λ → ℝ) :
    MemLp (fun x => ∑ I ∈ F, a I ^ 2 * W.w I x ^ 2) 2 :=
  memLp_finsetSum F fun I _ => (W.memLp_w_sq I).const_mul (a I ^ 2)

omit [Fintype Λ] in
theorem lintegral_indicator_pow {V : Set (Fin n → ℝ)} (hV : MeasurableSet V) (k : ℕ) (hk : k ≠ 0) :
    ∫⁻ x, ENNReal.ofReal (V.indicator (1 : (Fin n → ℝ) → ℝ) x ^ k) = volume V := by
  rw [← lintegral_indicator_one hV]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ V <;> simp [hx, hk]

omit [Fintype Λ] in
theorem integral_indicator_pow {V : Set (Fin n → ℝ)} (hV : MeasurableSet V) (k : ℕ) (hk : k ≠ 0) :
    ∫ x, V.indicator (1 : (Fin n → ℝ) → ℝ) x ^ k = (volume V).toReal := by
  rw [show (fun x => V.indicator (1 : (Fin n → ℝ) → ℝ) x ^ k) = V.indicator 1 from
    funext fun x => by by_cases hx : x ∈ V <;> simp [hx, hk], integral_indicator_one hV,
    measureReal_def]

/-- `∫ (1_V - ∑_F a_I w_I)² = |V| - ∑_F a_I²` (Parseval for a finite truncation). -/
theorem integral_sub_finsum_sq {V : Set (Fin n → ℝ)} (hV : MeasurableSet V) (hfin : volume V ≠ ∞)
    (F : Finset (DyadicCube n × Λ)) :
    ∫ x, (V.indicator 1 x - ∑ I ∈ F, W.coeff (V.indicator 1) I * W.w I x) ^ 2 =
      (volume V).toReal - ∑ I ∈ F, W.coeff (V.indicator 1) I ^ 2 := by
  classical
  set a := W.coeff (V.indicator 1)
  have hf2 := memLp_indicator hV hfin 2
  have hg2 := W.memLp_finsum F a 2
  have h1 : ∫ x, (V.indicator (1 : (Fin n → ℝ) → ℝ) x) ^ 2 = (volume V).toReal :=
    integral_indicator_pow hV 2 (by norm_num)
  have h2 : ∫ x, V.indicator (1 : (Fin n → ℝ) → ℝ) x * ∑ I ∈ F, a I * W.w I x =
      ∑ I ∈ F, a I ^ 2 := by
    simp_rw [Finset.mul_sum]
    rw [integral_finsetSum _ fun I _ => ((W.memLp_w I 2).integrable_mul hf2).const_mul (a I)
      |>.congr (Eventually.of_forall fun x => by simp only [Pi.mul_apply]; ring)]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [show (fun x => V.indicator (1 : (Fin n → ℝ) → ℝ) x * (a I * W.w I x)) =
      fun x => a I * (V.indicator 1 x * W.w I x) from funext fun x => by ring, integral_const_mul]
    rw [sq]
    rfl
  have h3 : ∫ x, (∑ I ∈ F, a I * W.w I x) ^ 2 = ∑ I ∈ F, a I ^ 2 := by
    simp_rw [sq, Finset.sum_mul_sum]
    rw [integral_finsetSum _ fun I _ => integrable_finsetSum _ fun J _ =>
      ((W.memLp_w I 2).integrable_mul (W.memLp_w J 2)).const_mul (a I * a J)
        |>.congr (Eventually.of_forall fun x => by simp only [Pi.mul_apply]; ring)]
    rw [Finset.sum_congr rfl fun I _ => integral_finsetSum _ fun J _ =>
      ((W.memLp_w I 2).integrable_mul (W.memLp_w J 2)).const_mul (a I * a J)
        |>.congr (Eventually.of_forall fun x => by simp only [Pi.mul_apply]; ring)]
    have e : ∀ I J, ∫ x, a I * W.w I x * (a J * W.w J x) = if I = J then a I * a J else 0 := by
      intro I J
      rw [show (fun x => a I * W.w I x * (a J * W.w J x)) =
        fun x => (a I * a J) * (W.w I x * W.w J x) from funext fun x => by ring,
        integral_const_mul, W.integral_w_mul_w]
      split_ifs <;> simp
    simp_rw [e]
    rw [Finset.sum_congr rfl fun I hI => Finset.sum_ite_eq F I (fun J => a I * a J)]
    refine Finset.sum_congr rfl fun I hI => ?_
    simp [hI]
  have hexp : (fun x => (V.indicator (1 : (Fin n → ℝ) → ℝ) x - ∑ I ∈ F, a I * W.w I x) ^ 2) =
      fun x => (V.indicator (1 : (Fin n → ℝ) → ℝ) x) ^ 2 -
        2 * (V.indicator 1 x * ∑ I ∈ F, a I * W.w I x) + (∑ I ∈ F, a I * W.w I x) ^ 2 := by
    funext x
    ring
  have i1 : Integrable fun x => (V.indicator (1 : (Fin n → ℝ) → ℝ) x) ^ 2 := hf2.integrable_sq
  have i2 : Integrable fun x => 2 * (V.indicator (1 : (Fin n → ℝ) → ℝ) x *
      ∑ I ∈ F, a I * W.w I x) := (hf2.integrable_mul hg2).const_mul 2
  have i3 : Integrable fun x => (∑ I ∈ F, a I * W.w I x) ^ 2 := hg2.integrable_sq
  have i12 : Integrable fun x => (V.indicator (1 : (Fin n → ℝ) → ℝ) x) ^ 2 -
      2 * (V.indicator 1 x * ∑ I ∈ F, a I * W.w I x) := i1.sub i2
  rw [hexp, integral_add i12 i3, integral_sub i1 i2, integral_const_mul, h1, h2, h3]
  ring

/-- `∫ (∑_F a_I w_I)⁴ ≤ U⁴ |V|` for the coefficients of `1_V`. -/
theorem integral_finsum_four_le {U : ℝ} (hU : W.UniformL4Bound U) (hU0 : 0 ≤ U)
    {V : Set (Fin n → ℝ)} (hV : MeasurableSet V) (hfin : volume V ≠ ∞)
    (F : Finset (DyadicCube n × Λ)) :
    ∫ x, (∑ I ∈ F, W.coeff (V.indicator 1) I * W.w I x) ^ 4 ≤ U ^ 4 * (volume V).toReal := by
  have h1 := hU F (fun _ => 1) (fun _ => by simp) (V.indicator 1) (memLp_indicator hV hfin 4)
  simp only [one_mul] at h1
  have h2 : ∫⁻ x, ENNReal.ofReal ((∑ I ∈ F, W.coeff (V.indicator 1) I * W.w I x) ^ 4) ≤
      ENNReal.ofReal (U ^ 4) * volume V := by
    rw [← eLpNorm_four_pow (W.memLp_finsum F _ 4).aestronglyMeasurable,
      ← lintegral_indicator_pow hV 4 (by norm_num),
      ← eLpNorm_four_pow (memLp_indicator hV hfin 4).aestronglyMeasurable,
      ENNReal.ofReal_pow hU0, ← mul_pow]
    exact pow_le_pow_left₀ zero_le h1 4
  rw [integral_eq_lintegral_of_nonneg_ae
    (f := fun x => (∑ I ∈ F, W.coeff (V.indicator 1) I * W.w I x) ^ 4)
    (Eventually.of_forall fun x => by positivity)
    ((W.memLp_finsum F _ 4).aestronglyMeasurable.pow 4)]
  calc _ ≤ (ENNReal.ofReal (U ^ 4) * volume V).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) h2
    _ = _ := by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]

/-- `∫ Q_F² ≤ U⁴ |V|`. -/
theorem integral_finsum_sq_sq_le {U : ℝ} (hU : W.UniformL4Bound U)
    {V : Set (Fin n → ℝ)} (hV : MeasurableSet V) (hfin : volume V ≠ ∞)
    (F : Finset (DyadicCube n × Λ)) :
    ∫ x, (∑ I ∈ F, W.coeff (V.indicator 1) I ^ 2 * W.w I x ^ 2) ^ 2 ≤
      U ^ 4 * (volume V).toReal := by
  have h1 := (W.finite_projection_bounds hU F (memLp_indicator hV hfin 2)
    (memLp_indicator hV hfin 4)).2
  have e1 : ∫⁻ x, ENNReal.ofReal (|V.indicator (1 : (Fin n → ℝ) → ℝ) x| ^ 4) = volume V := by
    rw [← lintegral_indicator_pow hV 4 (by norm_num)]
    simp_rw [pow_abs]
    refine lintegral_congr fun x => ?_
    rw [abs_of_nonneg (by positivity)]
  rw [e1] at h1
  have e2 : ∀ x, ENNReal.ofReal (∑ I ∈ F, W.coeff (V.indicator 1) I ^ 2 * W.w I x ^ 2) ^ 2 =
      ENNReal.ofReal ((∑ I ∈ F, W.coeff (V.indicator 1) I ^ 2 * W.w I x ^ 2) ^ 2) := fun x =>
    (ENNReal.ofReal_pow (Finset.sum_nonneg fun I _ => by positivity) 2).symm
  simp_rw [e2] at h1
  rw [integral_eq_lintegral_of_nonneg_ae
    (f := fun x => (∑ I ∈ F, W.coeff (V.indicator 1) I ^ 2 * W.w I x ^ 2) ^ 2)
    (Eventually.of_forall fun x => by positivity)
    ((W.memLp_finsum_sq F _).aestronglyMeasurable.pow 2)]
  calc _ ≤ (ENNReal.ofReal (U ^ 4) * volume V).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) h1
    _ = _ := by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]

/-- The master inequality in the proof of Theorem 4.2. -/
theorem master_inequality {U : ℝ} (hU : W.UniformL4Bound U) :
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ V : Set (Fin n → ℝ),
      MeasurableSet V → volume V ≠ ∞ → volume V ≠ 0 →
        1 ≤ 3 * ((∫⁻ x in V, W.sqFunSq (V.indicator 1) x).toReal / (volume V).toReal) + B * δ +
          C * δ ^ (-(1 + (n : ℝ) / 4)) *
            Real.sqrt ((∫⁻ x in V, W.sqFunSq (V.indicator 1) x).toReal / (volume V).toReal) := by
  classical
  set U' := max U 1 with hU'def
  have hU' : W.UniformL4Bound U' := W.uniformL4Bound_mono hU (le_max_left _ _)
  have hU'0 : 0 ≤ U' := zero_le_one.trans (le_max_right _ _)
  obtain ⟨B, hB, hcub⟩ := W.cubic_estimate
  obtain ⟨C, hC, hlarge⟩ := W.large_coefficients
  set K₁ := Real.sqrt (9 / 2 * (1 + U' ^ 4)) with hK₁
  set K := K₁ + 3 * U' ^ 2 with hK
  have hK₁pos : 0 < K₁ := Real.sqrt_pos.mpr (by positivity)
  have hKpos : 0 < K := by positivity
  refine ⟨B, K * Real.sqrt C, hB, mul_pos hKpos (Real.sqrt_pos.mpr hC), ?_⟩
  intro δ hδ hδ1 V hV hfin hV0
  have hf2 := memLp_indicator hV hfin 2
  have hfm : AEStronglyMeasurable (V.indicator (1 : (Fin n → ℝ) → ℝ)) :=
    hf2.aestronglyMeasurable
  set f : (Fin n → ℝ) → ℝ := V.indicator 1 with hfdef
  set a := W.coeff f with hadef
  set P := (volume V).toReal with hPdef
  have hPpos : 0 < P := ENNReal.toReal_pos hV0 hfin
  set A := (∫⁻ x in V, W.sqFunSq f x).toReal with hAdef
  have hA0 : 0 ≤ A := ENNReal.toReal_nonneg
  set e := δ ^ (-(1 + (n : ℝ) / 4)) with hedef
  have he0 : 0 ≤ e := Real.rpow_nonneg hδ.le _
  have hsum : HasSum (fun I => a I ^ 2) P := W.hasSum_coeff_sq_indicator hV hfin
  have hAfin : ∫⁻ x in V, W.sqFunSq f x ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (setLIntegral_le_lintegral V _)
    rw [W.lintegral_sqFunSq_indicator hV hfin]
    exact hfin
  -- the large coefficients
  have hL : ∀ G : Finset (DyadicCube n × Λ),
      ∑ I ∈ G.filter (fun I => δ * Real.sqrt (I.1.side ^ n) ≤ |a I|), a I ^ 2 ≤
        C * δ ^ (-(2 + (n : ℝ) / 2)) * A := by
    intro G
    have h1 := hlarge δ hδ hδ1 V hV hfin
    set L := {I : DyadicCube n × Λ | δ * Real.sqrt (I.1.side ^ n) ≤ |a I|} with hLdef
    have h2 : ∑ I ∈ G.filter (fun I => δ * Real.sqrt (I.1.side ^ n) ≤ |a I|),
        ENNReal.ofReal (a I ^ 2) ≤ ∑' I : L, ENNReal.ofReal (a I ^ 2) := by
      rw [tsum_subtype L (fun I => ENNReal.ofReal (a I ^ 2)), Finset.sum_filter]
      refine (Finset.sum_le_sum fun I _ => ?_).trans (ENNReal.sum_le_tsum G)
      by_cases hI : δ * Real.sqrt (I.1.side ^ n) ≤ |a I|
      · rw [Set.indicator_of_mem (show I ∈ L from hI)]
        simp [hI]
      · simp [hI]
    have h3 := h2.trans h1
    have hCδ : 0 ≤ C * δ ^ (-(2 + (n : ℝ) / 2)) := (mul_pos hC (Real.rpow_pos_of_pos hδ _)).le
    rw [← ENNReal.ofReal_sum_of_nonneg (fun I _ => sq_nonneg _), ← ENNReal.ofReal_toReal hAfin,
      ← ENNReal.ofReal_mul hCδ] at h3
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hCδ hA0)).mp h3
  -- the main estimate, up to an error `ε`
  have key : ∀ ε > 0, P ≤ 3 * A + B * δ * P +
      (K * Real.sqrt ε + K * (Real.sqrt C * e * Real.sqrt A)) * Real.sqrt P := by
    intro ε hε
    obtain ⟨G, hG⟩ := (Filter.Tendsto.eventually hsum
      (Ioi_mem_nhds (show P - ε < P by linarith))).exists
    set F := G.filter (fun I => |a I| < δ * Real.sqrt (I.1.side ^ n)) with hFdef
    have hg2 : MemLp (fun x => ∑ I ∈ F, a I * W.w I x) 2 := W.memLp_finsum F a 2
    have hQ2 : MemLp (fun x => ∑ I ∈ F, a I ^ 2 * W.w I x ^ 2) 2 := W.memLp_finsum_sq F a
    set g : (Fin n → ℝ) → ℝ := fun x => ∑ I ∈ F, a I * W.w I x with hgdef
    set Q : (Fin n → ℝ) → ℝ := fun x => ∑ I ∈ F, a I ^ 2 * W.w I x ^ 2 with hQdef
    have hgm : AEStronglyMeasurable g := hg2.aestronglyMeasurable
    have hFP : ∑ I ∈ F, a I ^ 2 ≤ P := sum_le_hasSum F (fun I _ => sq_nonneg _) hsum
    have hsplit : ∑ I ∈ G, a I ^ 2 = ∑ I ∈ F, a I ^ 2 +
        ∑ I ∈ G.filter (fun I => δ * Real.sqrt (I.1.side ^ n) ≤ |a I|), a I ^ 2 := by
      rw [hFdef, ← Finset.sum_filter_add_sum_filter_not G
        (fun I => |a I| < δ * Real.sqrt (I.1.side ^ n))]
      congr 1
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext I
      simp [not_lt]
    -- `E = ‖f - g‖₂`
    set E := Real.sqrt (∫ x, (f x - g x) ^ 2) with hEdef
    have hE0 : 0 ≤ E := Real.sqrt_nonneg _
    have hEsq : ∫ x, (f x - g x) ^ 2 ≤ ε + C * δ ^ (-(2 + (n : ℝ) / 2)) * A := by
      have h := W.integral_sub_finsum_sq hV hfin F
      have := hL G
      rw [show (∫ x, (f x - g x) ^ 2) = P - ∑ I ∈ F, a I ^ 2 from h]
      linarith
    have hE : E ≤ Real.sqrt ε + Real.sqrt C * e * Real.sqrt A := by
      have he2 : δ ^ (-(2 + (n : ℝ) / 2)) = e ^ 2 := by
        rw [hedef, ← Real.rpow_natCast, ← Real.rpow_mul hδ.le]
        congr 1
        push_cast
        ring
      have hCδ : 0 ≤ C * δ ^ (-(2 + (n : ℝ) / 2)) * A :=
        mul_nonneg (mul_pos hC (Real.rpow_pos_of_pos hδ _)).le hA0
      calc E ≤ Real.sqrt (ε + C * δ ^ (-(2 + (n : ℝ) / 2)) * A) := Real.sqrt_le_sqrt hEsq
        _ ≤ Real.sqrt ε + Real.sqrt (C * δ ^ (-(2 + (n : ℝ) / 2)) * A) :=
            sqrt_add_le' hε.le hCδ
        _ = _ := by
            rw [he2, Real.sqrt_mul (mul_nonneg hC.le (sq_nonneg e)) A, Real.sqrt_mul hC.le,
              Real.sqrt_sq he0]
    -- integrability
    have i_f3 : Integrable fun x => f x ^ 3 :=
      integrable_pow_of_memLp (k := 3) (by norm_num) (memLp_indicator hV hfin _)
    have i_g3 : Integrable fun x => g x ^ 3 :=
      integrable_pow_of_memLp (k := 3) (by norm_num) (W.memLp_finsum F a _)
    have i_f4 : Integrable fun x => f x ^ 4 :=
      integrable_pow_of_memLp (k := 4) (by norm_num) (memLp_indicator hV hfin _)
    have i_g4 : Integrable fun x => g x ^ 4 :=
      integrable_pow_of_memLp (k := 4) (by norm_num) (W.memLp_finsum F a _)
    have hfg2 : MemLp (fun x => f x - g x) 2 := hf2.sub hg2
    -- the cubic difference
    set v : (Fin n → ℝ) → ℝ := fun x => f x ^ 2 + f x * g x + g x ^ 2 with hvdef
    have hvm : AEStronglyMeasurable v := ((hfm.pow 2).add (hfm.mul hgm)).add (hgm.pow 2)
    have hv_bound : ∀ x, v x ^ 2 ≤ 9 / 2 * (f x ^ 4 + g x ^ 4) := by
      intro x
      have h1 : 0 ≤ 7 / 2 * (f x ^ 2 + g x ^ 2) + 5 * (f x * g x) := by
        nlinarith [sq_nonneg (f x + g x), sq_nonneg (f x), sq_nonneg (g x)]
      have h2 := mul_nonneg (sq_nonneg (f x - g x)) h1
      simp only [hvdef]
      nlinarith
    have i_v : Integrable fun x => 9 / 2 * (f x ^ 4 + g x ^ 4) := (i_f4.add i_g4).const_mul _
    have hv2 : MemLp v 2 := (memLp_two_iff_integrable_sq hvm).mpr
      (i_v.mono' (hvm.pow 2) (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact hv_bound x))
    have hv_int : ∫ x, v x ^ 2 ≤ 9 / 2 * (1 + U' ^ 4) * P := by
      have h4 : ∫ x, f x ^ 4 = P := integral_indicator_pow hV 4 (by norm_num)
      have h5 : ∫ x, g x ^ 4 ≤ U' ^ 4 * P := W.integral_finsum_four_le hU' hU'0 hV hfin F
      calc ∫ x, v x ^ 2 ≤ ∫ x, 9 / 2 * (f x ^ 4 + g x ^ 4) :=
            integral_mono hv2.integrable_sq i_v hv_bound
        _ = 9 / 2 * ((∫ x, f x ^ 4) + ∫ x, g x ^ 4) := by
            rw [integral_const_mul, integral_add i_f4 i_g4]
        _ ≤ _ := by rw [h4]; nlinarith
    have hsv : Real.sqrt (∫ x, v x ^ 2) ≤ K₁ * Real.sqrt P := by
      rw [hK₁, ← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt hv_int
    have hfg3 : (∫ x, f x ^ 3) - ∫ x, g x ^ 3 = ∫ x, (f x - g x) * v x := by
      rw [← integral_sub i_f3 i_g3]
      congr 1
      funext x
      simp only [hvdef]
      ring
    have hdiff3 : (∫ x, f x ^ 3) - ∫ x, g x ^ 3 ≤ E * (K₁ * Real.sqrt P) := by
      rw [hfg3]
      exact (le_abs_self _).trans ((abs_integral_mul_le_sqrt hfg2 hv2).trans
        (mul_le_mul_of_nonneg_left hsv hE0))
    -- the quadratic term
    have hsQ : Real.sqrt (∫ x, Q x ^ 2) ≤ U' ^ 2 * Real.sqrt P := by
      have h := W.integral_finsum_sq_sq_le hU' hV hfin F
      calc Real.sqrt (∫ x, Q x ^ 2) ≤ Real.sqrt (U' ^ 4 * P) := Real.sqrt_le_sqrt h
        _ = U' ^ 2 * Real.sqrt P := by
          rw [Real.sqrt_mul (by positivity), show U' ^ 4 = (U' ^ 2) ^ 2 by ring,
            Real.sqrt_sq (by positivity)]
    have hdiffQ : -(∫ x, (f x - g x) * Q x) ≤ E * (U' ^ 2 * Real.sqrt P) :=
      (neg_le_abs _).trans ((abs_integral_mul_le_sqrt hfg2 hQ2).trans
        (mul_le_mul_of_nonneg_left hsQ hE0))
    have hfQ : ∫ x, f x * Q x ≤ A := by
      have hQnn : ∀ x, 0 ≤ Q x := fun x => Finset.sum_nonneg fun I _ => by positivity
      have e1 : ∫ x, f x * Q x = ∫ x in V, Q x := by
        rw [← integral_indicator hV]
        congr 1
        funext x
        by_cases hx : x ∈ V <;> simp [hfdef, hx]
      rw [e1, integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hQnn)
        hQ2.aestronglyMeasurable.restrict]
      refine ENNReal.toReal_mono hAfin (lintegral_mono fun x => ?_)
      rw [hQdef, ENNReal.ofReal_sum_of_nonneg fun I _ => by positivity]
      unfold sqFunSq
      exact ENNReal.sum_le_tsum F
    have i_fQ : Integrable fun x => f x * Q x := hf2.integrable_mul hQ2
    have i_fgQ : Integrable fun x => (f x - g x) * Q x := hfg2.integrable_mul hQ2
    have hgQ : ∫ x, g x * Q x = (∫ x, f x * Q x) - ∫ x, (f x - g x) * Q x := by
      rw [← integral_sub i_fQ i_fgQ]
      congr 1
      funext x
      ring
    -- the cubic estimate
    have hc : |(∫ x, g x ^ 3) - 3 * (∫ x, g x * Q x)| ≤ B * δ * ∑ I ∈ F, a I ^ 2 :=
      hcub δ hδ F a fun I hI => (Finset.mem_filter.mp hI).2.le
    have hc' : (∫ x, g x ^ 3) - 3 * ∫ x, g x * Q x ≤ B * δ * P :=
      (le_abs_self _).trans (hc.trans (mul_le_mul_of_nonneg_left hFP (mul_pos hB hδ).le))
    have hf3 : ∫ x, f x ^ 3 = P := integral_indicator_pow hV 3 (by norm_num)
    have hK_eq : E * (K * Real.sqrt P) =
        E * (K₁ * Real.sqrt P) + 3 * (E * (U' ^ 2 * Real.sqrt P)) := by
      rw [hK]
      ring
    have hEK : E * (K * Real.sqrt P) ≤
        (Real.sqrt ε + Real.sqrt C * e * Real.sqrt A) * (K * Real.sqrt P) :=
      mul_le_mul_of_nonneg_right hE (mul_nonneg hKpos.le (Real.sqrt_nonneg _))
    linarith
  -- let `ε → 0`
  refine real_le_of_forall_pos_le_add' fun ε' hε' => ?_
  set t := A / P with htdef
  have ht0 : 0 ≤ t := div_nonneg hA0 hPpos.le
  have hε : 0 < (ε' / K) ^ 2 * P := mul_pos (pow_pos (div_pos hε' hKpos) 2) hPpos
  have h := key _ hε
  set s := Real.sqrt P with hsdef
  have hs : 0 < s := Real.sqrt_pos.mpr hPpos
  have hPs : P = s * s := (Real.mul_self_sqrt hPpos.le).symm
  have hAt : A = t * (s * s) := by
    rw [← hPs, htdef]
    field_simp
  have hsA : Real.sqrt A = Real.sqrt t * s := by
    rw [hAt, Real.sqrt_mul ht0, Real.sqrt_mul_self hs.le]
  have hsε : K * Real.sqrt ((ε' / K) ^ 2 * P) = ε' * s := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (div_nonneg hε'.le hKpos.le), ← hsdef]
    field_simp
  rw [hsε, hsA] at h
  have h' : s * s * 1 ≤ s * s * (3 * t + B * δ + K * Real.sqrt C * e * Real.sqrt t + ε') := by
    rw [hAt, hPs] at h
    linarith
  exact le_of_mul_le_mul_left h' (mul_pos hs hs)

/-- Theorem 4.2 relative to the `L⁴` input. -/
theorem lower_bound_of_uniformL4Bound {U : ℝ} (hU : W.UniformL4Bound U) :
    ∃ η > 0, ∀ V : Set (Fin n → ℝ), MeasurableSet V → volume V ≠ ∞ →
      ENNReal.ofReal η * volume V ≤ ∫⁻ x in V, W.sqFunSq (V.indicator 1) x := by
  obtain ⟨B, C, hB, hC, hmaster⟩ := W.master_inequality hU
  obtain ⟨δ, η, hδ, hδ1, hη, hchoice⟩ := choose_constants n hB hC
  refine ⟨η, hη, fun V hV hfin => ?_⟩
  by_cases hV0 : volume V = 0
  · simp [hV0]
  have hAfin : ∫⁻ x in V, W.sqFunSq (V.indicator 1) x ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (setLIntegral_le_lintegral V _)
    rw [W.lintegral_sqFunSq_indicator hV hfin]
    exact hfin
  have hPpos : 0 < (volume V).toReal := ENNReal.toReal_pos hV0 hfin
  have hx := hchoice _ (div_nonneg ENNReal.toReal_nonneg hPpos.le) (hmaster δ hδ hδ1 V hV hfin hV0)
  rw [le_div_iff₀ hPpos] at hx
  rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_mul hη.le, ← ENNReal.ofReal_toReal hAfin]
  exact ENNReal.ofReal_le_ofReal hx

/-- Theorem 4.2. -/
theorem lower_bound :
    ∃ η > 0, ∀ V : Set (Fin n → ℝ), MeasurableSet V → volume V ≠ ∞ →
      ENNReal.ofReal η * volume V ≤ ∫⁻ x in V, W.sqFunSq (V.indicator 1) x := by
  obtain ⟨U, -, hU⟩ := W.exists_uniformL4Bound
  exact W.lower_bound_of_uniformL4Bound hU

end WaveletSystem
end SFBelow
