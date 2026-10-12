import SFBelow.TwoParameter.Determinant
import SFBelow.TwoParameter.OneParameter

/-!
# The trilinear identity (paper, Lemma 5.12; blueprint, Chapter 7)

For `p, q, r ∈ L¹ ∩ L^∞(ℝ)`, the trilinear sums over dyadic intervals, taken scale by scale,
converge to `∫ pqr`.  The proof telescopes `T(k) = ∫ E^{(k)}p E^{(k)}q E^{(k)}r`: passing from
scale `k` to scale `k - 1` adds the trilinear terms of the intervals of length `2^k`.  As
`k → ∞`, `T(k) → 0` since `|E^{(k)}p| ≤ 2^{-k} ‖p‖₁`.  As `k → -∞`, `T(k) → ∫ pqr` by the `L¹`
convergence of dyadic averages, which is proved by approximating with continuous compactly
supported functions.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

noncomputable section

namespace SFBelow.TwoParameter

open OneParameter (Tile1 tile1_disjoint iUnion_tile1 setIntegral_interval_of_eqOn
  setIntegral_interval_split)

/-- The average `⟨p⟩_I`. -/
def avgI (p : ℝ → ℝ) (I : DyadicInterval) : ℝ := (∫ x in I.toSet, p x) / I.length

/-- `E^{(k)} p`: the average of `p` over the dyadic interval of length `2^k` containing `x`. -/
def condAvg (p : ℝ → ℝ) (k : ℤ) (x : ℝ) : ℝ := avgI p (DyadicInterval.containing k x)

/-- `T(k) = ∫ E^{(k)}p E^{(k)}q E^{(k)}r`. -/
def triInt (p q r : ℝ → ℝ) (k : ℤ) : ℝ :=
  ∫ x, condAvg p k x * condAvg q k x * condAvg r k x

/-- The trilinear term `b_I(p) b_I(q) ⟨r⟩_I + b_I(p) b_I(r) ⟨q⟩_I + b_I(q) b_I(r) ⟨p⟩_I`. -/
def triTerm (p q r : ℝ → ℝ) (I : DyadicInterval) : ℝ :=
  haarCoeff p I * haarCoeff q I * avgI r I + haarCoeff p I * haarCoeff r I * avgI q I +
    haarCoeff q I * haarCoeff r I * avgI p I

/-! ### Dyadic averages of functions -/

theorem volume_toSet_lt_top (I : DyadicInterval) : volume I.toSet < ∞ := by
  rw [I.volume_toSet]
  exact ENNReal.ofReal_lt_top

theorem volume_real_toSet (I : DyadicInterval) : volume.real I.toSet = I.length := by
  rw [measureReal_def, I.volume_toSet, ENNReal.toReal_ofReal I.length_pos.le]

theorem condAvg_eq_of_mem (p : ℝ → ℝ) {I : DyadicInterval} {x : ℝ} (hx : x ∈ I.toSet) :
    condAvg p I.scale x = avgI p I := by
  simp only [condAvg, DyadicInterval.containing_eq_of_mem hx]

theorem measurable_condAvg (p : ℝ → ℝ) (k : ℤ) : Measurable (condAvg p k) := by
  have heq : condAvg p k = (fun j : ℤ => avgI p ⟨k, j⟩) ∘ fun x : ℝ => ⌊x / (2 : ℝ) ^ k⌋ := by
    funext x
    simp only [condAvg, DyadicInterval.containing, Function.comp]
  rw [heq]
  exact (measurable_of_countable _).comp (Int.measurable_floor.comp (measurable_id.div_const _))

/-- `|⟨p⟩_I| ≤ C` when `|p| ≤ C` a.e. on `I`. -/
theorem abs_avgI_le_of_ae {p : ℝ → ℝ} {C : ℝ} {I : DyadicInterval}
    (hC : ∀ᵐ x, x ∈ I.toSet → |p x| ≤ C) : |avgI p I| ≤ C := by
  have h := norm_setIntegral_le_of_norm_le_const_ae' (f := p) (volume_toSet_lt_top I)
    (hC.mono fun x hx hxI => by rw [Real.norm_eq_abs]; exact hx hxI)
  rw [Real.norm_eq_abs, volume_real_toSet] at h
  rw [avgI, abs_div, abs_of_pos I.length_pos, div_le_iff₀ I.length_pos]
  exact h

theorem abs_avgI_le_of_forall {p : ℝ → ℝ} {C : ℝ} {I : DyadicInterval}
    (h : ∀ x ∈ I.toSet, |p x| ≤ C) : |avgI p I| ≤ C :=
  abs_avgI_le_of_ae (Eventually.of_forall h)

theorem abs_condAvg_le {p : ℝ → ℝ} {C : ℝ} (hC : ∀ᵐ x, |p x| ≤ C) (k : ℤ) (x : ℝ) :
    |condAvg p k x| ≤ C :=
  abs_avgI_le_of_ae (hC.mono fun _ hx _ => hx)

/-- `|⟨p⟩_I| ≤ ‖p‖₁ / |I|`. -/
theorem abs_avgI_le_integral {p : ℝ → ℝ} (hp : Integrable p) (I : DyadicInterval) :
    |avgI p I| ≤ (∫ x, |p x|) / I.length := by
  rw [avgI, abs_div, abs_of_pos I.length_pos, div_le_div_iff_of_pos_right I.length_pos]
  exact abs_integral_le_integral_abs.trans
    (setIntegral_le_integral hp.abs (Eventually.of_forall fun x => abs_nonneg _))

theorem lintegral_eq_tsum_tile1 (g : ℝ → ℝ≥0∞) (k : ℤ) :
    ∫⁻ x, g x = ∑' I : Tile1 k, ∫⁻ x in I.1.toSet, g x := by
  rw [← lintegral_iUnion (fun I => I.1.measurableSet_toSet) (tile1_disjoint k), iUnion_tile1,
    setLIntegral_univ]

/-- Dyadic averaging is a contraction on `L¹`. -/
theorem lintegral_enorm_condAvg_le (p : ℝ → ℝ) (k : ℤ) :
    ∫⁻ x, ‖condAvg p k x‖ₑ ≤ ∫⁻ x, ‖p x‖ₑ := by
  rw [lintegral_eq_tsum_tile1 _ k, lintegral_eq_tsum_tile1 (fun x => ‖p x‖ₑ) k]
  refine ENNReal.tsum_le_tsum fun I => ?_
  obtain ⟨I, hk⟩ := I
  subst hk
  rw [setLIntegral_congr_fun I.measurableSet_toSet (fun x hx => by rw [condAvg_eq_of_mem p hx]),
    setLIntegral_const, I.volume_toSet]
  have h1 : ‖avgI p I‖ₑ * ENNReal.ofReal I.length = ‖∫ x in I.toSet, p x‖ₑ := by
    rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (abs_nonneg _),
      avgI, abs_div, abs_of_pos I.length_pos, div_mul_cancel₀ _ I.length_pos.ne']
  rw [h1]
  exact enorm_integral_le_lintegral_enorm _

theorem integrable_condAvg {p : ℝ → ℝ} (hp : Integrable p) (k : ℤ) : Integrable (condAvg p k) :=
  ⟨(measurable_condAvg p k).aestronglyMeasurable,
    (lintegral_enorm_condAvg_le p k).trans_lt hp.hasFiniteIntegral⟩

theorem integral_abs_condAvg_le {p : ℝ → ℝ} (hp : Integrable p) (k : ℤ) :
    ∫ x, |condAvg p k x| ≤ ∫ x, |p x| := by
  simp_rw [← Real.norm_eq_abs]
  rw [integral_norm_eq_lintegral_enorm (measurable_condAvg p k).aestronglyMeasurable,
    integral_norm_eq_lintegral_enorm hp.aestronglyMeasurable]
  exact ENNReal.toReal_mono hp.hasFiniteIntegral.ne (lintegral_enorm_condAvg_le p k)

theorem avgI_sub {p g : ℝ → ℝ} (hp : Integrable p) (hg : Integrable g) (I : DyadicInterval) :
    avgI (fun x => p x - g x) I = avgI p I - avgI g I := by
  rw [avgI, avgI, avgI, integral_sub hp.integrableOn hg.integrableOn, sub_div]

theorem condAvg_sub {p g : ℝ → ℝ} (hp : Integrable p) (hg : Integrable g) (k : ℤ) (x : ℝ) :
    condAvg (fun y => p y - g y) k x = condAvg p k x - condAvg g k x :=
  avgI_sub hp hg _

theorem avgI_sub_const {g : ℝ → ℝ} (hg : Integrable g) (I : DyadicInterval) (c : ℝ) :
    avgI g I - c = avgI (fun y => g y - c) I := by
  have hc : IntegrableOn (fun _ : ℝ => c) I.toSet := integrableOn_const (volume_toSet_lt_top I).ne
  rw [avgI, avgI, integral_sub hg.integrableOn hc, setIntegral_const, smul_eq_mul,
    volume_real_toSet, eq_div_iff I.length_pos.ne', sub_mul, div_mul_cancel₀ _ I.length_pos.ne']
  ring

/-! ### `L¹` convergence of dyadic averages -/

/-- For continuous compactly supported `g`, `E^{(-N)} g → g` in `L¹`. -/
theorem tendsto_condAvg_of_continuous {g : ℝ → ℝ} (hgc : Continuous g)
    (hgs : HasCompactSupport g) :
    Tendsto (fun N : ℕ => ∫ x, |condAvg g (-(N : ℤ)) x - g x|) atTop (𝓝 0) := by
  have hgi : Integrable g := hgc.integrable_of_hasCompactSupport hgs
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp hgs.isCompact.isBounded
  have hzero : ∀ y, R < |y| → g y = 0 := fun y hy =>
    image_eq_zero_of_notMem_tsupport fun h => by
      have := hR h
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at this
      linarith
  have hunif := Metric.uniformContinuous_iff.mp (hgs.uniformContinuous_of_continuous hgc)
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hL0 : 0 < 2 * (|R| + 1) := by positivity
  obtain ⟨δ, hδ, hδg⟩ := hunif (ε / (2 * (2 * (|R| + 1)))) (by positivity)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ((tendsto_order.1 tendsto_two_zpow_natCast_inv).2 δ hδ)
  refine ⟨N₀, fun N hN => ?_⟩
  have hlen : ∀ x, (DyadicInterval.containing (-(N : ℤ)) x).length = ((2 : ℝ) ^ (N : ℤ))⁻¹ :=
    fun x => by
      show (2 : ℝ) ^ (-(N : ℤ)) = _
      rw [zpow_neg]
  have hδN : ((2 : ℝ) ^ (N : ℤ))⁻¹ < δ := hN₀ N hN
  have hle1 : ((2 : ℝ) ^ (N : ℤ))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_zpow₀ (by norm_num) (by omega))
  have hpt : ∀ x, |condAvg g (-(N : ℤ)) x - g x| ≤
      (Icc (-(|R| + 1)) (|R| + 1)).indicator (fun _ => ε / (2 * (2 * (|R| + 1)))) x := by
    intro x
    have hxI : x ∈ (DyadicInterval.containing (-(N : ℤ)) x).toSet :=
      DyadicInterval.mem_containing _ x
    have hdiff : condAvg g (-(N : ℤ)) x - g x =
        avgI (fun y => g y - g x) (DyadicInterval.containing (-(N : ℤ)) x) :=
      avgI_sub_const hgi _ (g x)
    by_cases hx : x ∈ Icc (-(|R| + 1)) (|R| + 1)
    · rw [Set.indicator_of_mem hx, hdiff]
      refine abs_avgI_le_of_forall fun y hy => ?_
      have hyx : dist y x < δ := by
        rw [Real.dist_eq]
        exact (DyadicInterval.abs_sub_lt_length hy hxI).trans_le ((hlen x).le.trans hδN.le)
      have := hδg hyx
      rw [Real.dist_eq] at this
      exact this.le
    · rw [Set.indicator_of_notMem hx, hdiff]
      have hx' : |R| + 1 < |x| := by
        rw [mem_Icc, not_and_or, not_le, not_le] at hx
        rcases hx with h | h
        · linarith [neg_le_abs x]
        · linarith [le_abs_self x]
      have hgx : g x = 0 := hzero x (by linarith [le_abs_self R])
      refine abs_avgI_le_of_forall fun y hy => ?_
      have h1 : |x - y| < 1 := by
        rw [abs_sub_comm]
        exact (DyadicInterval.abs_sub_lt_length hy hxI).trans_le ((hlen x).le.trans hle1)
      have hy' : R < |y| := by
        have := abs_sub_abs_le_abs_sub x y
        linarith [le_abs_self R]
      rw [hzero y hy', hgx, sub_zero, abs_zero]
  have hEi : Integrable fun x => condAvg g (-(N : ℤ)) x - g x := (integrable_condAvg hgi _).sub hgi
  have hK : volume (Icc (-(|R| + 1)) (|R| + 1)) ≠ ∞ := measure_Icc_lt_top.ne
  have hint : ∫ x, |condAvg g (-(N : ℤ)) x - g x| ≤ ε / 2 := by
    calc ∫ x, |condAvg g (-(N : ℤ)) x - g x|
        ≤ ∫ x, (Icc (-(|R| + 1)) (|R| + 1)).indicator (fun _ => ε / (2 * (2 * (|R| + 1)))) x :=
          integral_mono hEi.abs ((integrableOn_const hK).integrable_indicator measurableSet_Icc) hpt
      _ = ε / 2 := by
          rw [integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc, smul_eq_mul,
            max_eq_left (by linarith [abs_nonneg R])]
          field_simp
          ring
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
  linarith

/-- For integrable `f`, `E^{(-N)} f → f` in `L¹`. -/
theorem tendsto_condAvg_L1 {f : ℝ → ℝ} (hf : Integrable f) :
    Tendsto (fun N : ℕ => ∫ x, |condAvg f (-(N : ℤ)) x - f x|) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨g, hgs, hfg, hgc, hgi⟩ :=
    hf.exists_hasCompactSupport_integral_sub_le (show (0 : ℝ) < ε / 4 by positivity)
  simp only [Real.norm_eq_abs] at hfg
  obtain ⟨N₀, hN₀⟩ :=
    Metric.tendsto_atTop.mp (tendsto_condAvg_of_continuous hgc hgs) (ε / 4) (by positivity)
  refine ⟨N₀, fun N hN => ?_⟩
  have h1 := hN₀ N hN
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)] at h1 ⊢
  have hfgi : Integrable fun x => f x - g x := hf.sub hgi
  have hA : Integrable fun x => |condAvg (fun y => f y - g y) (-(N : ℤ)) x| :=
    (integrable_condAvg hfgi _).abs
  have hB : Integrable fun x => |condAvg g (-(N : ℤ)) x - g x| :=
    ((integrable_condAvg hgi _).sub hgi).abs
  have hC : Integrable fun x => |f x - g x| := hfgi.abs
  have hcon := integral_abs_condAvg_le hfgi (-(N : ℤ))
  have hAB : Integrable fun x => |condAvg (fun y => f y - g y) (-(N : ℤ)) x| +
      |condAvg g (-(N : ℤ)) x - g x| := hA.add hB
  calc ∫ x, |condAvg f (-(N : ℤ)) x - f x|
      ≤ ∫ x, (|condAvg (fun y => f y - g y) (-(N : ℤ)) x| + |condAvg g (-(N : ℤ)) x - g x|
          + |f x - g x|) := by
        refine integral_mono ((integrable_condAvg hf _).sub hf).abs (hAB.add hC)
          fun x => ?_
        rw [condAvg_sub hf hgi]
        have e1 := abs_sub_le (condAvg f (-(N : ℤ)) x) (condAvg g (-(N : ℤ)) x) (f x)
        have e2 := abs_sub_le (condAvg g (-(N : ℤ)) x) (g x) (f x)
        have e3 := abs_sub_comm (g x) (f x)
        linarith
    _ = (∫ x, |condAvg (fun y => f y - g y) (-(N : ℤ)) x|)
          + (∫ x, |condAvg g (-(N : ℤ)) x - g x|) + ∫ x, |f x - g x| := by
        rw [integral_add hAB hC, integral_add hA hB]
    _ < ε := by linarith

/-! ### Integrability of triple products -/

theorem integrable_triple {p q r : ℝ → ℝ} (hr : Integrable r) {Cp Cq : ℝ}
    (hCp : ∀ᵐ x, |p x| ≤ Cp) (hCq : ∀ᵐ x, |q x| ≤ Cq) (k : ℤ) :
    Integrable fun x => condAvg p k x * condAvg q k x * condAvg r k x := by
  refine ((integrable_condAvg hr k).abs.const_mul (Cp * Cq)).mono'
    (((measurable_condAvg p k).mul (measurable_condAvg q k)).mul
      (measurable_condAvg r k)).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  have h1 := abs_condAvg_le hCp k x
  have h2 := abs_condAvg_le hCq k x
  exact mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1))
    (abs_nonneg _)

theorem integrable_mul_mul {p q r : ℝ → ℝ} (hp : Integrable p) (hq : Integrable q)
    (hr : Integrable r) {Cp Cq : ℝ} (hCp : ∀ᵐ x, |p x| ≤ Cp) (hCq : ∀ᵐ x, |q x| ≤ Cq) :
    Integrable fun x => p x * q x * r x := by
  refine (hr.abs.const_mul (Cp * Cq)).mono'
    ((hp.aestronglyMeasurable.mul hq.aestronglyMeasurable).mul hr.aestronglyMeasurable) ?_
  filter_upwards [hCp, hCq] with x h1 h2
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1))
    (abs_nonneg _)

/-! ### The limits of `T(k)` -/

/-- `T(K) → 0` as `K → ∞`. -/
theorem tendsto_triInt_atTop {p q r : ℝ → ℝ} (hp : Integrable p) (hr : Integrable r)
    {Cp Cq : ℝ} (hCp : ∀ᵐ x, |p x| ≤ Cp) (hCq : ∀ᵐ x, |q x| ≤ Cq) :
    Tendsto (fun K : ℕ => triInt p q r K) atTop (𝓝 0) := by
  have hP0 : 0 ≤ ∫ x, |p x| := integral_nonneg fun _ => abs_nonneg _
  have hR0 : 0 ≤ ∫ x, |r x| := integral_nonneg fun _ => abs_nonneg _
  have hCq0 : 0 ≤ Cq := (abs_nonneg _).trans (abs_condAvg_le hCq 0 0)
  have hbound : ∀ K : ℕ, ‖triInt p q r K‖ ≤
      (∫ x, |p x|) * Cq * (∫ x, |r x|) * ((2 : ℝ) ^ (K : ℤ))⁻¹ := by
    intro K
    have h2K : 0 ≤ ((2 : ℝ) ^ (K : ℤ))⁻¹ := by positivity
    have hpt : ∀ x, |condAvg p K x * condAvg q K x * condAvg r K x| ≤
        (∫ x, |p x|) * ((2 : ℝ) ^ (K : ℤ))⁻¹ * Cq * |condAvg r K x| := by
      intro x
      have ha : |condAvg p K x| ≤ (∫ x, |p x|) * ((2 : ℝ) ^ (K : ℤ))⁻¹ := by
        have := abs_avgI_le_integral hp (DyadicInterval.containing K x)
        rwa [div_eq_mul_inv] at this
      have hb := abs_condAvg_le hCq K x
      rw [abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul ha hb (abs_nonneg _) (mul_nonneg hP0 h2K)) (abs_nonneg _)
    calc ‖triInt p q r K‖ ≤ ∫ x, |condAvg p K x * condAvg q K x * condAvg r K x| := by
          rw [Real.norm_eq_abs]
          exact abs_integral_le_integral_abs
      _ ≤ ∫ x, (∫ x, |p x|) * ((2 : ℝ) ^ (K : ℤ))⁻¹ * Cq * |condAvg r K x| :=
          integral_mono (integrable_triple hr hCp hCq K).abs
            ((integrable_condAvg hr K).abs.const_mul _) hpt
      _ = (∫ x, |p x|) * ((2 : ℝ) ^ (K : ℤ))⁻¹ * Cq * ∫ x, |condAvg r K x| :=
          integral_const_mul _ _
      _ ≤ (∫ x, |p x|) * ((2 : ℝ) ^ (K : ℤ))⁻¹ * Cq * ∫ x, |r x| :=
          mul_le_mul_of_nonneg_left (integral_abs_condAvg_le hr K)
            (mul_nonneg (mul_nonneg hP0 h2K) hCq0)
      _ = _ := by ring
  have hlim := tendsto_two_zpow_natCast_inv.const_mul ((∫ x, |p x|) * Cq * ∫ x, |r x|)
  rw [mul_zero] at hlim
  exact squeeze_zero_norm hbound hlim

/-- `T(-N) → ∫ pqr` as `N → ∞`. -/
theorem tendsto_triInt_neg {p q r : ℝ → ℝ} (hp : Integrable p) (hq : Integrable q)
    (hr : Integrable r) {Cp Cq Cr : ℝ} (hCp : ∀ᵐ x, |p x| ≤ Cp) (hCq : ∀ᵐ x, |q x| ≤ Cq)
    (hCr : ∀ᵐ x, |r x| ≤ Cr) :
    Tendsto (fun N : ℕ => triInt p q r (-(N : ℤ))) atTop (𝓝 (∫ x, p x * q x * r x)) := by
  have hCp0 : 0 ≤ Cp := (abs_nonneg _).trans (abs_condAvg_le hCp 0 0)
  have hCq0 : 0 ≤ Cq := (abs_nonneg _).trans (abs_condAvg_le hCq 0 0)
  have hCr0 : 0 ≤ Cr := (abs_nonneg _).trans (abs_condAvg_le hCr 0 0)
  have hpqr := integrable_mul_mul hp hq hr hCp hCq
  have hbound : ∀ N : ℕ, ‖triInt p q r (-(N : ℤ)) - ∫ x, p x * q x * r x‖ ≤
      Cq * Cr * (∫ x, |condAvg p (-(N : ℤ)) x - p x|) +
        Cp * Cr * (∫ x, |condAvg q (-(N : ℤ)) x - q x|) +
          Cp * Cq * (∫ x, |condAvg r (-(N : ℤ)) x - r x|) := by
    intro N
    set k : ℤ := -(N : ℤ)
    have hA : Integrable fun x => |condAvg p k x - p x| := ((integrable_condAvg hp k).sub hp).abs
    have hB : Integrable fun x => |condAvg q k x - q x| := ((integrable_condAvg hq k).sub hq).abs
    have hC : Integrable fun x => |condAvg r k x - r x| := ((integrable_condAvg hr k).sub hr).abs
    have hA' : Integrable fun x => Cq * Cr * |condAvg p k x - p x| := hA.const_mul _
    have hB' : Integrable fun x => Cp * Cr * |condAvg q k x - q x| := hB.const_mul _
    have hC' : Integrable fun x => Cp * Cq * |condAvg r k x - r x| := hC.const_mul _
    have hAB' : Integrable fun x => Cq * Cr * |condAvg p k x - p x| +
        Cp * Cr * |condAvg q k x - q x| := hA'.add hB'
    have hD : Integrable fun x => condAvg p k x * condAvg q k x * condAvg r k x -
        p x * q x * r x := (integrable_triple hr hCp hCq k).sub hpqr
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_add hA' hB',
      ← integral_add hAB' hC', Real.norm_eq_abs, triInt,
      ← integral_sub (integrable_triple hr hCp hCq k) hpqr]
    refine abs_integral_le_integral_abs.trans (integral_mono_ae hD.abs (hAB'.add hC') ?_)
    filter_upwards [hCp, hCq] with x hpx hqx
    have hb := abs_condAvg_le hCq k x
    have hc := abs_condAvg_le hCr k x
    have key : condAvg p k x * condAvg q k x * condAvg r k x - p x * q x * r x =
        (condAvg p k x - p x) * condAvg q k x * condAvg r k x +
          p x * (condAvg q k x - q x) * condAvg r k x +
            p x * q x * (condAvg r k x - r x) := by ring
    rw [key]
    refine (abs_add_three _ _ _).trans ?_
    simp only [abs_mul]
    have t1 : |condAvg p k x - p x| * |condAvg q k x| * |condAvg r k x| ≤
        Cq * Cr * |condAvg p k x - p x| := by
      nlinarith [abs_nonneg (condAvg p k x - p x), abs_nonneg (condAvg q k x),
        abs_nonneg (condAvg r k x), mul_le_mul hb hc (abs_nonneg _) hCq0]
    have t2 : |p x| * |condAvg q k x - q x| * |condAvg r k x| ≤
        Cp * Cr * |condAvg q k x - q x| := by
      nlinarith [abs_nonneg (condAvg q k x - q x), abs_nonneg (p x),
        abs_nonneg (condAvg r k x), mul_le_mul hpx hc (abs_nonneg _) hCp0]
    have t3 : |p x| * |q x| * |condAvg r k x - r x| ≤ Cp * Cq * |condAvg r k x - r x| := by
      nlinarith [abs_nonneg (condAvg r k x - r x), abs_nonneg (p x), abs_nonneg (q x),
        mul_le_mul hpx hqx (abs_nonneg _) hCp0]
    linarith
  have hlim := (((tendsto_condAvg_L1 hp).const_mul (Cq * Cr)).add
    ((tendsto_condAvg_L1 hq).const_mul (Cp * Cr))).add ((tendsto_condAvg_L1 hr).const_mul (Cp * Cq))
  simp only [mul_zero, add_zero] at hlim
  exact tendsto_sub_nhds_zero_iff.mp (squeeze_zero_norm hbound hlim)

/-! ### One scale of the telescope -/

/-- `b_I(p) = |I|^{1/2} (⟨p⟩_{I_-} - ⟨p⟩_{I_+}) / 2`. -/
theorem haarCoeff_eq_avgI {p : ℝ → ℝ} (hp : Integrable p) (I : DyadicInterval) :
    haarCoeff p I = Real.sqrt I.length * (avgI p I.left - avgI p I.right) / 2 := by
  have hpt : ∀ x, p x * haar I x = (Real.sqrt I.length)⁻¹ *
      (I.left.toSet.indicator p x - I.right.toSet.indicator p x) := by
    intro x
    by_cases hl : x ∈ I.left.toSet
    · have hr : x ∉ I.right.toSet := Set.disjoint_left.mp I.disjoint_left_right hl
      rw [haar_of_mem_left hl, Set.indicator_of_mem hl, Set.indicator_of_notMem hr]
      ring
    · by_cases hr : x ∈ I.right.toSet
      · rw [haar_of_mem_right hr, Set.indicator_of_mem hr, Set.indicator_of_notMem hl]
        ring
      · have hx : x ∉ I.toSet := by
          rw [I.toSet_eq_union]
          exact fun h => h.elim hl hr
        rw [haar_of_notMem hx, Set.indicator_of_notMem hl, Set.indicator_of_notMem hr]
        ring
  simp only [haarCoeff]
  simp_rw [hpt]
  rw [integral_const_mul, integral_sub (hp.indicator I.left.measurableSet_toSet)
    (hp.indicator I.right.measurableSet_toSet), integral_indicator I.left.measurableSet_toSet,
    integral_indicator I.right.measurableSet_toSet]
  simp only [avgI, I.length_left, I.length_right]
  have h := I.length_pos
  have hs2 : Real.sqrt I.length ^ 2 = I.length := Real.sq_sqrt h.le
  have hs0 : 0 < Real.sqrt I.length := Real.sqrt_pos.mpr h
  field_simp
  rw [hs2]
  ring

theorem avgI_eq_avg_children {p : ℝ → ℝ} (hp : Integrable p) (I : DyadicInterval) :
    avgI p I = (avgI p I.left + avgI p I.right) / 2 := by
  simp only [avgI, I.length_left, I.length_right]
  rw [setIntegral_interval_split hp I]
  field_simp [I.length_pos.ne']

theorem triple_eq_of_mem (p q r : ℝ → ℝ) {I : DyadicInterval} {x : ℝ} (hx : x ∈ I.toSet)
    {k : ℤ} (hk : I.scale = k) :
    condAvg p k x * condAvg q k x * condAvg r k x = avgI p I * avgI q I * avgI r I := by
  subst hk
  rw [condAvg_eq_of_mem p hx, condAvg_eq_of_mem q hx, condAvg_eq_of_mem r hx]

/-- One scale: `∫_I E^{(k-1)}p E^{(k-1)}q E^{(k-1)}r - ∫_I E^{(k)}p E^{(k)}q E^{(k)}r` is the
trilinear term of `I`. -/
theorem integral_interval_triple_step {p q r : ℝ → ℝ} (hp : Integrable p) (hq : Integrable q)
    (hr : Integrable r) {Cp Cq : ℝ} (hCp : ∀ᵐ x, |p x| ≤ Cp) (hCq : ∀ᵐ x, |q x| ≤ Cq)
    (I : DyadicInterval) :
    (∫ x in I.toSet, condAvg p (I.scale - 1) x * condAvg q (I.scale - 1) x *
        condAvg r (I.scale - 1) x) -
      (∫ x in I.toSet, condAvg p I.scale x * condAvg q I.scale x * condAvg r I.scale x) =
      triTerm p q r I := by
  let f := fun x => condAvg p (I.scale - 1) x * condAvg q (I.scale - 1) x *
    condAvg r (I.scale - 1) x
  let f₀ := fun x => condAvg p I.scale x * condAvg q I.scale x * condAvg r I.scale x
  rw [setIntegral_interval_split (f := f) (integrable_triple hr hCp hCq _) I,
    setIntegral_interval_of_eqOn (f := f) (I := I.left)
      (c := avgI p I.left * avgI q I.left * avgI r I.left)
      (fun x hx => triple_eq_of_mem p q r hx rfl),
    setIntegral_interval_of_eqOn (f := f) (I := I.right)
      (c := avgI p I.right * avgI q I.right * avgI r I.right)
      (fun x hx => triple_eq_of_mem p q r hx rfl),
    setIntegral_interval_of_eqOn (f := f₀) (I := I) (c := avgI p I * avgI q I * avgI r I)
      (fun x hx => triple_eq_of_mem p q r hx rfl),
    triTerm, haarCoeff_eq_avgI hp, haarCoeff_eq_avgI hq, haarCoeff_eq_avgI hr,
    avgI_eq_avg_children hp I, avgI_eq_avg_children hq I, avgI_eq_avg_children hr I,
    I.length_left, I.length_right]
  have hs : Real.sqrt I.length * Real.sqrt I.length = I.length :=
    Real.mul_self_sqrt I.length_pos.le
  linear_combination (-(((avgI p I.left - avgI p I.right) / 2) *
      ((avgI q I.left - avgI q I.right) / 2) * ((avgI r I.left + avgI r I.right) / 2) +
    ((avgI p I.left - avgI p I.right) / 2) * ((avgI r I.left - avgI r I.right) / 2) *
      ((avgI q I.left + avgI q I.right) / 2) +
    ((avgI q I.left - avgI q I.right) / 2) * ((avgI r I.left - avgI r I.right) / 2) *
      ((avgI p I.left + avgI p I.right) / 2))) * hs

/-- The trilinear terms of the intervals of length `2^k` sum to `T(k-1) - T(k)`. -/
theorem hasSum_triTerm {p q r : ℝ → ℝ} (hp : Integrable p) (hq : Integrable q)
    (hr : Integrable r) {Cp Cq : ℝ} (hCp : ∀ᵐ x, |p x| ≤ Cp) (hCq : ∀ᵐ x, |q x| ≤ Cq) (k : ℤ) :
    HasSum (fun I : Tile1 k => triTerm p q r I.1) (triInt p q r (k - 1) - triInt p q r k) := by
  have hasSum_T : ∀ k' : ℤ, HasSum (fun I : Tile1 k => ∫ x in I.1.toSet,
      condAvg p k' x * condAvg q k' x * condAvg r k' x) (triInt p q r k') := by
    intro k'
    have h := hasSum_integral_iUnion (fun I : Tile1 k => I.1.measurableSet_toSet)
      (tile1_disjoint k) (integrable_triple hr hCp hCq k').integrableOn
    rwa [iUnion_tile1, Measure.restrict_univ] at h
  have key : ∀ I : Tile1 k, triTerm p q r I.1 =
      (∫ x in I.1.toSet, condAvg p (k - 1) x * condAvg q (k - 1) x * condAvg r (k - 1) x) -
        ∫ x in I.1.toSet, condAvg p k x * condAvg q k x * condAvg r k x := by
    rintro ⟨I, hk⟩
    subst hk
    exact (integral_interval_triple_step hp hq hr hCp hCq I).symm
  rw [show (fun I : Tile1 k => triTerm p q r I.1) = _ from funext key]
  exact (hasSum_T (k - 1)).sub (hasSum_T k)

/-- Summing the scales `-N < k ≤ K` telescopes to `T(-N) - T(K)`. -/
theorem sum_triTerm_eq {p q r : ℝ → ℝ} (hp : Integrable p) (hq : Integrable q)
    (hr : Integrable r) {Cp Cq : ℝ} (hCp : ∀ᵐ x, |p x| ≤ Cp) (hCq : ∀ᵐ x, |q x| ≤ Cq)
    (N K : ℕ) :
    ∑ k ∈ Finset.Ioc (-(N : ℤ)) K, ∑' I : {I : DyadicInterval // I.scale = k}, triTerm p q r I =
      triInt p q r (-(N : ℤ)) - triInt p q r K := by
  rw [Finset.sum_congr rfl fun k _ => (hasSum_triTerm hp hq hr hCp hCq k).tsum_eq]
  have h := sum_Ioc_telescope (fun k => -triInt p q r k) (show -(N : ℤ) ≤ K by omega)
  rw [show ∑ k ∈ Finset.Ioc (-(N : ℤ)) K, (triInt p q r (k - 1) - triInt p q r k) =
      ∑ k ∈ Finset.Ioc (-(N : ℤ)) K, (-triInt p q r k - -triInt p q r (k - 1)) from
    Finset.sum_congr rfl fun k _ => by ring, h]
  ring

/-! ### Lemma 5.12 -/

theorem exists_ae_abs_le {f : ℝ → ℝ} (hf : MemLp f ⊤) : ∃ C, ∀ᵐ x, |f x| ≤ C := by
  refine ⟨(eLpNorm f ⊤ volume).toReal, ?_⟩
  filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := volume)] with x hx
  rw [Real.enorm_eq_ofReal_abs] at hx
  exact (ENNReal.ofReal_le_iff_le_toReal hf.eLpNorm_ne_top).mp
    (hx.trans eLpNormEssSup_le_eLpNorm_top)

/-- Lemma 5.12 (the trilinear identity). -/
theorem trilinear {p q r : ℝ → ℝ} (hp1 : MemLp p 1) (hp : MemLp p ⊤) (hq1 : MemLp q 1)
    (hq : MemLp q ⊤) (hr1 : MemLp r 1) (hr : MemLp r ⊤) :
    Tendsto (fun NK : ℕ × ℕ => ∑ k ∈ Finset.Ioc (-(NK.1 : ℤ)) NK.2,
        ∑' I : {I : DyadicInterval // I.scale = k},
          (haarCoeff p I * haarCoeff q I * avgI r I + haarCoeff p I * haarCoeff r I * avgI q I +
            haarCoeff q I * haarCoeff r I * avgI p I))
      atTop (𝓝 (∫ x, p x * q x * r x)) := by
  have hpi := memLp_one_iff_integrable.mp hp1
  have hqi := memLp_one_iff_integrable.mp hq1
  have hri := memLp_one_iff_integrable.mp hr1
  obtain ⟨Cp, hCp⟩ := exists_ae_abs_le hp
  obtain ⟨Cq, hCq⟩ := exists_ae_abs_le hq
  obtain ⟨Cr, hCr⟩ := exists_ae_abs_le hr
  refine Tendsto.congr (fun NK => (sum_triTerm_eq hpi hqi hri hCp hCq NK.1 NK.2).symm) ?_
  rw [← prod_atTop_atTop_eq]
  have h1 := (tendsto_triInt_neg hpi hqi hri hCp hCq hCr).comp
    (tendsto_fst (f := (atTop : Filter ℕ)) (g := (atTop : Filter ℕ)))
  have h2 := (tendsto_triInt_atTop hpi hri hCp hCq).comp
    (tendsto_snd (f := (atTop : Filter ℕ)) (g := (atTop : Filter ℕ)))
  have h := h1.sub h2
  rw [sub_zero] at h
  exact h

end SFBelow.TwoParameter
