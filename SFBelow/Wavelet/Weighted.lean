import SFBelow.Wavelet.LowerBound
import SFBelow.Wavelet.Pointwise

/-!
# The weighted version (paper, Section 4.4: Lemma 4.19 and Theorem 4.15)
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

noncomputable section

namespace SFBelow

/-- The density window for wavelet stopping cubes. -/
theorem wstopping_window {n : ℕ} {τ : ℝ} (_hτ : 0 < τ) {V : Set (Fin n → ℝ)}
    (_hV : MeasurableSet V) (_hfin : volume V ≠ ∞) {Q : DyadicCube n} (hQ : IsWStopping τ V Q) :
    volume (V ∩ Q.dilate 9) ≤ ENNReal.ofReal (9 ^ n * τ * (3 * Q.side) ^ n) := by
  have hA : ¬ (ENNReal.ofReal (τ * (3 * (Q.ancestor 2).side) ^ n) <
      volume (V ∩ (Q.ancestor 2).dilate 3)) := hQ.2 2 (by norm_num)
  rw [not_lt] at hA
  have hs := Q.side_pos
  calc volume (V ∩ Q.dilate 9) ≤ volume (V ∩ (Q.ancestor 2).dilate 3) :=
        measure_mono (inter_subset_inter_right _ Q.dilate_nine_subset)
    _ ≤ ENNReal.ofReal (τ * (3 * (Q.ancestor 2).side) ^ n) := hA
    _ ≤ ENNReal.ofReal (9 ^ n * τ * (3 * Q.side) ^ n) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [DyadicCube.ancestor_side]
        rcases le_or_gt τ 0 with hτ0 | hτ0
        · have h1 : τ * (3 * (2 ^ 2 * Q.side)) ^ n ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg hτ0 (by positivity)
          have h2 : 9 ^ n * τ * (3 * Q.side) ^ n ≤ 0 := by
            have := mul_nonpos_of_nonneg_of_nonpos (by positivity : (0:ℝ) ≤ 9 ^ n) hτ0
            exact mul_nonpos_of_nonpos_of_nonneg this (by positivity)
          nlinarith [_hτ]
        · have : (3 * (2 ^ 2 * Q.side)) ^ n ≤ 9 ^ n * (3 * Q.side) ^ n := by
            rw [← mul_pow]
            exact pow_le_pow_left₀ (by positivity) (by nlinarith) n
          nlinarith [mul_le_mul_of_nonneg_left this hτ0.le]

/-- Vitali selection for the dilated stopping cubes. -/
theorem vitali_selection {n : ℕ} (𝒬 : Set (DyadicCube n))
    (hb : ∃ M : ℤ, ∀ Q ∈ 𝒬, Q.scale ≤ M) :
    ∃ 𝒮 ⊆ 𝒬, 𝒮.PairwiseDisjoint (fun Q => Q.dilate 9) ∧
      ∀ Q ∈ 𝒬, ∃ Q' ∈ 𝒮, Q.dilate 9 ⊆ Q'.dilate 45 := by
  obtain ⟨M, hM⟩ := hb
  obtain ⟨u, hu, hdisj, hcov⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall
    𝒬 (fun Q => Q.center) (fun Q => 9 * Q.side / 2) (9 * (2 : ℝ) ^ M / 2)
    (fun Q hQ => by
      have : Q.side ≤ (2 : ℝ) ^ M := zpow_le_zpow_right₀ one_le_two (hM Q hQ)
      linarith) 5 (by norm_num)
  refine ⟨u, hu, hdisj, fun Q hQ => ?_⟩
  obtain ⟨Q', hQ', hsub⟩ := hcov Q hQ
  refine ⟨Q', hQ', ?_⟩
  simp only [DyadicCube.dilate]
  convert hsub using 2
  ring

/-- The wavelet stopping cubes cover `V` up to a null set. -/
theorem wstopping_cover {n : ℕ} [NeZero n] {τ : ℝ} (hτ : 0 < τ) (hτ3 : τ < 3 ^ (-(n : ℝ)))
    {V : Set (Fin n → ℝ)} (hV : MeasurableSet V) (hfin : volume V ≠ ∞) :
    volume (V \ ⋃ (Q : DyadicCube n) (_ : IsWStopping τ V Q), Q.toSet) = 0 := by
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  -- bounded scales
  have hbound : ∃ M : ℤ, ∀ Q : DyadicCube n,
      ENNReal.ofReal (τ * (3 * Q.side) ^ n) < volume (V ∩ Q.dilate 3) → Q.scale ≤ M := by
    obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt ((volume V).toReal / τ) (one_lt_two : (1 : ℝ) < 2)
    refine ⟨N, fun Q hQ => ?_⟩
    by_contra h
    rw [not_le] at h
    have h1 : (2 : ℝ) ^ (N : ℤ) ≤ Q.side := zpow_le_zpow_right₀ one_le_two h.le
    rw [zpow_natCast] at h1
    have hs1 : 1 ≤ Q.side := le_trans (one_le_pow₀ one_le_two) h1
    have h2 : Q.side ≤ (3 * Q.side) ^ n := by
      calc Q.side ≤ 3 * Q.side := by linarith
        _ = (3 * Q.side) ^ 1 := (pow_one _).symm
        _ ≤ (3 * Q.side) ^ n := pow_le_pow_right₀ (by linarith) hn
    have h3 : volume (V ∩ Q.dilate 3) ≤ volume V := measure_mono inter_subset_left
    have h4 := hQ.trans_le h3
    rw [← ENNReal.ofReal_toReal hfin, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)] at h4
    rw [div_lt_iff₀ hτ] at hN
    nlinarith
  rw [measure_eq_zero_iff_ae_notMem]
  have hdens := (ae_restrict_iff' hV).mp (ae_tendsto_density_dyadicCube V)
  filter_upwards [hdens] with x hx
  rintro ⟨hxV, hxU⟩
  have hc : ENNReal.ofReal (τ * 3 ^ n) < 1 := by
    rw [ENNReal.ofReal_lt_one]
    have h1 : τ * 3 ^ n < 3 ^ (-(n : ℝ)) * 3 ^ n := by gcongr
    have h2 : (3 : ℝ) ^ (-(n : ℝ)) * 3 ^ n = 1 := by
      rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num), neg_add_cancel, Real.rpow_zero]
    linarith
  obtain ⟨m, hm⟩ := ((tendsto_order.1 (hx hxV)).1 _ hc).exists
  set Q := DyadicCube.containing m x
  have hQ0 : volume Q.toSet ≠ 0 := by
    rw [DyadicCube.volume_toSet]
    exact (ENNReal.ofReal_pos.mpr (pow_pos Q.side_pos n)).ne'
  have hQt : volume Q.toSet ≠ ∞ := by
    rw [DyadicCube.volume_toSet]
    exact ENNReal.ofReal_ne_top
  have hp : ENNReal.ofReal (τ * (3 * Q.side) ^ n) < volume (V ∩ Q.dilate 3) := by
    rw [ENNReal.lt_div_iff_mul_lt (Or.inl hQ0) (Or.inl hQt)] at hm
    calc ENNReal.ofReal (τ * (3 * Q.side) ^ n) = ENNReal.ofReal (τ * 3 ^ n) * volume Q.toSet := by
          rw [DyadicCube.volume_toSet, ← ENNReal.ofReal_mul (by positivity), mul_pow]
          ring_nf
      _ < volume (V ∩ Q.toSet) := hm
      _ ≤ volume (V ∩ Q.dilate 3) := by
          refine measure_mono (inter_subset_inter_right _ ?_)
          refine Q.toSet_subset_closedBall_center.trans (Metric.closedBall_subset_closedBall ?_)
          linarith [Q.side_pos]
  obtain ⟨Q', hQ', hsub⟩ := (DyadicCube.maximal_cover_disjoint _ hbound).1 Q hp
  exact hxU (mem_iUnion₂.mpr ⟨Q', hQ', hsub (DyadicCube.mem_containing m x)⟩)

end SFBelow

namespace SFBelow
namespace WaveletSystem

variable {n : ℕ} {Λ : Type*} [Fintype Λ] (W : WaveletSystem n Λ)

theorem g6a_mono {U U' : ℝ} (hU : W.UniformL4Bound U) (h : U ≤ U') : W.UniformL4Bound U' := by
  intro F ε hε f hf
  exact (hU F ε hε f hf).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal h) _)

theorem g6a_measurable (f : (Fin n → ℝ) → ℝ) : Measurable (W.sqFunSq f) := by
  unfold sqFunSq
  exact Measurable.tsum fun I => (((W.measurable_w I).pow_const 2).const_mul _).ennreal_ofReal

theorem g6a_arith {a b e g : ℝ≥0∞} {η : ℝ} (hη : 0 < η) (h1 : ENNReal.ofReal (η / 4) ≤ a + g)
    (hg : g ≤ ENNReal.ofReal (η / 100)) (he : e ≤ ENNReal.ofReal (η / 100))
    (hs : a ^ (1 / 2 : ℝ) ≤ b ^ (1 / 2 : ℝ) + e ^ (1 / 2 : ℝ)) :
    ENNReal.ofReal (η / 11) ≤ b := by
  by_contra hb
  have hb' : b ≤ ENNReal.ofReal (η / 11) := (not_le.mp hb).le
  have ha : a ≤ 2 * (b + e) := by
    have h2 : a = (a ^ (1 / 2 : ℝ)) ^ (2 : ℝ) := by
      rw [← ENNReal.rpow_mul]; norm_num
    have h3 := ENNReal.rpow_le_rpow hs (by norm_num : (0 : ℝ) ≤ 2)
    have h4 := ENNReal.rpow_add_le_mul_rpow_add_rpow (b ^ (1 / 2 : ℝ)) (e ^ (1 / 2 : ℝ))
      (by norm_num : (1 : ℝ) ≤ 2)
    rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul] at h4
    norm_num at h4
    rw [h2]
    exact h3.trans ((ENNReal.rpow_two _).le.trans h4)
  have key : ENNReal.ofReal (η / 4) ≤ ENNReal.ofReal (2 * (η / 11 + η / 100) + η / 100) := by
    calc ENNReal.ofReal (η / 4) ≤ a + g := h1
      _ ≤ 2 * (b + e) + g := add_le_add_left ha _
      _ ≤ 2 * (ENNReal.ofReal (η / 11) + ENNReal.ofReal (η / 100)) + ENNReal.ofReal (η / 100) := by
          gcongr
      _ = ENNReal.ofReal (2 * (η / 11 + η / 100) + η / 100) := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add (by positivity) (by positivity)]
          norm_num
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at key
  linarith

/-- Cauchy–Schwarz plus the `L⁴` bound. -/
theorem g6a_cs {U : ℝ} (hU : W.UniformL4Bound U) {A : Set (Fin n → ℝ)} (hA : MeasurableSet A)
    (hAf : volume A ≠ ∞) (E : Set (Fin n → ℝ)) :
    (∫⁻ x in E, W.sqFunSq (A.indicator 1) x) ^ 2 ≤ volume E * (ENNReal.ofReal (U ^ 4) * volume A) := by
  have h := lintegral_mul_sq_le (μ := volume.restrict E) (f := fun _ => (1 : ℝ≥0∞))
    (g := W.sqFunSq (A.indicator 1)) aemeasurable_const (W.g6a_measurable _).aemeasurable
  simp only [one_mul, one_pow] at h
  rw [setLIntegral_one] at h
  refine h.trans (mul_le_mul_right ?_ _)
  refine (setLIntegral_le_lintegral _ _).trans ?_
  refine (W.lintegral_sqFunSq_sq_le hU (memLp_indicator hA hAf 2) (memLp_indicator hA hAf 4)).trans ?_
  refine mul_le_mul_right (le_of_eq ?_) _
  rw [← lintegral_indicator_one hA]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ A <;> simp [hx]


theorem g6a_step2 {U η θ τ ℓ : ℝ} (hU : W.UniformL4Bound U) (hU1 : 1 ≤ U) (hη : 0 < η)
    (hθ : 0 ≤ θ) (hθη : θ ≤ η ^ 2 / (64 * 9 ^ n * U ^ 4))
    {Vl Pm : Set (Fin n → ℝ)} (hVl : MeasurableSet Vl) (hPm : MeasurableSet Pm)
    (hVlf : volume Vl ≠ ∞)
    (hlowVl : ENNReal.ofReal η * volume Vl ≤ ∫⁻ x in Vl, W.sqFunSq (Vl.indicator 1) x)
    (hpos : ENNReal.ofReal (τ * ℓ ^ n) < volume Vl)
    (hlayer : volume (Vl \ Pm) ≤ ENNReal.ofReal (4 * θ) * ENNReal.ofReal (9 ^ n * τ * ℓ ^ n)) :
    ENNReal.ofReal (η ^ 2 / (4 * U ^ 4) * τ * ℓ ^ n) ≤
      volume (Vl ∩ Pm ∩ {x | ENNReal.ofReal (η / 4) ≤ W.sqFunSq (Vl.indicator 1) x}) := by
  set f := W.sqFunSq (Vl.indicator 1) with hf_def
  have hfm : Measurable f := W.g6a_measurable _
  set X := volume Vl with hX
  have hX0 : X ≠ 0 := (lt_of_le_of_lt zero_le hpos).ne'
  set Fp := {x | ENNReal.ofReal (η / 4) ≤ f x} with hFp
  have hFpm : MeasurableSet Fp := measurableSet_le measurable_const hfm
  set F := Vl ∩ Pm ∩ Fp with hF
  have hU4 : 0 < U ^ 4 := by positivity
  have h9 : (0 : ℝ) ≤ 9 ^ n := by positivity
  -- layer volume
  have hlay2 : volume (Vl \ Pm) ≤ ENNReal.ofReal (4 * θ * 9 ^ n) * X := by
    calc volume (Vl \ Pm) ≤ ENNReal.ofReal (4 * θ) * ENNReal.ofReal (9 ^ n * τ * ℓ ^ n) := hlayer
      _ = ENNReal.ofReal (4 * θ) * (ENNReal.ofReal (9 ^ n) * ENNReal.ofReal (τ * ℓ ^ n)) := by
          rw [mul_assoc (9 ^ n : ℝ), ENNReal.ofReal_mul h9]
      _ ≤ ENNReal.ofReal (4 * θ) * (ENNReal.ofReal (9 ^ n) * X) := by gcongr
      _ = ENNReal.ofReal (4 * θ * 9 ^ n) * X := by
          rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 4 * θ), mul_assoc]
  -- Cauchy–Schwarz on the layer
  have hcs1 : (∫⁻ x in Vl \ Pm, f x) ^ 2 ≤ (ENNReal.ofReal (η / 4) * X) ^ 2 := by
    calc (∫⁻ x in Vl \ Pm, f x) ^ 2 ≤ volume (Vl \ Pm) * (ENNReal.ofReal (U ^ 4) * X) :=
          W.g6a_cs hU hVl hVlf _
      _ ≤ ENNReal.ofReal (4 * θ * 9 ^ n) * X * (ENNReal.ofReal (U ^ 4) * X) := by gcongr
      _ = ENNReal.ofReal (4 * θ * 9 ^ n * U ^ 4) * X ^ 2 := by
          rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 4 * θ * 9 ^ n)]; ring
      _ ≤ ENNReal.ofReal ((η / 4) ^ 2) * X ^ 2 := by
          gcongr
          have := (le_div_iff₀ (by positivity)).mp hθη
          nlinarith
      _ = (ENNReal.ofReal (η / 4) * X) ^ 2 := by
          rw [ENNReal.ofReal_pow (by positivity)]; ring
  have hlayI : ∫⁻ x in Vl \ Pm, f x ≤ ENNReal.ofReal (η / 4) * X :=
    (ENNReal.pow_le_pow_left_iff two_ne_zero).mp hcs1
  -- small values
  have hsmall : ∫⁻ x in (Vl ∩ Pm) \ Fp, f x ≤ ENNReal.ofReal (η / 4) * X := by
    calc ∫⁻ x in (Vl ∩ Pm) \ Fp, f x ≤ ∫⁻ x in (Vl ∩ Pm) \ Fp, ENNReal.ofReal (η / 4) := by
          refine setLIntegral_mono measurable_const fun x hx => ?_
          exact (not_le.mp hx.2).le
      _ = ENNReal.ofReal (η / 4) * volume ((Vl ∩ Pm) \ Fp) := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal (η / 4) * X :=
          mul_le_mul_right (measure_mono fun x hx => hx.1.1) _
  have hdec1 : ∫⁻ x in Vl, f x = (∫⁻ x in Vl ∩ Pm, f x) + ∫⁻ x in Vl \ Pm, f x :=
    (lintegral_inter_add_sdiff (μ := volume) f Vl hPm).symm
  have hdec2 : ∫⁻ x in Vl ∩ Pm, f x = (∫⁻ x in F, f x) + ∫⁻ x in (Vl ∩ Pm) \ Fp, f x :=
    (lintegral_inter_add_sdiff (μ := volume) f (Vl ∩ Pm) hFpm).symm
  have hmain : ENNReal.ofReal (η / 2) * X ≤ ∫⁻ x in F, f x := by
    have h1 : ENNReal.ofReal (η / 2) * X + ENNReal.ofReal (η / 2) * X ≤
        (∫⁻ x in F, f x) + ENNReal.ofReal (η / 2) * X := by
      calc ENNReal.ofReal (η / 2) * X + ENNReal.ofReal (η / 2) * X = ENNReal.ofReal η * X := by
            rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
        _ ≤ ∫⁻ x in Vl, f x := hlowVl
        _ = (∫⁻ x in F, f x) + (∫⁻ x in (Vl ∩ Pm) \ Fp, f x) + ∫⁻ x in Vl \ Pm, f x := by
            rw [hdec1, hdec2]
        _ ≤ (∫⁻ x in F, f x) + ENNReal.ofReal (η / 4) * X + ENNReal.ofReal (η / 4) * X := by
            gcongr
        _ = (∫⁻ x in F, f x) + ENNReal.ofReal (η / 2) * X := by
            rw [add_assoc, ← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity),
              show η / 4 + η / 4 = η / 2 by ring]
    exact ENNReal.le_of_add_le_add_right (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hVlf) h1
  have hcs2 := W.g6a_cs hU hVl hVlf F
  have h3 : (ENNReal.ofReal (η / 2) * X) ^ 2 ≤ volume F * (ENNReal.ofReal (U ^ 4) * X) :=
    (ENNReal.pow_le_pow_left hmain).trans hcs2
  have hY0 : ENNReal.ofReal (U ^ 4) * X ≠ 0 :=
    mul_ne_zero (by simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact hU4) hX0
  have hYt : ENNReal.ofReal (U ^ 4) * X ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hVlf
  calc ENNReal.ofReal (η ^ 2 / (4 * U ^ 4) * τ * ℓ ^ n)
      = ENNReal.ofReal (η ^ 2 / (4 * U ^ 4)) * ENNReal.ofReal (τ * ℓ ^ n) := by
        rw [mul_assoc, ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal (η ^ 2 / (4 * U ^ 4)) * X := by gcongr
    _ ≤ volume F := by
        rw [← ENNReal.mul_le_mul_iff_left hY0 hYt]
        refine le_trans (le_of_eq ?_) h3
        have : ENNReal.ofReal (η ^ 2 / (4 * U ^ 4)) * ENNReal.ofReal (U ^ 4) =
            ENNReal.ofReal (η / 2) ^ 2 := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_pow (by positivity)]
          congr 1
          rw [div_mul_eq_mul_div, div_eq_iff (by positivity)]; ring
        calc _ = ENNReal.ofReal (η ^ 2 / (4 * U ^ 4)) * ENNReal.ofReal (U ^ 4) * X ^ 2 := by ring
          _ = _ := by rw [this]; ring

theorem g6a_point {η s₀ : ℝ} (hη : 0 < η) {V Vl : Set (Fin n → ℝ)} (hV : MeasurableSet V)
    (hVf : volume V ≠ ∞) (hVl : MeasurableSet Vl) (hsub : Vl ⊆ V) (x : Fin n → ℝ)
    (hx : ENNReal.ofReal (η / 4) ≤ W.sqFunSq (Vl.indicator 1) x)
    (hg : W.sqFunSqGT s₀ (Vl.indicator 1) x ≤ ENNReal.ofReal (η / 100))
    (he : W.sqFunSqLE s₀ ((V \ Vl).indicator 1) x ≤ ENNReal.ofReal (η / 100)) :
    ENNReal.ofReal (η / 11) ≤ W.sqFunSq (V.indicator 1) x := by
  rw [W.sqFunSq_eq_add s₀] at hx ⊢
  have hb := g6a_arith hη hx hg he (W.sqrt_sqFunSqLE_le hVl hV hsub hVf x)
  exact hb.trans le_self_add

/-- Lemma 4.19 (localization at small density). -/
theorem local_lemma {U η : ℝ} (hU : W.UniformL4Bound U) (hη : 0 < η)
    (hlow : ∀ V : Set (Fin n → ℝ), MeasurableSet V → volume V ≠ ∞ →
      ENNReal.ofReal η * volume V ≤ ∫⁻ x in V, W.sqFunSq (V.indicator 1) x) :
    ∃ τ₀ c₁ : ℝ, 0 < τ₀ ∧ τ₀ ≤ 1 ∧ τ₀ < 3 ^ (-(n : ℝ)) ∧ 0 < c₁ ∧
      ∀ τ, 0 < τ → τ ≤ τ₀ → ∀ V : Set (Fin n → ℝ), MeasurableSet V → volume V ≠ ∞ →
        ∀ (c : Fin n → ℝ) (ℓ : ℝ), 0 < ℓ →
          ENNReal.ofReal (τ * ℓ ^ n) < volume (V ∩ Metric.closedBall c (ℓ / 2)) →
          volume (V ∩ Metric.closedBall c (3 * ℓ / 2)) ≤ ENNReal.ofReal (9 ^ n * τ * ℓ ^ n) →
          ∃ F ⊆ V ∩ Metric.closedBall c (3 * ℓ / 2), MeasurableSet F ∧
            ENNReal.ofReal (c₁ * τ * ℓ ^ n) ≤ volume F ∧
            ∀ x ∈ F, ENNReal.ofReal (η / 11) ≤ W.sqFunSq (V.indicator 1) x := by
  have hn : 0 < n := W.n_pos
  set U' := max U 1 with hU'_def
  have hU' : W.UniformL4Bound U' := W.g6a_mono hU (le_max_left _ _)
  have hU'1 : 1 ≤ U' := le_max_right _ _
  obtain ⟨Cc, hCc, hcoarse⟩ := W.pointwise_coarse
  obtain ⟨Cf, hCf, hfine⟩ := W.pointwise_fine
  set θ : ℝ := min (1 / 4) (η ^ 2 / (64 * 9 ^ n * U' ^ 4)) with hθ_def
  have hθpos : 0 < θ := lt_min (by norm_num) (by positivity)
  have hθ14 : θ ≤ 1 / 4 := min_le_left _ _
  have hθη : θ ≤ η ^ 2 / (64 * 9 ^ n * U' ^ 4) := min_le_right _ _
  have hsη : 0 < Real.sqrt η := Real.sqrt_pos.mpr hη
  set κ : ℝ := min 1 (Real.sqrt η / (10 * Cf)) with hκ_def
  have hκpos : 0 < κ := lt_min one_pos (by positivity)
  have hκ1 : κ ≤ 1 := min_le_left _ _
  have hκ2 : κ ≤ Real.sqrt η / (10 * Cf) := min_le_right _ _
  set ε : ℝ := κ * θ with hε_def
  have hεpos : 0 < ε := mul_pos hκpos hθpos
  set τ₀ : ℝ := min (min 1 (ε ^ n * Real.sqrt η / (10 * Cc * 9 ^ n))) (3 ^ (-(n : ℝ)) / 2)
    with hτ₀_def
  have h3pos : (0 : ℝ) < 3 ^ (-(n : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  have hτ₀pos : 0 < τ₀ := lt_min (lt_min one_pos (by positivity)) (by positivity)
  have hτ₀1 : τ₀ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hτ₀2 : τ₀ ≤ ε ^ n * Real.sqrt η / (10 * Cc * 9 ^ n) :=
    (min_le_left _ _).trans (min_le_right _ _)
  have hτ₀3 : τ₀ < 3 ^ (-(n : ℝ)) := (min_le_right _ _).trans_lt (by linarith)
  refine ⟨τ₀, η ^ 2 / (4 * U' ^ 4), hτ₀pos, hτ₀1, hτ₀3, by positivity, ?_⟩
  intro τ hτ hττ₀ V hV hVf c ℓ hℓ hlo hhi
  obtain ⟨lam, hlam1, hlam2, hlayer⟩ := exists_thin_layer V c hℓ hθpos hθ14
  set Vl := V ∩ Metric.closedBall c (lam * ℓ / 2) with hVl_def
  set Pm := Metric.closedBall c ((lam - 2 * θ) * ℓ / 2) with hPm_def
  have hPmm : MeasurableSet Pm := Metric.isClosed_closedBall.measurableSet
  have hVlm : MeasurableSet Vl := hV.inter Metric.isClosed_closedBall.measurableSet
  have hVlsub3 : Vl ⊆ V ∩ Metric.closedBall c (3 * ℓ / 2) :=
    inter_subset_inter_right _ (Metric.closedBall_subset_closedBall (by nlinarith))
  have hPVl : V ∩ Metric.closedBall c (ℓ / 2) ⊆ Vl :=
    inter_subset_inter_right _ (Metric.closedBall_subset_closedBall (by nlinarith))
  have hVlf : volume Vl ≠ ∞ := ((measure_mono inter_subset_left).trans_lt hVf.lt_top).ne
  have hVl_le : volume Vl ≤ ENNReal.ofReal (9 ^ n * τ * ℓ ^ n) := (measure_mono hVlsub3).trans hhi
  have hpos : ENNReal.ofReal (τ * ℓ ^ n) < volume Vl := hlo.trans_le (measure_mono hPVl)
  have hlay' : volume (Vl \ Pm) ≤
      ENNReal.ofReal (4 * θ) * ENNReal.ofReal (9 ^ n * τ * ℓ ^ n) := by
    rw [hVl_def, Set.inter_sdiff_assoc]
    exact hlayer.trans (mul_le_mul_right hhi _)
  set F := Vl ∩ Pm ∩ {x | ENNReal.ofReal (η / 4) ≤ W.sqFunSq (Vl.indicator 1) x} with hF_def
  refine ⟨F, fun x hx => hVlsub3 hx.1.1, ?_, ?_, ?_⟩
  · exact (hVlm.inter hPmm).inter (measurableSet_le measurable_const (W.g6a_measurable _))
  · exact W.g6a_step2 hU' hU'1 hη hθpos.le hθη hVlm hPmm hVlf (hlow Vl hVlm hVlf) hpos hlay'
  · intro x hx
    have hxPm : dist x c ≤ (lam - 2 * θ) * ℓ / 2 := hx.1.2
    have hxS : ENNReal.ofReal (η / 4) ≤ W.sqFunSq (Vl.indicator 1) x := hx.2
    set s₀ := ε * ℓ with hs₀
    have hs₀pos : 0 < s₀ := mul_pos hεpos hℓ
    refine W.g6a_point hη hV hVf hVlm inter_subset_left x hxS (s₀ := s₀) ?_ ?_
    · -- coarse scales
      refine (hcoarse s₀ hs₀pos Vl hVlm hVlf x).trans (ENNReal.ofReal_le_ofReal ?_)
      have hX' : (volume Vl).toReal ≤ 9 ^ n * τ * ℓ ^ n :=
        ENNReal.toReal_le_of_le_ofReal (by positivity) hVl_le
      have hX0 : 0 ≤ (volume Vl).toReal := ENNReal.toReal_nonneg
      have hrp : s₀ ^ (-(n : ℝ)) = (ε ^ n * ℓ ^ n)⁻¹ := by
        rw [Real.rpow_neg hs₀pos.le, Real.rpow_natCast, hs₀, mul_pow]
      rw [hrp]
      have hεℓ : 0 < ε ^ n * ℓ ^ n := by positivity
      have hA : Cc * (volume Vl).toReal * (ε ^ n * ℓ ^ n)⁻¹ ≤ Real.sqrt η / 10 := by
        rw [← div_eq_mul_inv, div_le_iff₀ hεℓ]
        calc Cc * (volume Vl).toReal ≤ Cc * (9 ^ n * τ * ℓ ^ n) := by gcongr
          _ ≤ Cc * (9 ^ n * (ε ^ n * Real.sqrt η / (10 * Cc * 9 ^ n)) * ℓ ^ n) := by
              gcongr; exact hττ₀.trans hτ₀2
          _ = Real.sqrt η / 10 * (ε ^ n * ℓ ^ n) := by field_simp
      have hA0 : 0 ≤ Cc * (volume Vl).toReal * (ε ^ n * ℓ ^ n)⁻¹ := by positivity
      calc (Cc * (volume Vl).toReal * (ε ^ n * ℓ ^ n)⁻¹) ^ 2 ≤ (Real.sqrt η / 10) ^ 2 :=
            pow_le_pow_left₀ hA0 hA 2
        _ = η / 100 := by rw [div_pow, Real.sq_sqrt hη.le]; norm_num
    · -- fine scales
      have hd : 0 < θ * ℓ := mul_pos hθpos hℓ
      have hs₀d : s₀ ≤ θ * ℓ := by
        calc s₀ = κ * (θ * ℓ) := by rw [hs₀, hε_def]; ring
          _ ≤ 1 * (θ * ℓ) := by gcongr
          _ = θ * ℓ := one_mul _
      have hvan : ∀ y, dist y x < θ * ℓ → (V \ Vl).indicator (1 : (Fin n → ℝ) → ℝ) y = 0 := by
        intro y hy
        rw [Set.indicator_of_notMem]
        rintro ⟨hyV, hyVl⟩
        apply hyVl
        refine ⟨hyV, ?_⟩
        rw [Metric.mem_closedBall]
        have := dist_triangle y x c
        nlinarith
      have hgm : Measurable ((V \ Vl).indicator (1 : (Fin n → ℝ) → ℝ)) :=
        measurable_const.indicator (hV.diff hVlm)
      have hgb : ∀ y, |(V \ Vl).indicator (1 : (Fin n → ℝ) → ℝ) y| ≤ 1 := by
        intro y; by_cases hy : y ∈ V \ Vl <;> simp [hy]
      refine (hfine _ hgm hgb x (θ * ℓ) s₀ hs₀pos hs₀d hvan).trans (ENNReal.ofReal_le_ofReal ?_)
      have hratio : s₀ / (θ * ℓ) = κ := by rw [hs₀, hε_def]; field_simp
      rw [hratio]
      have hn1 : (1 : ℝ) ≤ 2 * (n : ℝ) := by
        have : (1 : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      have hk : κ ^ (2 * (n : ℝ)) ≤ κ :=
        (Real.rpow_le_rpow_of_exponent_ge hκpos hκ1 hn1).trans_eq (Real.rpow_one κ)
      have hA : Cf * κ ^ (2 * (n : ℝ)) ≤ Real.sqrt η / 10 := by
        calc Cf * κ ^ (2 * (n : ℝ)) ≤ Cf * κ := by gcongr
          _ ≤ Cf * (Real.sqrt η / (10 * Cf)) := by gcongr
          _ = Real.sqrt η / 10 := by field_simp
      have hA0 : 0 ≤ Cf * κ ^ (2 * (n : ℝ)) := by positivity
      calc (Cf * κ ^ (2 * (n : ℝ))) ^ 2 ≤ (Real.sqrt η / 10) ^ 2 := pow_le_pow_left₀ hA0 hA 2
        _ = η / 100 := by rw [div_pow, Real.sq_sqrt hη.le]; norm_num

end WaveletSystem
end SFBelow

namespace SFBelow
namespace WaveletSystem

variable {n : ℕ} {Λ : Type*} [Fintype Λ] (W : WaveletSystem n Λ)

/-- `A₂` transfer from a set `F ⊆ 9Q` with `|F| ≥ a |3Q|` to the cube `45Q`. -/
theorem g6b_transfer (ω : (Fin n → ℝ) → ℝ≥0∞) (hω : Measurable ω) (h0 : ∀ᵐ x, ω x ≠ 0)
    (htop : ∀ᵐ x, ω x ≠ ∞) (Q : DyadicCube n) {F : Set (Fin n → ℝ)} (hFm : MeasurableSet F)
    (hF : F ⊆ Q.dilate 9) {a : ℝ} (ha : 0 < a)
    (hvol : ENNReal.ofReal (a * (3 * Q.side) ^ n) ≤ volume F) :
    ENNReal.ofReal ((a * (1 / 15) ^ n) ^ 2) * ∫⁻ x in Q.dilate 45, ω x ≤
      A2 ω * ∫⁻ x in F, ω x := by
  have hs := Q.side_pos
  have hr : 0 < 45 * Q.side / 2 := by positivity
  have hsub : F ⊆ Metric.closedBall Q.center (45 * Q.side / 2) := by
    refine hF.trans (Metric.closedBall_subset_closedBall ?_)
    linarith
  have hT := A2_transfer ω hω h0 htop hr hFm hsub
  have hB : volume (Metric.closedBall Q.center (45 * Q.side / 2)) =
      ENNReal.ofReal ((45 * Q.side) ^ n) := by
    rw [Real.volume_pi_closedBall _ hr.le, Fintype.card_fin]
    congr 2
    ring
  rw [hB] at hT
  have hB0 : ENNReal.ofReal ((45 * Q.side) ^ n) ^ 2 ≠ 0 := by
    apply pow_ne_zero
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    positivity
  have hBt : ENNReal.ofReal ((45 * Q.side) ^ n) ^ 2 ≠ ∞ := by
    apply ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hkey : ENNReal.ofReal ((45 * Q.side) ^ n) ^ 2 * ENNReal.ofReal ((a * (1 / 15) ^ n) ^ 2) =
      ENNReal.ofReal (a * (3 * Q.side) ^ n) ^ 2 := by
    rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_pow (by positivity)]
    congr 1
    have : (3 * Q.side) ^ n = (1 / 15) ^ n * (45 * Q.side) ^ n := by
      rw [← mul_pow]
      congr 1
      ring
    rw [this]
    ring
  rw [← ENNReal.mul_le_mul_iff_right hB0 hBt, ← mul_assoc, hkey]
  calc ENNReal.ofReal (a * (3 * Q.side) ^ n) ^ 2 * ∫⁻ x in Q.dilate 45, ω x
      ≤ volume F ^ 2 * ∫⁻ y in Metric.closedBall Q.center (45 * Q.side / 2), ω y := by
        gcongr
        exact le_rfl
    _ ≤ A2 ω * ENNReal.ofReal ((45 * Q.side) ^ n) ^ 2 * ∫⁻ y in F, ω y := hT
    _ = ENNReal.ofReal ((45 * Q.side) ^ n) ^ 2 * (A2 ω * ∫⁻ x in F, ω x) := by ring

/-- Scales of wavelet stopping cubes are bounded above. -/
theorem g6b_scale_bound (hn : 0 < n) {τ : ℝ} (hτ : 0 < τ) {V : Set (Fin n → ℝ)}
    (hfin : volume V ≠ ∞) : ∃ M : ℤ, ∀ Q ∈ {Q : DyadicCube n | IsWStopping τ V Q}, Q.scale ≤ M := by
  refine ⟨⌈(volume V).toReal / τ⌉, fun Q hQ => ?_⟩
  have hs := Q.side_pos
  rcases le_or_gt Q.scale 0 with h | h
  · exact h.trans (Int.ceil_nonneg (div_nonneg ENNReal.toReal_nonneg hτ.le))
  have h1 : ENNReal.ofReal (τ * (3 * Q.side) ^ n) < volume V :=
    hQ.1.trans_le (measure_mono inter_subset_left)
  have h2 : τ * (3 * Q.side) ^ n < (volume V).toReal :=
    (ENNReal.ofReal_lt_iff_lt_toReal (by positivity) hfin).mp h1
  have h2' : (3 * Q.side) ^ n < (volume V).toReal / τ := by
    rw [lt_div_iff₀ hτ]; linarith
  obtain ⟨m, hm⟩ : ∃ m : ℕ, Q.scale = m := ⟨Q.scale.toNat, by omega⟩
  have h3 : (Q.scale : ℝ) < Q.side := by
    have : (m : ℝ) < 2 ^ m := by exact_mod_cast Nat.lt_two_pow_self
    simp only [DyadicCube.side, hm, zpow_natCast]
    exact_mod_cast this
  have h1s : 1 ≤ Q.side := by
    simp only [DyadicCube.side, hm, zpow_natCast]
    exact one_le_pow₀ (by norm_num)
  have h4 : Q.side ≤ (3 * Q.side) ^ n :=
    calc Q.side ≤ 3 * Q.side := by linarith
      _ ≤ (3 * Q.side) ^ n := le_self_pow₀ (by linarith) hn.ne'
  have h5 : (Q.scale : ℝ) ≤ (⌈(volume V).toReal / τ⌉ : ℝ) :=
    (h3.trans_le h4).le.trans (h2'.le.trans (Int.le_ceil _))
  exact_mod_cast h5

/-- Theorem 4.15 (weighted version). -/
theorem weighted_lower_bound :
    ∃ c > 0, ∀ ω : (Fin n → ℝ) → ℝ≥0∞, Measurable ω → (∀ᵐ x, ω x ≠ 0) → (∀ᵐ x, ω x ≠ ∞) →
      A2 ω ≠ ∞ → ∀ V : Set (Fin n → ℝ), MeasurableSet V → volume V ≠ ∞ →
        ENNReal.ofReal c * ∫⁻ x in V, ω x ≤ A2 ω * ∫⁻ x in V, W.sqFunSq (V.indicator 1) x * ω x := by
  have : NeZero n := ⟨W.n_pos.ne'⟩
  obtain ⟨η, hη, hlow⟩ := W.lower_bound
  obtain ⟨U, -, hU⟩ := W.exists_uniformL4Bound
  obtain ⟨τ, c₁, hτ, -, hτ3, hc₁, hloc⟩ := W.local_lemma hU hη hlow
  refine ⟨η / 11 * ((c₁ * τ) * (1 / 15) ^ n) ^ 2, by positivity, ?_⟩
  intro ω hω h0 htop _hA V hV hVfin
  -- the sets `F_Q` from the local lemma
  have hFex : ∀ Q : DyadicCube n, ∃ F : Set (Fin n → ℝ), IsWStopping τ V Q →
      F ⊆ V ∩ Q.dilate 9 ∧ MeasurableSet F ∧
      ENNReal.ofReal (c₁ * τ * (3 * Q.side) ^ n) ≤ volume F ∧
      ∀ x ∈ F, ENNReal.ofReal (η / 11) ≤ W.sqFunSq (V.indicator 1) x := by
    intro Q
    by_cases hQ : IsWStopping τ V Q
    · have hℓ : 0 < 3 * Q.side := by have := Q.side_pos; positivity
      have h9 : Metric.closedBall Q.center (3 * (3 * Q.side) / 2) = Q.dilate 9 := by
        simp only [DyadicCube.dilate]
        congr 1
        ring
      obtain ⟨F, hFsub, hFm, hFvol, hFS⟩ := hloc τ hτ le_rfl V hV hVfin Q.center (3 * Q.side) hℓ
        hQ.1 (by rw [h9]; exact wstopping_window hτ hV hVfin hQ)
      exact ⟨F, fun _ => ⟨h9 ▸ hFsub, hFm, hFvol, hFS⟩⟩
    · exact ⟨∅, fun h => absurd h hQ⟩
  choose F hF using hFex
  obtain ⟨𝒮, h𝒮𝒬, h𝒮disj, h𝒮cov⟩ :=
    vitali_selection {Q : DyadicCube n | IsWStopping τ V Q} (g6b_scale_bound W.n_pos hτ hVfin)
  -- covering of `V` up to a null set
  have hcov : V ⊆ (V \ ⋃ (Q : DyadicCube n) (_ : IsWStopping τ V Q), Q.toSet) ∪
      ⋃ Q : 𝒮, (Q : DyadicCube n).dilate 45 := by
    intro x hx
    by_cases hx' : x ∈ ⋃ (Q : DyadicCube n) (_ : IsWStopping τ V Q), Q.toSet
    · right
      obtain ⟨Q, hQ, hxQ⟩ : ∃ Q : DyadicCube n, IsWStopping τ V Q ∧ x ∈ Q.toSet := by
        simpa using hx'
      obtain ⟨Q', hQ'S, hsub⟩ := h𝒮cov Q hQ
      refine mem_iUnion.2 ⟨⟨Q', hQ'S⟩, hsub ?_⟩
      have h1 := Q.toSet_subset_closedBall_center hxQ
      have hs := Q.side_pos
      exact Metric.closedBall_subset_closedBall (by linarith) h1
    · left
      exact ⟨hx, hx'⟩
  have hstep1 : ∫⁻ x in V, ω x ≤ ∑' Q : 𝒮, ∫⁻ x in (Q : DyadicCube n).dilate 45, ω x := by
    calc ∫⁻ x in V, ω x
        ≤ ∫⁻ x in (V \ ⋃ (Q : DyadicCube n) (_ : IsWStopping τ V Q), Q.toSet) ∪
            ⋃ Q : 𝒮, (Q : DyadicCube n).dilate 45, ω x := lintegral_mono_set hcov
      _ ≤ (∫⁻ x in V \ ⋃ (Q : DyadicCube n) (_ : IsWStopping τ V Q), Q.toSet, ω x) +
            ∫⁻ x in ⋃ Q : 𝒮, (Q : DyadicCube n).dilate 45, ω x := lintegral_union_le _ _ _
      _ = ∫⁻ x in ⋃ Q : 𝒮, (Q : DyadicCube n).dilate 45, ω x := by
          rw [setLIntegral_measure_zero _ _ (wstopping_cover hτ hτ3 hV hVfin), zero_add]
      _ ≤ ∑' Q : 𝒮, ∫⁻ x in (Q : DyadicCube n).dilate 45, ω x := lintegral_iUnion_le _ _
  have hstep2 : ∀ Q : 𝒮, ENNReal.ofReal (η / 11 * ((c₁ * τ) * (1 / 15) ^ n) ^ 2) *
      ∫⁻ x in (Q : DyadicCube n).dilate 45, ω x ≤
      A2 ω * ∫⁻ x in F Q, W.sqFunSq (V.indicator 1) x * ω x := by
    intro Q
    obtain ⟨hFsub, hFm, hFvol, hFS⟩ := hF Q (h𝒮𝒬 Q.2)
    have hT := g6b_transfer ω hω h0 htop (Q : DyadicCube n) hFm (hFsub.trans inter_subset_right)
      (mul_pos hc₁ hτ) hFvol
    calc ENNReal.ofReal (η / 11 * ((c₁ * τ) * (1 / 15) ^ n) ^ 2) *
          ∫⁻ x in (Q : DyadicCube n).dilate 45, ω x
        = ENNReal.ofReal (η / 11) * (ENNReal.ofReal (((c₁ * τ) * (1 / 15) ^ n) ^ 2) *
          ∫⁻ x in (Q : DyadicCube n).dilate 45, ω x) := by
          rw [ENNReal.ofReal_mul (by positivity), mul_assoc]
      _ ≤ ENNReal.ofReal (η / 11) * (A2 ω * ∫⁻ x in F Q, ω x) := by gcongr
      _ = A2 ω * ∫⁻ x in F Q, ENNReal.ofReal (η / 11) * ω x := by
          rw [lintegral_const_mul _ hω]
          ring
      _ ≤ A2 ω * ∫⁻ x in F Q, W.sqFunSq (V.indicator 1) x * ω x := by
          gcongr ?_ * ?_
          · exact le_rfl
          · exact setLIntegral_mono' hFm fun x hx => by gcongr; exact hFS x hx
  have hdisj : Pairwise (Function.onFun Disjoint fun Q : 𝒮 => F Q) := by
    intro Q Q' hne
    have hne' : (Q : DyadicCube n) ≠ Q' := fun h => hne (Subtype.ext h)
    have hd := h𝒮disj Q.2 Q'.2 hne'
    exact hd.mono ((hF Q (h𝒮𝒬 Q.2)).1.trans inter_subset_right)
      ((hF Q' (h𝒮𝒬 Q'.2)).1.trans inter_subset_right)
  have hmeas : ∀ Q : 𝒮, MeasurableSet (F Q) := fun Q => (hF Q (h𝒮𝒬 Q.2)).2.1
  have hsubV : (⋃ Q : 𝒮, F Q) ⊆ V :=
    iUnion_subset fun Q => (hF Q (h𝒮𝒬 Q.2)).1.trans inter_subset_left
  calc ENNReal.ofReal (η / 11 * ((c₁ * τ) * (1 / 15) ^ n) ^ 2) * ∫⁻ x in V, ω x
      ≤ ENNReal.ofReal (η / 11 * ((c₁ * τ) * (1 / 15) ^ n) ^ 2) *
          ∑' Q : 𝒮, ∫⁻ x in (Q : DyadicCube n).dilate 45, ω x := by gcongr
    _ = ∑' Q : 𝒮, ENNReal.ofReal (η / 11 * ((c₁ * τ) * (1 / 15) ^ n) ^ 2) *
          ∫⁻ x in (Q : DyadicCube n).dilate 45, ω x := ENNReal.tsum_mul_left.symm
    _ ≤ ∑' Q : 𝒮, A2 ω * ∫⁻ x in F Q, W.sqFunSq (V.indicator 1) x * ω x :=
        ENNReal.tsum_le_tsum hstep2
    _ = A2 ω * ∑' Q : 𝒮, ∫⁻ x in F Q, W.sqFunSq (V.indicator 1) x * ω x := ENNReal.tsum_mul_left
    _ = A2 ω * ∫⁻ x in ⋃ Q : 𝒮, F Q, W.sqFunSq (V.indicator 1) x * ω x := by
        rw [lintegral_iUnion hmeas hdisj]
    _ ≤ A2 ω * ∫⁻ x in V, W.sqFunSq (V.indicator 1) x * ω x := by
        gcongr ?_ * ?_
        · exact le_rfl
        · exact lintegral_mono_set hsubV

end WaveletSystem
end SFBelow
