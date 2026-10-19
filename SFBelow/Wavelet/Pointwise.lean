import SFBelow.Wavelet

/-!
# Pointwise bounds for truncated square functions (paper, Lemma 4.18)
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

noncomputable section

namespace SFBelow
namespace WaveletSystem

variable {n : ℕ} {Λ : Type*} [Fintype Λ] (W : WaveletSystem n Λ)

/-- `(S_w f)² = (S_{≤ s₀} f)² + (S_{> s₀} f)²`. -/
theorem sqFunSq_eq_add (s₀ : ℝ) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    W.sqFunSq f x = W.sqFunSqLE s₀ f x + W.sqFunSqGT s₀ f x := by
  simp only [sqFunSq, sqFunSqLE, sqFunSqGT]
  have h := ENNReal.summable.tsum_add_tsum_compl (s := {I : DyadicCube n × Λ | I.1.side ≤ s₀})
    (f := fun I => ENNReal.ofReal (W.coeff f I ^ 2 * W.w I x ^ 2)) ENNReal.summable
  rw [← h]
  congr 1
  exact Equiv.tsum_eq (Equiv.subtypeEquivRight fun I => by simp [not_le])
    (fun I => ENNReal.ofReal (W.coeff f I.1 ^ 2 * W.w I.1 x ^ 2)) |>.symm

end WaveletSystem

end SFBelow

namespace SFBelow
namespace WaveletSystem

variable {n : ℕ} {Λ : Type*} [Fintype Λ] (W : WaveletSystem n Λ)

/-- Minkowski's inequality for `ℝ≥0∞`-valued `tsum`s. -/
theorem g5_Lp_add_le_tsum {ι : Type*} (f g : ι → ℝ≥0∞) {p : ℝ} (hp : 1 ≤ p) :
    (∑' i, (f i + g i) ^ p) ^ (1 / p) ≤
      (∑' i, f i ^ p) ^ (1 / p) + (∑' i, g i ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  set R := (∑' i, f i ^ p) ^ (1 / p) + (∑' i, g i ^ p) ^ (1 / p) with hR
  have key : ∑' i, (f i + g i) ^ p ≤ R ^ p := by
    refine ENNReal.summable.tsum_le_of_sum_le fun s => ?_
    have h1 := ENNReal.Lp_add_le s f g hp
    have h2 : (∑ i ∈ s, f i ^ p) ^ (1 / p) + (∑ i ∈ s, g i ^ p) ^ (1 / p) ≤ R := by
      have hq : (0 : ℝ) ≤ 1 / p := by positivity
      exact add_le_add (ENNReal.rpow_le_rpow (ENNReal.sum_le_tsum s) hq)
        (ENNReal.rpow_le_rpow (ENNReal.sum_le_tsum s) hq)
    have h3 := h1.trans h2
    calc ∑ i ∈ s, (f i + g i) ^ p = ((∑ i ∈ s, (f i + g i) ^ p) ^ (1 / p)) ^ p := by
          rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
      _ ≤ R ^ p := ENNReal.rpow_le_rpow h3 hp0.le
  calc (∑' i, (f i + g i) ^ p) ^ (1 / p) ≤ (R ^ p) ^ (1 / p) :=
        ENNReal.rpow_le_rpow key (by positivity)
    _ = R := by rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]

theorem g5_coeff_sub {A B : Set (Fin n → ℝ)} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAB : A ⊆ B) (hBf : volume B ≠ ∞) (I : DyadicCube n × Λ) :
    W.coeff (A.indicator 1) I =
      W.coeff (B.indicator 1) I - W.coeff ((B \ A).indicator 1) I := by
  have hBA : volume (B \ A) ≠ ∞ := measure_ne_top_of_subset sdiff_subset hBf
  have i1 : Integrable (fun y => B.indicator (1 : (Fin n → ℝ) → ℝ) y * W.w I y) :=
    (memLp_indicator hB hBf 2).integrable_mul (W.memLp_w I 2)
  have i2 : Integrable (fun y => (B \ A).indicator (1 : (Fin n → ℝ) → ℝ) y * W.w I y) :=
    (memLp_indicator (hB.diff hA) hBA 2).integrable_mul (W.memLp_w I 2)
  simp only [coeff]
  rw [← integral_sub i1 i2]
  congr 1
  ext y
  by_cases hyA : y ∈ A
  · have hyB := hAB hyA
    simp [hyA, hyB]
  · by_cases hyB : y ∈ B <;> simp [hyA, hyB]

theorem g5_ofReal_abs_rpow_two (a : ℝ) :
    ENNReal.ofReal |a| ^ (2 : ℝ) = ENNReal.ofReal (a ^ 2) := by
  rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg a) (by norm_num), Real.rpow_two, sq_abs]

/-- Triangle inequality for `S_{≤ s₀}` of indicators. -/
theorem sqrt_sqFunSqLE_le {s₀ : ℝ} {A B : Set (Fin n → ℝ)} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hAB : A ⊆ B) (hBf : volume B ≠ ∞) (x : Fin n → ℝ) :
    W.sqFunSqLE s₀ (A.indicator 1) x ^ (1 / 2 : ℝ) ≤
      W.sqFunSqLE s₀ (B.indicator 1) x ^ (1 / 2 : ℝ) +
        W.sqFunSqLE s₀ ((B \ A).indicator 1) x ^ (1 / 2 : ℝ) := by
  set a : {I : DyadicCube n × Λ // I.1.side ≤ s₀} → ℝ≥0∞ :=
    fun I => ENNReal.ofReal |W.coeff (B.indicator 1) I * W.w I x| with ha_def
  set b : {I : DyadicCube n × Λ // I.1.side ≤ s₀} → ℝ≥0∞ :=
    fun I => ENNReal.ofReal |W.coeff ((B \ A).indicator 1) I * W.w I x| with hb_def
  have ha : ∀ I, a I ^ (2 : ℝ) = ENNReal.ofReal (W.coeff (B.indicator 1) I ^ 2 * W.w I x ^ 2) :=
    fun I => by rw [ha_def, g5_ofReal_abs_rpow_two, mul_pow]
  have hb : ∀ I, b I ^ (2 : ℝ) =
      ENNReal.ofReal (W.coeff ((B \ A).indicator 1) I ^ 2 * W.w I x ^ 2) :=
    fun I => by rw [hb_def, g5_ofReal_abs_rpow_two, mul_pow]
  have hle : ∀ I : {I : DyadicCube n × Λ // I.1.side ≤ s₀},
      ENNReal.ofReal (W.coeff (A.indicator 1) I ^ 2 * W.w I x ^ 2) ≤
      (a I + b I) ^ (2 : ℝ) := by
    intro I
    rw [ha_def, hb_def]
    simp only
    rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), Real.rpow_two]
    apply ENNReal.ofReal_le_ofReal
    rw [W.g5_coeff_sub hA hB hAB hBf I, ← mul_pow]
    set u := W.coeff (B.indicator 1) I.1 * W.w I.1 x
    set v := W.coeff ((B \ A).indicator 1) I.1 * W.w I.1 x
    have e : (W.coeff (B.indicator 1) I.1 - W.coeff ((B \ A).indicator 1) I.1) * W.w I.1 x =
        u - v := by simp only [u, v]; ring
    rw [e, ← sq_abs (u - v)]
    have h1 : |u - v| ≤ |u| + |v| := abs_sub _ _
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have h1 : W.sqFunSqLE s₀ (A.indicator 1) x ≤ ∑' I, (a I + b I) ^ (2 : ℝ) :=
    ENNReal.tsum_le_tsum hle
  calc W.sqFunSqLE s₀ (A.indicator 1) x ^ (1 / 2 : ℝ)
      ≤ (∑' I, (a I + b I) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := ENNReal.rpow_le_rpow h1 (by norm_num)
    _ ≤ (∑' I, a I ^ (2 : ℝ)) ^ (1 / 2 : ℝ) + (∑' I, b I ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
        g5_Lp_add_le_tsum a b (by norm_num)
    _ = _ := by simp only [ha, hb]; rfl

/-- Dyadic cubes are parametrized by scale and position. -/
def g5_equiv : DyadicCube n ≃ ℤ × (Fin n → ℤ) where
  toFun Q := (Q.scale, Q.pos)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem g5_center_norm (m : ℤ) (k : Fin n → ℤ) (x : Fin n → ℝ) :
    ‖x - (⟨m, k⟩ : DyadicCube n).center‖ / (⟨m, k⟩ : DyadicCube n).side =
      ‖(((2 : ℝ) ^ m)⁻¹ • x - fun _ => (1 / 2 : ℝ)) - fun i => (k i : ℝ)‖ := by
  have hs : (0 : ℝ) < 2 ^ m := zpow_pos (by norm_num) m
  have e : x - (⟨m, k⟩ : DyadicCube n).center =
      (2 : ℝ) ^ m • ((((2 : ℝ) ^ m)⁻¹ • x - fun _ => (1 / 2 : ℝ)) - fun i => (k i : ℝ)) := by
    ext i
    simp only [DyadicCube.center, DyadicCube.side, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos hs, DyadicCube.side]
  field_simp

theorem g5_lattice_scale {M : ℝ} (hM : (n : ℝ) < M) : ∃ C, 0 ≤ C ∧ ∀ (m : ℤ) (x : Fin n → ℝ),
    ∑' k : Fin n → ℤ, ENNReal.ofReal ((1 + ‖x - (⟨m, k⟩ : DyadicCube n).center‖ /
      (⟨m, k⟩ : DyadicCube n).side) ^ (-M)) ≤ ENNReal.ofReal C := by
  obtain ⟨C, hC⟩ := lattice_sum_le hM
  refine ⟨max C 0, le_max_right _ _, fun m x => ?_⟩
  simp_rw [g5_center_norm]
  obtain ⟨hs, hle⟩ := hC (((2 : ℝ) ^ m)⁻¹ • x - fun _ => (1 / 2 : ℝ))
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => Real.rpow_nonneg (by positivity) _) hs]
  exact ENNReal.ofReal_le_ofReal (hle.trans (le_max_left _ _))

theorem g5_sum_all {M : ℝ} (hM : (n : ℝ) < M) : ∃ C, 0 ≤ C ∧ ∀ (G : ℤ → ℝ≥0∞) (x : Fin n → ℝ),
    ∑' I : DyadicCube n × Λ, G I.1.scale *
      ENNReal.ofReal ((1 + ‖x - I.1.center‖ / I.1.side) ^ (-M)) ≤
        ENNReal.ofReal C * ∑' m, G m := by
  obtain ⟨C, hC0, hC⟩ := g5_lattice_scale (n := n) hM
  refine ⟨Fintype.card Λ * C, by positivity, fun G x => ?_⟩
  set F : DyadicCube n → ℝ≥0∞ := fun Q =>
    G Q.scale * ENNReal.ofReal ((1 + ‖x - Q.center‖ / Q.side) ^ (-M)) with hF
  calc ∑' I : DyadicCube n × Λ, G I.1.scale *
        ENNReal.ofReal ((1 + ‖x - I.1.center‖ / I.1.side) ^ (-M))
      = ∑' I : DyadicCube n × Λ, F I.1 := rfl
    _ = ∑' Q : DyadicCube n, ∑' _j : Λ, F Q := ENNReal.tsum_prod'
    _ = ∑' Q : DyadicCube n, (Fintype.card Λ : ℝ≥0∞) * F Q := by
        refine tsum_congr fun Q => ?_
        rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = ∑' p : ℤ × (Fin n → ℤ), (Fintype.card Λ : ℝ≥0∞) * F ((g5_equiv (n := n)).symm p) :=
        ((g5_equiv (n := n)).symm.tsum_eq (fun Q => (Fintype.card Λ : ℝ≥0∞) * F Q)).symm
    _ = ∑' m : ℤ, ∑' k : Fin n → ℤ, (Fintype.card Λ : ℝ≥0∞) * F ⟨m, k⟩ := ENNReal.tsum_prod'
    _ = ∑' m : ℤ, (Fintype.card Λ : ℝ≥0∞) * G m * ∑' k : Fin n → ℤ, ENNReal.ofReal
          ((1 + ‖x - (⟨m, k⟩ : DyadicCube n).center‖ / (⟨m, k⟩ : DyadicCube n).side) ^ (-M)) := by
        refine tsum_congr fun m => ?_
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun k => ?_
        simp only [hF]
        ring
    _ ≤ ∑' m : ℤ, (Fintype.card Λ : ℝ≥0∞) * G m * ENNReal.ofReal C :=
        ENNReal.tsum_le_tsum fun m => mul_le_mul_right (hC m x) _
    _ = ENNReal.ofReal (Fintype.card Λ * C) * ∑' m, G m := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ← ENNReal.tsum_mul_left]
        refine tsum_congr fun m => ?_
        ring

/-- Geometric sum over coarse scales. -/
theorem g5_geom_gt {s₀ : ℝ} (hs₀ : 0 < s₀) {k : ℕ} (hk : 1 ≤ k) :
    ∑' m : ℤ, ENNReal.ofReal (if s₀ < (2 : ℝ) ^ m then (((2 : ℝ) ^ m) ^ k)⁻¹ else 0) ≤
      ENNReal.ofReal ((s₀ ^ k)⁻¹ * (1 - ((2 : ℝ) ^ k)⁻¹)⁻¹) := by
  classical
  set m₀ : ℤ := Int.log 2 s₀ with hm₀
  set r : ℝ := ((2 : ℝ) ^ k)⁻¹ with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by
    rw [hr]
    apply inv_lt_one_of_one_lt₀
    exact one_lt_pow₀ (by norm_num) (by omega)
  have hiff : ∀ m : ℤ, s₀ < (2 : ℝ) ^ m ↔ m₀ < m := fun m => by
    have := Int.lt_zpow_iff_log_lt (R := ℝ) (b := 2) (by norm_num) (x := m) hs₀
    simpa using this
  have hsucc : s₀ < (2 : ℝ) ^ (m₀ + 1) := by
    have := Int.lt_zpow_succ_log_self (R := ℝ) (b := 2) (by norm_num) s₀
    simpa using this
  have hpt : ∀ m : ℤ, (if s₀ < (2 : ℝ) ^ m then (((2 : ℝ) ^ m) ^ k)⁻¹ else 0) ≤
      (s₀ ^ k)⁻¹ * (if m₀ < m then r ^ (m - m₀ - 1).toNat else 0) := by
    intro m
    by_cases h : s₀ < (2 : ℝ) ^ m
    · have hm : m₀ < m := (hiff m).1 h
      simp only [h, hm, ↓reduceIte]
      set j := (m - m₀ - 1).toNat with hj
      have hj' : (j : ℤ) = m - m₀ - 1 := by rw [hj]; omega
      have e : (2 : ℝ) ^ m = 2 ^ (m₀ + 1) * 2 ^ j := by
        rw [← zpow_natCast, ← zpow_add₀ (by norm_num), hj']
        congr 1
        ring
      rw [e, mul_pow, mul_inv, ← pow_mul, mul_comm j k, pow_mul, hr, inv_pow]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply inv_anti₀ (by positivity)
      exact pow_le_pow_left₀ hs₀.le hsucc.le k
    · simp only [h, ↓reduceIte]
      have : 0 ≤ (if m₀ < m then r ^ (m - m₀ - 1).toNat else 0) := by
        split_ifs <;> positivity
      positivity
  refine ENNReal.summable.tsum_le_of_sum_le fun S => ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun m _ => by split_ifs <;> positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc ∑ m ∈ S, (if s₀ < (2 : ℝ) ^ m then (((2 : ℝ) ^ m) ^ k)⁻¹ else 0)
      ≤ ∑ m ∈ S, (s₀ ^ k)⁻¹ * (if m₀ < m then r ^ (m - m₀ - 1).toNat else 0) :=
        Finset.sum_le_sum fun m _ => hpt m
    _ = (s₀ ^ k)⁻¹ * ∑ m ∈ S, (if m₀ < m then r ^ (m - m₀ - 1).toNat else 0) := by
        rw [Finset.mul_sum]
    _ ≤ (s₀ ^ k)⁻¹ * (1 - r)⁻¹ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact elem_aux_geom_bound hr0 hr1 S (fun m => m₀ < m) (fun m => (m - m₀ - 1).toNat)
          (by intro a _ b _ ha hb hab; omega)

/-- Geometric sum over fine scales. -/
theorem g5_geom_le {s₀ : ℝ} (hs₀ : 0 < s₀) {k : ℕ} (hk : 1 ≤ k) :
    ∑' m : ℤ, ENNReal.ofReal (if (2 : ℝ) ^ m ≤ s₀ then ((2 : ℝ) ^ m) ^ k else 0) ≤
      ENNReal.ofReal (s₀ ^ k * (1 - ((2 : ℝ) ^ k)⁻¹)⁻¹) := by
  classical
  set m₀ : ℤ := Int.log 2 s₀ with hm₀
  set r : ℝ := ((2 : ℝ) ^ k)⁻¹ with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by
    rw [hr]
    apply inv_lt_one_of_one_lt₀
    exact one_lt_pow₀ (by norm_num) (by omega)
  have hiff : ∀ m : ℤ, (2 : ℝ) ^ m ≤ s₀ ↔ m ≤ m₀ := fun m => by
    have := Int.zpow_le_iff_le_log (R := ℝ) (b := 2) (by norm_num) (x := m) hs₀
    simpa using this
  have hlog : (2 : ℝ) ^ m₀ ≤ s₀ := by
    have := Int.zpow_log_le_self (R := ℝ) (b := 2) (by norm_num) hs₀
    simpa using this
  have hpt : ∀ m : ℤ, (if (2 : ℝ) ^ m ≤ s₀ then ((2 : ℝ) ^ m) ^ k else 0) ≤
      s₀ ^ k * (if m ≤ m₀ then r ^ (m₀ - m).toNat else 0) := by
    intro m
    by_cases h : (2 : ℝ) ^ m ≤ s₀
    · have hm : m ≤ m₀ := (hiff m).1 h
      simp only [h, hm, ↓reduceIte]
      set j := (m₀ - m).toNat with hj
      have hj' : (j : ℤ) = m₀ - m := by rw [hj]; omega
      have e : (2 : ℝ) ^ m = 2 ^ m₀ * (2 ^ j)⁻¹ := by
        rw [← zpow_natCast, ← zpow_neg, ← zpow_add₀ (by norm_num), hj']
        congr 1
        ring
      rw [e, mul_pow, inv_pow, ← pow_mul, mul_comm j k, pow_mul, hr, inv_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hlog k) (by positivity)
    · simp only [h, ↓reduceIte]
      have : 0 ≤ (if m ≤ m₀ then r ^ (m₀ - m).toNat else 0) := by
        split_ifs <;> positivity
      positivity
  refine ENNReal.summable.tsum_le_of_sum_le fun S => ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun m _ => by split_ifs <;> positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc ∑ m ∈ S, (if (2 : ℝ) ^ m ≤ s₀ then ((2 : ℝ) ^ m) ^ k else 0)
      ≤ ∑ m ∈ S, s₀ ^ k * (if m ≤ m₀ then r ^ (m₀ - m).toNat else 0) :=
        Finset.sum_le_sum fun m _ => hpt m
    _ = s₀ ^ k * ∑ m ∈ S, (if m ≤ m₀ then r ^ (m₀ - m).toNat else 0) := by
        rw [Finset.mul_sum]
    _ ≤ s₀ ^ k * (1 - r)⁻¹ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact elem_aux_geom_bound hr0 hr1 S (fun m => m ≤ m₀) (fun m => (m₀ - m).toNat)
          (by intro a _ b _ ha hb hab; omega)

omit [Fintype Λ] in
theorem g5_base_pos (I : DyadicCube n × Λ) (x : Fin n → ℝ) :
    0 < 1 + ‖x - I.1.center‖ / I.1.side :=
  add_pos_of_pos_of_nonneg one_pos (div_nonneg (norm_nonneg _) I.1.side_pos.le)

/-- Decay of `w_I` with a nonnegative constant. -/
theorem g5_decay_w (N : ℝ) : ∃ C, 0 ≤ C ∧ ∀ (I : DyadicCube n × Λ) x,
    |W.w I x| ≤ C * (Real.sqrt (I.1.side ^ n))⁻¹ * (1 + ‖x - I.1.center‖ / I.1.side) ^ (-N) := by
  obtain ⟨C, hC⟩ := W.decay_w N
  refine ⟨max C 0, le_max_right _ _, fun I x => (hC I x).trans ?_⟩
  have h0 : 0 ≤ (Real.sqrt (I.1.side ^ n))⁻¹ * (1 + ‖x - I.1.center‖ / I.1.side) ^ (-N) :=
    mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (Real.rpow_nonneg (g5_base_pos I x).le _)
  calc C * (Real.sqrt (I.1.side ^ n))⁻¹ * (1 + ‖x - I.1.center‖ / I.1.side) ^ (-N)
      = C * ((Real.sqrt (I.1.side ^ n))⁻¹ * (1 + ‖x - I.1.center‖ / I.1.side) ^ (-N)) := by ring
    _ ≤ max C 0 * ((Real.sqrt (I.1.side ^ n))⁻¹ * (1 + ‖x - I.1.center‖ / I.1.side) ^ (-N)) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) h0
    _ = _ := by ring

theorem g5_abs_coeff_indicator_le {C : ℝ} (hC : ∀ (I : DyadicCube n × Λ) x,
      |W.w I x| ≤ C * (Real.sqrt (I.1.side ^ n))⁻¹ *
        (1 + ‖x - I.1.center‖ / I.1.side) ^ (-(0 : ℝ)))
    {E : Set (Fin n → ℝ)} (hE : MeasurableSet E) (hEf : volume E ≠ ∞) (I : DyadicCube n × Λ) :
    |W.coeff (E.indicator 1) I| ≤ (volume E).toReal * (C * (Real.sqrt (I.1.side ^ n))⁻¹) := by
  set K := C * (Real.sqrt (I.1.side ^ n))⁻¹ with hK
  have hint : Integrable (E.indicator fun _ => K) :=
    (integrable_indicator_iff hE).2 (integrableOn_const hEf)
  have hpt : ∀ y, ‖E.indicator (1 : (Fin n → ℝ) → ℝ) y * W.w I y‖ ≤ E.indicator (fun _ => K) y := by
    intro y
    by_cases hy : y ∈ E
    · have := hC I y
      rw [neg_zero, Real.rpow_zero, mul_one] at this
      simpa [hy] using this
    · simp [hy]
  have h := norm_integral_le_of_norm_le hint (Eventually.of_forall hpt)
  rw [integral_indicator_const K hE, smul_eq_mul, measureReal_def, Real.norm_eq_abs] at h
  exact h

theorem g5_sq_rpow (t : ℝ) (ht : 0 ≤ t) (a : ℝ) :
    ((1 + t) ^ (-a)) ^ 2 = (1 + t) ^ (-(2 * a)) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  congr 1
  push_cast
  ring

theorem g5_coarse_term {C₀ C₁ : ℝ} (hC₀ : ∀ (I : DyadicCube n × Λ) x,
      |W.w I x| ≤ C₀ * (Real.sqrt (I.1.side ^ n))⁻¹ *
        (1 + ‖x - I.1.center‖ / I.1.side) ^ (-(0 : ℝ)))
    (hC₁ : ∀ (I : DyadicCube n × Λ) x,
      |W.w I x| ≤ C₁ * (Real.sqrt (I.1.side ^ n))⁻¹ *
        (1 + ‖x - I.1.center‖ / I.1.side) ^ (-(n : ℝ)))
    {E : Set (Fin n → ℝ)} (hE : MeasurableSet E) (hEf : volume E ≠ ∞) (I : DyadicCube n × Λ)
    (x : Fin n → ℝ) :
    W.coeff (E.indicator 1) I ^ 2 * W.w I x ^ 2 ≤
      (C₀ * C₁) ^ 2 * (volume E).toReal ^ 2 * (((2 : ℝ) ^ I.1.scale) ^ (n * 2))⁻¹ *
        (1 + ‖x - I.1.center‖ / I.1.side) ^ (-((2 * n : ℕ) : ℝ)) := by
  have h1 := W.g5_abs_coeff_indicator_le hC₀ hE hEf I
  have h2 := hC₁ I x
  set σ := Real.sqrt (I.1.side ^ n) with hσ
  have hσ0 : 0 < σ := Real.sqrt_pos.mpr (pow_pos I.1.side_pos n)
  have hσ2 : σ ^ 2 = ((2 : ℝ) ^ I.1.scale) ^ n := by
    rw [hσ, Real.sq_sqrt (pow_nonneg I.1.side_pos.le n)]
    rfl
  set t := ‖x - I.1.center‖ / I.1.side with ht
  have ht0 : 0 ≤ t := div_nonneg (norm_nonneg _) I.1.side_pos.le
  set ρ := (1 + t) ^ (-(n : ℝ)) with hρ
  have hρ2 : ρ ^ 2 = (1 + t) ^ (-((2 * n : ℕ) : ℝ)) := by
    rw [hρ, g5_sq_rpow t ht0]
    push_cast
    ring_nf
  have h3 : |W.coeff (E.indicator 1) I * W.w I x| ≤
      ((volume E).toReal * (C₀ * σ⁻¹)) * (C₁ * σ⁻¹ * ρ) := by
    rw [abs_mul]
    exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)
  calc W.coeff (E.indicator 1) I ^ 2 * W.w I x ^ 2
      = |W.coeff (E.indicator 1) I * W.w I x| ^ 2 := by rw [sq_abs, mul_pow]
    _ ≤ (((volume E).toReal * (C₀ * σ⁻¹)) * (C₁ * σ⁻¹ * ρ)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) h3 2
    _ = (C₀ * C₁) ^ 2 * (volume E).toReal ^ 2 * ((σ ^ 2) ^ 2)⁻¹ * ρ ^ 2 := by
        field_simp
    _ = _ := by
        rw [hσ2, hρ2, ← pow_mul]

/-- Lemma 4.18 (i): coarse scales of an indicator. -/
theorem pointwise_coarse : ∃ C' > 0, ∀ s₀ : ℝ, 0 < s₀ → ∀ E : Set (Fin n → ℝ),
    MeasurableSet E → volume E ≠ ∞ → ∀ x, W.sqFunSqGT s₀ (E.indicator 1) x ≤
      ENNReal.ofReal ((C' * (volume E).toReal * s₀ ^ (-(n : ℝ))) ^ 2) := by
  have hn := W.n_pos
  obtain ⟨C₀, -, hC₀⟩ := W.g5_decay_w 0
  obtain ⟨C₁, -, hC₁⟩ := W.g5_decay_w n
  have hM : (n : ℝ) < ((2 * n : ℕ) : ℝ) := by exact_mod_cast (by omega : n < 2 * n)
  obtain ⟨CL, hCL0, hCL⟩ := g5_sum_all (Λ := Λ) hM
  set r : ℝ := ((2 : ℝ) ^ (n * 2))⁻¹ with hr
  have hr1 : r < 1 := by
    rw [hr]
    apply inv_lt_one_of_one_lt₀
    exact one_lt_pow₀ (by norm_num) (by omega)
  have hr1' : 0 ≤ (1 - r)⁻¹ := inv_nonneg.mpr (by linarith)
  set D : ℝ := CL * (C₀ * C₁) ^ 2 * (1 - r)⁻¹ with hD
  have hD0 : 0 ≤ D := by positivity
  refine ⟨Real.sqrt D + 1, by positivity, fun s₀ hs₀ E hE hEf x => ?_⟩
  set a := (volume E).toReal with ha
  set M : ℝ := ((2 * n : ℕ) : ℝ) with hMdef
  set G : ℤ → ℝ≥0∞ := fun m => ENNReal.ofReal ((C₀ * C₁) ^ 2 * a ^ 2) *
    ENNReal.ofReal (if s₀ < (2 : ℝ) ^ m then (((2 : ℝ) ^ m) ^ (n * 2))⁻¹ else 0) with hG
  set H : DyadicCube n × Λ → ℝ≥0∞ := fun J => G J.1.scale *
    ENNReal.ofReal ((1 + ‖x - J.1.center‖ / J.1.side) ^ (-M)) with hH
  have hterm : ∀ I : {I : DyadicCube n × Λ // s₀ < I.1.side},
      ENNReal.ofReal (W.coeff (E.indicator 1) I ^ 2 * W.w I x ^ 2) ≤ H I.1 := by
    intro I
    have h := W.g5_coarse_term hC₀ hC₁ hE hEf I.1 x
    have hs : s₀ < (2 : ℝ) ^ I.1.1.scale := I.2
    simp only [hH, hG, hs, ↓reduceIte]
    rw [← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (C₀ * C₁) ^ 2 * a ^ 2),
      ← ENNReal.ofReal_mul (by positivity :
        (0 : ℝ) ≤ (C₀ * C₁) ^ 2 * a ^ 2 * (((2 : ℝ) ^ I.1.1.scale) ^ (n * 2))⁻¹)]
    exact ENNReal.ofReal_le_ofReal h
  have hgeom := g5_geom_gt hs₀ (k := n * 2) (by omega)
  have hfin : D * a ^ 2 * (s₀ ^ (n * 2))⁻¹ ≤ ((Real.sqrt D + 1) * a * s₀ ^ (-(n : ℝ))) ^ 2 := by
    have hDle : D ≤ (Real.sqrt D + 1) ^ 2 := by
      nlinarith [Real.sq_sqrt hD0, Real.sqrt_nonneg D]
    have e : ((Real.sqrt D + 1) * a * s₀ ^ (-(n : ℝ))) ^ 2 =
        (Real.sqrt D + 1) ^ 2 * a ^ 2 * (s₀ ^ (n * 2))⁻¹ := by
      rw [Real.rpow_neg hs₀.le, Real.rpow_natCast, mul_pow, mul_pow, inv_pow, ← pow_mul]
    rw [e]
    gcongr
  calc W.sqFunSqGT s₀ (E.indicator 1) x
      ≤ ∑' I : {I : DyadicCube n × Λ // s₀ < I.1.side}, H I.1 := ENNReal.tsum_le_tsum hterm
    _ ≤ ∑' J : DyadicCube n × Λ, H J :=
        ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective H
    _ ≤ ENNReal.ofReal CL * ∑' m, G m := hCL G x
    _ = ENNReal.ofReal CL * (ENNReal.ofReal ((C₀ * C₁) ^ 2 * a ^ 2) * ∑' m : ℤ,
          ENNReal.ofReal (if s₀ < (2 : ℝ) ^ m then (((2 : ℝ) ^ m) ^ (n * 2))⁻¹ else 0)) := by
        rw [hG, ENNReal.tsum_mul_left]
    _ ≤ ENNReal.ofReal CL * (ENNReal.ofReal ((C₀ * C₁) ^ 2 * a ^ 2) *
          ENNReal.ofReal ((s₀ ^ (n * 2))⁻¹ * (1 - ((2 : ℝ) ^ (n * 2))⁻¹)⁻¹)) := by
        gcongr
    _ = ENNReal.ofReal (D * a ^ 2 * (s₀ ^ (n * 2))⁻¹) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hCL0]
        congr 1
        rw [hD, ← hr]
        ring
    _ ≤ _ := ENNReal.ofReal_le_ofReal hfin

omit [Fintype Λ] in
theorem g5_integral_comp_smul_sub (f : (Fin n → ℝ) → ℝ) {s : ℝ} (hs : 0 < s) (c : Fin n → ℝ) :
    ∫ x, f (s⁻¹ • (x - c)) = s ^ n * ∫ z, f z := by
  rw [integral_sub_right_eq_self (fun x => f (s⁻¹ • x)) c, Measure.integral_comp_inv_smul,
    Module.finrank_fin_fun, abs_of_pos (pow_pos hs n), smul_eq_mul]

omit [Fintype Λ] in
theorem g5_norm_smul_sub {s : ℝ} (hs : 0 < s) (y c : Fin n → ℝ) :
    ‖s⁻¹ • (y - c)‖ = ‖y - c‖ / s := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs), inv_mul_eq_div]

omit [Fintype Λ] in
theorem g5_integrable_weight {s : ℝ} (hs : 0 < s) (c : Fin n → ℝ) :
    Integrable (fun y : Fin n → ℝ => (1 + ‖y - c‖ / s) ^ (-((n : ℝ) + 1))) := by
  have h0 : Integrable (fun z : Fin n → ℝ => (1 + ‖z‖) ^ (-((n : ℝ) + 1))) :=
    integrable_one_add_norm (by rw [Module.finrank_fin_fun]; linarith)
  have h1 := (h0.comp_smul (inv_ne_zero hs.ne')).comp_sub_right c
  refine h1.congr (Eventually.of_forall fun y => ?_)
  simp only [g5_norm_smul_sub hs]

omit [Fintype Λ] in
theorem g5_integral_weight {s : ℝ} (hs : 0 < s) (c : Fin n → ℝ) :
    ∫ y : Fin n → ℝ, (1 + ‖y - c‖ / s) ^ (-((n : ℝ) + 1)) =
      s ^ n * ∫ z : Fin n → ℝ, (1 + ‖z‖) ^ (-((n : ℝ) + 1)) := by
  rw [← g5_integral_comp_smul_sub (fun z => (1 + ‖z‖) ^ (-((n : ℝ) + 1))) hs c]
  simp only [g5_norm_smul_sub hs]

/-- The constant `∫ (1 + ‖z‖)^{-(n+1)}`. -/
def g5_J (n : ℕ) : ℝ := ∫ z : Fin n → ℝ, (1 + ‖z‖) ^ (-((n : ℝ) + 1))

theorem g5_J_nonneg (n : ℕ) : 0 ≤ g5_J n :=
  integral_nonneg fun z => Real.rpow_nonneg (by positivity) _

theorem g5_abs_coeff_le_of_pointwise {g : (Fin n → ℝ) → ℝ} (I : DyadicCube n × Λ) {A : ℝ}
    (h : ∀ y, |g y * W.w I y| ≤ A * (1 + ‖y - I.1.center‖ / I.1.side) ^ (-((n : ℝ) + 1))) :
    |W.coeff g I| ≤ A * (I.1.side ^ n * g5_J n) := by
  have hint := (g5_integrable_weight I.1.side_pos I.1.center).const_mul A
  have h1 := norm_integral_le_of_norm_le hint
    (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact h y)
  rw [integral_const_mul, g5_integral_weight I.1.side_pos] at h1
  rw [coeff, ← Real.norm_eq_abs]
  exact h1

theorem g5_rpow_le_inv_pow {y z : ℝ} (hy : 0 < y) (hyz : y ≤ z) (k : ℕ) :
    z ^ (-(k : ℝ)) ≤ (y⁻¹) ^ k := by
  calc z ^ (-(k : ℝ)) ≤ y ^ (-(k : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hy hyz (neg_nonpos.mpr (Nat.cast_nonneg k))
    _ = (y⁻¹) ^ k := by rw [Real.rpow_neg hy.le, Real.rpow_natCast, inv_pow]

theorem g5_fine_term {C₁ C₂ : ℝ} (hC₁0 : 0 ≤ C₁) (hC₁ : ∀ (I : DyadicCube n × Λ) x,
      |W.w I x| ≤ C₁ * (Real.sqrt (I.1.side ^ n))⁻¹ *
        (1 + ‖x - I.1.center‖ / I.1.side) ^ (-((3 * n + 1 : ℕ) : ℝ)))
    (hC₂ : ∀ (I : DyadicCube n × Λ) x,
      |W.w I x| ≤ C₂ * (Real.sqrt (I.1.side ^ n))⁻¹ *
        (1 + ‖x - I.1.center‖ / I.1.side) ^ (-((4 * n : ℕ) : ℝ)))
    {g : (Fin n → ℝ) → ℝ} (hg1 : ∀ y, |g y| ≤ 1) {x : Fin n → ℝ} {d : ℝ} (hd : 0 < d)
    (hg0 : ∀ y, dist y x < d → g y = 0) (I : DyadicCube n × Λ) :
    W.coeff g I ^ 2 * W.w I x ^ 2 ≤
      (C₁ * g5_J n * C₂) ^ 2 * (2 * I.1.side / d) ^ (4 * n) *
        (1 + ‖x - I.1.center‖ / I.1.side) ^ (-((4 * n : ℕ) : ℝ)) := by
  have hJ := g5_J_nonneg n
  set s := I.1.side with hs_def
  have hs : 0 < s := I.1.side_pos
  set c := I.1.center with hc_def
  set σ := Real.sqrt (s ^ n) with hσ
  have hσ0 : 0 < σ := Real.sqrt_pos.mpr (pow_pos hs n)
  have hσ2 : σ * σ = s ^ n := Real.mul_self_sqrt (pow_nonneg hs.le n)
  set t := ‖x - c‖ / s with ht
  have ht0 : 0 ≤ t := div_nonneg (norm_nonneg _) hs.le
  set b := (1 + t) ^ (-((4 * n : ℕ) : ℝ)) with hb
  have hb0 : 0 ≤ b := Real.rpow_nonneg (by positivity) _
  have hb1 : b ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (neg_nonpos.mpr (Nat.cast_nonneg _))
  have hw : |W.w I x| ≤ C₂ * σ⁻¹ * b := hC₂ I x
  have hq : 0 < d / (2 * s) := by positivity
  have hq' : (d / (2 * s))⁻¹ = 2 * s / d := inv_div _ _
  -- generic combination
  have key : ∀ a : ℝ, 0 ≤ a → |W.coeff g I| ≤ C₁ * g5_J n * σ * a →
      W.coeff g I ^ 2 * W.w I x ^ 2 ≤ (C₁ * g5_J n * C₂) ^ 2 * (a * b) ^ 2 := by
    intro a ha hca
    have h3 : |W.coeff g I * W.w I x| ≤ (C₁ * g5_J n * σ * a) * (C₂ * σ⁻¹ * b) := by
      rw [abs_mul]
      exact mul_le_mul hca hw (abs_nonneg _) ((abs_nonneg _).trans hca)
    have e : (C₁ * g5_J n * σ * a) * (C₂ * σ⁻¹ * b) = C₁ * g5_J n * C₂ * (a * b) := by
      field_simp
    rw [e] at h3
    calc W.coeff g I ^ 2 * W.w I x ^ 2 = |W.coeff g I * W.w I x| ^ 2 := by rw [sq_abs, mul_pow]
      _ ≤ (C₁ * g5_J n * C₂ * (a * b)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h3 2
      _ = _ := by ring
  -- coefficient bound from a pointwise bound
  have hcoef : ∀ a : ℝ, 0 ≤ a → (∀ y, |g y * W.w I y| ≤
      (C₁ * σ⁻¹ * a) * (1 + ‖y - c‖ / s) ^ (-((n : ℝ) + 1))) →
      |W.coeff g I| ≤ C₁ * g5_J n * σ * a := by
    intro a ha hpt
    have h1 := W.g5_abs_coeff_le_of_pointwise I hpt
    refine h1.trans (le_of_eq ?_)
    rw [← hσ2]
    field_simp
  -- the decay of `w_I` split as `(1+u)^{-2n} (1+u)^{-(n+1)}`
  have hsplit : ∀ y, |W.w I y| ≤ C₁ * σ⁻¹ * (1 + ‖y - c‖ / s) ^ (-((2 * n : ℕ) : ℝ)) *
      (1 + ‖y - c‖ / s) ^ (-((n : ℝ) + 1)) := by
    intro y
    have hpos : 0 < 1 + ‖y - c‖ / s := g5_base_pos I y
    have e : (1 + ‖y - c‖ / s) ^ (-((3 * n + 1 : ℕ) : ℝ)) =
        (1 + ‖y - c‖ / s) ^ (-((2 * n : ℕ) : ℝ)) * (1 + ‖y - c‖ / s) ^ (-((n : ℝ) + 1)) := by
      rw [← Real.rpow_add hpos]
      congr 1
      push_cast
      ring
    have := hC₁ I y
    rw [e] at this
    calc |W.w I y| ≤ C₁ * σ⁻¹ * ((1 + ‖y - c‖ / s) ^ (-((2 * n : ℕ) : ℝ)) *
          (1 + ‖y - c‖ / s) ^ (-((n : ℝ) + 1))) := this
      _ = _ := by ring
  have hgw : ∀ y, |g y * W.w I y| ≤ |W.w I y| := fun y => by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hg1 y)
  rcases lt_or_ge ‖x - c‖ (d / 2) with hxc | hxc
  · -- case 1: `x` is close to the center
    set a := (2 * s / d) ^ (2 * n) with ha
    have ha0 : 0 ≤ a := by positivity
    have hpt : ∀ y, |g y * W.w I y| ≤
        (C₁ * σ⁻¹ * a) * (1 + ‖y - c‖ / s) ^ (-((n : ℝ) + 1)) := by
      intro y
      by_cases hy : g y = 0
      · rw [hy, zero_mul, abs_zero]
        exact mul_nonneg (by positivity) (Real.rpow_nonneg (g5_base_pos I y).le _)
      · have hdy : d ≤ dist y x := not_lt.mp (mt (hg0 y) hy)
        rw [dist_eq_norm] at hdy
        have htri : ‖y - x‖ ≤ ‖y - c‖ + ‖x - c‖ := by
          have := norm_sub_le_norm_sub_add_norm_sub y c x
          rwa [norm_sub_rev c x] at this
        have hyc : d / (2 * s) ≤ 1 + ‖y - c‖ / s := by
          have h1 : d / 2 ≤ ‖y - c‖ := by linarith
          have h2 : d / (2 * s) ≤ ‖y - c‖ / s := by
            rw [div_le_div_iff₀ (by positivity) hs]
            nlinarith
          linarith
        have h2 := g5_rpow_le_inv_pow hq hyc (2 * n)
        rw [hq'] at h2
        calc |g y * W.w I y| ≤ |W.w I y| := hgw y
          _ ≤ C₁ * σ⁻¹ * (1 + ‖y - c‖ / s) ^ (-((2 * n : ℕ) : ℝ)) *
              (1 + ‖y - c‖ / s) ^ (-((n : ℝ) + 1)) := hsplit y
          _ ≤ C₁ * σ⁻¹ * a * (1 + ‖y - c‖ / s) ^ (-((n : ℝ) + 1)) := by
              apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (g5_base_pos I y).le _)
              exact mul_le_mul_of_nonneg_left h2 (by positivity)
    have h := key a ha0 (hcoef a ha0 hpt)
    refine h.trans ?_
    have hb2 : b ^ 2 ≤ b := by nlinarith
    have ha2 : a ^ 2 = (2 * s / d) ^ (4 * n) := by
      rw [ha, ← pow_mul, show 2 * n * 2 = 4 * n by ring]
    calc (C₁ * g5_J n * C₂) ^ 2 * (a * b) ^ 2
        = (C₁ * g5_J n * C₂) ^ 2 * a ^ 2 * b ^ 2 := by ring
      _ = (C₁ * g5_J n * C₂) ^ 2 * (2 * s / d) ^ (4 * n) * b ^ 2 := by rw [ha2]
      _ ≤ (C₁ * g5_J n * C₂) ^ 2 * (2 * s / d) ^ (4 * n) * b :=
          mul_le_mul_of_nonneg_left hb2 (by positivity)
  · -- case 2: `x` is far from the center
    have hpt : ∀ y, |g y * W.w I y| ≤
        (C₁ * σ⁻¹ * 1) * (1 + ‖y - c‖ / s) ^ (-((n : ℝ) + 1)) := by
      intro y
      have hpos : 0 < 1 + ‖y - c‖ / s := g5_base_pos I y
      have hu : 0 ≤ ‖y - c‖ / s := div_nonneg (norm_nonneg _) hs.le
      have h1 : (1 + ‖y - c‖ / s) ^ (-((2 * n : ℕ) : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (neg_nonpos.mpr (Nat.cast_nonneg _))
      calc |g y * W.w I y| ≤ |W.w I y| := hgw y
        _ ≤ C₁ * σ⁻¹ * (1 + ‖y - c‖ / s) ^ (-((2 * n : ℕ) : ℝ)) *
            (1 + ‖y - c‖ / s) ^ (-((n : ℝ) + 1)) := hsplit y
        _ ≤ C₁ * σ⁻¹ * 1 * (1 + ‖y - c‖ / s) ^ (-((n : ℝ) + 1)) := by
            apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hpos.le _)
            exact mul_le_mul_of_nonneg_left h1 (by positivity)
    have h := key 1 zero_le_one (hcoef 1 zero_le_one hpt)
    refine h.trans ?_
    have hxt : d / (2 * s) ≤ 1 + t := by
      have h2 : d / (2 * s) ≤ t := by
        rw [ht, div_le_div_iff₀ (by positivity) hs]
        nlinarith
      linarith
    have hbq : b ≤ (2 * s / d) ^ (4 * n) := by
      have := g5_rpow_le_inv_pow hq hxt (4 * n)
      rwa [hq'] at this
    calc (C₁ * g5_J n * C₂) ^ 2 * (1 * b) ^ 2 = (C₁ * g5_J n * C₂) ^ 2 * b * b := by ring
      _ ≤ (C₁ * g5_J n * C₂) ^ 2 * (2 * s / d) ^ (4 * n) * b := by
          apply mul_le_mul_of_nonneg_right _ hb0
          exact mul_le_mul_of_nonneg_left hbq (by positivity)

/-- Lemma 4.18 (ii): fine scales of a function vanishing near `x`. -/
theorem pointwise_fine : ∃ C' > 0, ∀ g : (Fin n → ℝ) → ℝ, Measurable g →
    (∀ y, |g y| ≤ 1) → ∀ (x : Fin n → ℝ) (d s₀ : ℝ), 0 < s₀ → s₀ ≤ d →
      (∀ y, dist y x < d → g y = 0) →
        W.sqFunSqLE s₀ g x ≤ ENNReal.ofReal ((C' * (s₀ / d) ^ (2 * (n : ℝ))) ^ 2) := by
  have hn := W.n_pos
  obtain ⟨C₁, hC₁0, hC₁⟩ := W.g5_decay_w ((3 * n + 1 : ℕ) : ℝ)
  obtain ⟨C₂, -, hC₂⟩ := W.g5_decay_w ((4 * n : ℕ) : ℝ)
  have hM : (n : ℝ) < ((4 * n : ℕ) : ℝ) := by exact_mod_cast (by omega : n < 4 * n)
  obtain ⟨CL, hCL0, hCL⟩ := g5_sum_all (Λ := Λ) hM
  set r : ℝ := ((2 : ℝ) ^ (4 * n))⁻¹ with hr
  have hr1 : r < 1 := by
    rw [hr]
    apply inv_lt_one_of_one_lt₀
    exact one_lt_pow₀ (by norm_num) (by omega)
  have hr1' : 0 ≤ (1 - r)⁻¹ := inv_nonneg.mpr (by linarith)
  set K : ℝ := (C₁ * g5_J n * C₂) ^ 2 * 2 ^ (4 * n) with hK
  have hK0 : 0 ≤ K := by positivity
  set D : ℝ := CL * K * (1 - r)⁻¹ with hD
  have hD0 : 0 ≤ D := by positivity
  refine ⟨Real.sqrt D + 1, by positivity, fun g _ hg1 x d s₀ hs₀ hsd hg0 => ?_⟩
  have hd : 0 < d := hs₀.trans_le hsd
  set M : ℝ := ((4 * n : ℕ) : ℝ) with hMdef
  set G : ℤ → ℝ≥0∞ := fun m => ENNReal.ofReal (K * (d ^ (4 * n))⁻¹) *
    ENNReal.ofReal (if (2 : ℝ) ^ m ≤ s₀ then ((2 : ℝ) ^ m) ^ (4 * n) else 0) with hG
  set H : DyadicCube n × Λ → ℝ≥0∞ := fun J => G J.1.scale *
    ENNReal.ofReal ((1 + ‖x - J.1.center‖ / J.1.side) ^ (-M)) with hH
  have hterm : ∀ I : {I : DyadicCube n × Λ // I.1.side ≤ s₀},
      ENNReal.ofReal (W.coeff g I ^ 2 * W.w I x ^ 2) ≤ H I.1 := by
    intro I
    have h := W.g5_fine_term hC₁0 hC₁ hC₂ hg1 hd hg0 I.1
    have hs : (2 : ℝ) ^ I.1.1.scale ≤ s₀ := I.2
    simp only [hH, hG, hs, ↓reduceIte]
    rw [← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ K * (d ^ (4 * n))⁻¹),
      ← ENNReal.ofReal_mul (by positivity :
        (0 : ℝ) ≤ K * (d ^ (4 * n))⁻¹ * ((2 : ℝ) ^ I.1.1.scale) ^ (4 * n))]
    apply ENNReal.ofReal_le_ofReal
    refine h.trans (le_of_eq ?_)
    rw [hK, div_pow, mul_pow]
    simp only [DyadicCube.side]
    ring
  have hgeom := g5_geom_le hs₀ (k := 4 * n) (by omega)
  have hfin : D * (s₀ ^ (4 * n) * (d ^ (4 * n))⁻¹) ≤
      ((Real.sqrt D + 1) * (s₀ / d) ^ (2 * (n : ℝ))) ^ 2 := by
    have hDle : D ≤ (Real.sqrt D + 1) ^ 2 := by
      nlinarith [Real.sq_sqrt hD0, Real.sqrt_nonneg D]
    have e : ((Real.sqrt D + 1) * (s₀ / d) ^ (2 * (n : ℝ))) ^ 2 =
        (Real.sqrt D + 1) ^ 2 * (s₀ ^ (4 * n) * (d ^ (4 * n))⁻¹) := by
      have h2n : (2 * (n : ℝ)) = ((2 * n : ℕ) : ℝ) := by push_cast; ring
      rw [h2n, Real.rpow_natCast, mul_pow, ← pow_mul, show 2 * n * 2 = 4 * n by ring, div_pow,
        div_eq_mul_inv]
    rw [e]
    gcongr
  calc W.sqFunSqLE s₀ g x
      ≤ ∑' I : {I : DyadicCube n × Λ // I.1.side ≤ s₀}, H I.1 := ENNReal.tsum_le_tsum hterm
    _ ≤ ∑' J : DyadicCube n × Λ, H J :=
        ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective H
    _ ≤ ENNReal.ofReal CL * ∑' m, G m := hCL G x
    _ = ENNReal.ofReal CL * (ENNReal.ofReal (K * (d ^ (4 * n))⁻¹) * ∑' m : ℤ,
          ENNReal.ofReal (if (2 : ℝ) ^ m ≤ s₀ then ((2 : ℝ) ^ m) ^ (4 * n) else 0)) := by
        rw [hG, ENNReal.tsum_mul_left]
    _ ≤ ENNReal.ofReal CL * (ENNReal.ofReal (K * (d ^ (4 * n))⁻¹) *
          ENNReal.ofReal (s₀ ^ (4 * n) * (1 - ((2 : ℝ) ^ (4 * n))⁻¹)⁻¹)) := by
        gcongr
    _ = ENNReal.ofReal (D * (s₀ ^ (4 * n) * (d ^ (4 * n))⁻¹)) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hCL0]
        congr 1
        rw [hD, ← hr]
        ring
    _ ≤ _ := ENNReal.ofReal_le_ofReal hfin

end WaveletSystem
end SFBelow
