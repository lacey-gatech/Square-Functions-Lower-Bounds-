import SFBelow.TwoParameter.Main

/-!
# The determinant formula (paper, Proposition 5.16(c); blueprint, Chapter 7)

With the cubic profile `φ(x) = x³` the mixed second difference of a rectangle is
`|R| Δ³_R = 9 a_R² q_R - (3/2) |R| t_R det_R`.  Telescoping over boxes of scales gives the
determinant formula `A = |V|/9 + (1/6) ∑_R |R| t_R det_R`.  We prove it when only finitely many
of the terms `t_R det_R` are nonzero, which is the case needed for Example 5.19.  This route
uses the telescoping identity of Lemma 5.6 (for `x³`) in place of the trilinear identity
(Lemma 5.12) used in the paper.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

noncomputable section

namespace SFBelow.TwoParameter

/-- `t_R = (p_ll - p_lr - p_rl + p_rr)/4`, so that `a_R = |R|^{1/2} t_R`. -/
def tR (V : Set (ℝ × ℝ)) (R : Rect) : ℝ :=
  (density V (R.1.left, R.2.left) - density V (R.1.left, R.2.right)
    - density V (R.1.right, R.2.left) + density V (R.1.right, R.2.right)) / 4

/-- `det_R = p_ll p_rr - p_lr p_rl`. -/
def det (V : Set (ℝ × ℝ)) (R : Rect) : ℝ :=
  density V (R.1.left, R.2.left) * density V (R.1.right, R.2.right) -
    density V (R.1.left, R.2.right) * density V (R.1.right, R.2.left)

/-! ### The cubic profile -/

/-- The profile `φ(x) = x³`. -/
def cube (x : ℝ) : ℝ := x ^ 3

theorem isProfile_cube : IsProfile cube := by
  refine ⟨(continuous_pow 3).measurable, fun x hx => ?_⟩
  rw [cube, abs_of_nonneg (pow_nonneg hx.1 3)]
  nlinarith [mul_nonneg (mul_nonneg hx.1 (sub_nonneg.mpr hx.2))
    (by linarith [hx.1] : (0 : ℝ) ≤ 1 + x)]

/-- `|R| Δ³_R = 9 a_R² q_R - (3/2) |R| t_R det_R`. -/
theorem area_mul_DeltaF_cube {V : Set (ℝ × ℝ)} (hV : MeasurableSet V) (hfin : volume V ≠ ∞)
    (R : Rect) :
    R.area * DeltaF cube V R =
      9 * (coeff V R ^ 2 * density V R) - 3 / 2 * (R.area * tR V R * det V R) := by
  obtain ⟨I, J⟩ := R
  rw [coeff_eq hV hfin, mul_pow, Real.sq_sqrt (Rect.area_pos _).le, density_eq_avg4 hV I J]
  simp only [DeltaF, mixedDiffF, cube, tR, det]
  ring

/-! ### Bounds and limits for `Φ³` -/

theorem PhiF_cube_nonneg (V : Set (ℝ × ℝ)) (m k : ℤ) : 0 ≤ PhiF cube V m k :=
  integral_nonneg fun p => pow_nonneg (avg_nonneg V m k p) 3

theorem PhiF_cube_le_volume {V : Set (ℝ × ℝ)} (hV : MeasurableSet V) (hfin : volume V ≠ ∞)
    (m k : ℤ) : PhiF cube V m k ≤ (volume V).toReal := by
  rw [← integral_avg hV m k]
  refine integral_mono (integrable_comp_avg isProfile_cube hV hfin m k)
    (integrable_avg hV hfin m k) fun p => ?_
  exact (le_abs_self _).trans (isProfile_cube.2 _ ⟨avg_nonneg V m k p, avg_le_one V m k p⟩)

theorem PhiF_cube_le {V : Set (ℝ × ℝ)} (hV : MeasurableSet V) (hfin : volume V ≠ ∞) (m k : ℤ) :
    PhiF cube V m k ≤ (volume V).toReal ^ 3 * (((2 : ℝ) ^ m)⁻¹ * ((2 : ℝ) ^ k)⁻¹) ^ 2 := by
  have hpt : ∀ p, cube (avg V m k p) ≤
      ((volume V).toReal / ((2 : ℝ) ^ m * (2 : ℝ) ^ k)) ^ 2 * avg V m k p := fun p => by
    have h0 := avg_nonneg V m k p
    have h2 := pow_le_pow_left₀ h0 (avg_le hfin m k p) 2
    calc cube (avg V m k p) = avg V m k p ^ 2 * avg V m k p := by rw [cube]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h2 h0
  have h1 : (2 : ℝ) ^ m ≠ 0 := zpow_ne_zero _ two_ne_zero
  have h2 : (2 : ℝ) ^ k ≠ 0 := zpow_ne_zero _ two_ne_zero
  calc PhiF cube V m k
      ≤ ∫ p, ((volume V).toReal / ((2 : ℝ) ^ m * (2 : ℝ) ^ k)) ^ 2 * avg V m k p :=
        integral_mono (integrable_comp_avg isProfile_cube hV hfin m k)
          ((integrable_avg hV hfin m k).const_mul _) hpt
    _ = (volume V).toReal ^ 3 * (((2 : ℝ) ^ m)⁻¹ * ((2 : ℝ) ^ k)⁻¹) ^ 2 := by
        rw [integral_const_mul, integral_avg hV]
        field_simp

theorem tendsto_two_zpow_natCast_inv :
    Tendsto (fun n : ℕ => ((2 : ℝ) ^ (n : ℤ))⁻¹) atTop (𝓝 0) := by
  simp only [zpow_natCast]
  exact tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))

theorem tendsto_PhiF_cube_snd {V : Set (ℝ × ℝ)} (hV : MeasurableSet V) (hfin : volume V ≠ ∞)
    (a : ℤ) : Tendsto (fun n : ℕ => PhiF cube V a n) atTop (𝓝 0) := by
  have h := (((tendsto_const_nhds (x := ((2 : ℝ) ^ a)⁻¹)).mul
    tendsto_two_zpow_natCast_inv).pow 2).const_mul ((volume V).toReal ^ 3)
  rw [mul_zero, zero_pow two_ne_zero, mul_zero] at h
  exact squeeze_zero (fun n => PhiF_cube_nonneg V a n) (fun n => PhiF_cube_le hV hfin a n) h

theorem tendsto_PhiF_cube_fst {V : Set (ℝ × ℝ)} (hV : MeasurableSet V) (hfin : volume V ≠ ∞)
    (c : ℤ) : Tendsto (fun n : ℕ => PhiF cube V n c) atTop (𝓝 0) := by
  have h := ((tendsto_two_zpow_natCast_inv.mul
    (tendsto_const_nhds (x := ((2 : ℝ) ^ c)⁻¹))).pow 2).const_mul ((volume V).toReal ^ 3)
  rw [zero_mul, zero_pow two_ne_zero, mul_zero] at h
  exact squeeze_zero (fun n => PhiF_cube_nonneg V n c) (fun n => PhiF_cube_le hV hfin n c) h

theorem tendsto_PhiF_cube_diag {V : Set (ℝ × ℝ)} (hV : MeasurableSet V) (hfin : volume V ≠ ∞) :
    Tendsto (fun n : ℕ => PhiF cube V n n) atTop (𝓝 0) := by
  have h := ((tendsto_two_zpow_natCast_inv.mul tendsto_two_zpow_natCast_inv).pow 2).const_mul
    ((volume V).toReal ^ 3)
  rw [zero_mul, zero_pow two_ne_zero, mul_zero] at h
  exact squeeze_zero (fun n => PhiF_cube_nonneg V n n) (fun n => PhiF_cube_le hV hfin n n) h

theorem PhiF_cube_diag_lower {V : Set (ℝ × ℝ)} (hV : MeasurableSet V) (hfin : volume V ≠ ∞) :
    ∀ ε > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, (volume V).toReal - ε ≤ PhiF cube V (-N) (-N) :=
  PhiF_diag_lower isProfile_cube (continuous_pow 3) (fun x hx => pow_nonneg hx 3)
    (by norm_num [cube]) hV hfin

/-! ### Sums over boxes of scales -/

/-- The rectangles whose scales lie in the box `(a,b] × (c,d]`. -/
def boxSet (a b c d : ℤ) : Set Rect :=
  {R | R.1.scale ∈ Finset.Ioc a b ∧ R.2.scale ∈ Finset.Ioc c d}

theorem sum_box_tsum_tile_eq {f : Rect → ℝ} (hs : Summable f) (a b c d : ℤ) :
    ∑ m ∈ Finset.Ioc a b, ∑ k ∈ Finset.Ioc c d,
      ∑' R : {R : Rect // R.1.scale = m ∧ R.2.scale = k}, f R.1 =
      ∑' R, (boxSet a b c d).indicator f R := by
  classical
  have hsub : ∀ m k : ℤ, ∑' R : {R : Rect // R.1.scale = m ∧ R.2.scale = k}, f R.1 =
      ∑' R, ({R : Rect | R.1.scale = m ∧ R.2.scale = k}.indicator f R) := fun m k =>
    tsum_subtype {R : Rect | R.1.scale = m ∧ R.2.scale = k} f
  have hind : ∀ m k : ℤ,
      Summable fun R => {R : Rect | R.1.scale = m ∧ R.2.scale = k}.indicator f R :=
    fun m k => hs.indicator _
  simp_rw [hsub]
  rw [Finset.sum_congr rfl fun m _ =>
    (Summable.tsum_finsetSum fun k _ => hind m k).symm,
    ← Summable.tsum_finsetSum fun m _ => summable_sum fun k _ => hind m k]
  refine tsum_congr fun R => ?_
  have h1 : ∀ m, ∑ k ∈ Finset.Ioc c d, {R : Rect | R.1.scale = m ∧ R.2.scale = k}.indicator f R =
      if R.1.scale = m then (if R.2.scale ∈ Finset.Ioc c d then f R else 0) else 0 := by
    intro m
    by_cases hm : R.1.scale = m
    · simp only [Set.indicator_apply, Set.mem_ofPred_eq, hm, true_and, ite_true]
      exact Finset.sum_ite_eq (Finset.Ioc c d) R.2.scale (fun _ => f R)
    · simp [hm]
  simp_rw [h1]
  rw [Finset.sum_ite_eq (Finset.Ioc a b) R.1.scale
    (fun _ => if R.2.scale ∈ Finset.Ioc c d then f R else 0)]
  simp only [boxSet, Set.indicator_apply, Set.mem_ofPred_eq]
  rw [ite_and]

theorem exists_scale_bound (s : Finset Rect) :
    ∃ U : ℤ, 0 ≤ U ∧ ∀ R ∈ s, |R.1.scale| ≤ U ∧ |R.2.scale| ≤ U := by
  refine ⟨∑ R ∈ s, (|R.1.scale| + |R.2.scale|),
    Finset.sum_nonneg fun R _ => by positivity, fun R hR => ?_⟩
  have h : |R.1.scale| + |R.2.scale| ≤ ∑ R ∈ s, (|R.1.scale| + |R.2.scale|) :=
    Finset.single_le_sum (f := fun R : Rect => |R.1.scale| + |R.2.scale|)
      (fun R _ => by positivity) hR
  constructor <;> linarith [abs_nonneg R.1.scale, abs_nonneg R.2.scale]

theorem mem_boxSet_of_abs_le {R : Rect} {U a b c d : ℤ} (h1 : |R.1.scale| ≤ U)
    (h2 : |R.2.scale| ≤ U) (ha : a < -U) (hb : U ≤ b) (hc : c < -U) (hd : U ≤ d) :
    R ∈ boxSet a b c d := by
  rw [abs_le] at h1 h2
  simp only [boxSet, Set.mem_ofPred_eq, Finset.mem_Ioc]
  omega

/-! ### The determinant formula -/

/-- Proposition 5.16(c) when only finitely many determinant terms are nonzero:
`∑_R a_R² q_R = |V|/9 + (1/6) ∑_{R ∈ F} |R| t_R det_R`. -/
theorem determinant_formula_finite {V : Set (ℝ × ℝ)} (hV : MeasurableSet V)
    (hfin : volume V ≠ ∞) (F : Finset Rect) (hF : ∀ R ∉ F, tR V R * det V R = 0) :
    ∑' R, coeff V R ^ 2 * density V R =
      (volume V).toReal / 9 + 1 / 6 * ∑ R ∈ F, R.area * tR V R * det V R := by
  obtain ⟨f, hf⟩ : ∃ f : Rect → ℝ, f = fun R => coeff V R ^ 2 * density V R := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : Rect → ℝ, g = fun R => R.area * tR V R * det V R := ⟨_, rfl⟩
  rw [show (fun R => coeff V R ^ 2 * density V R) = f from hf.symm,
    show ∑ R ∈ F, R.area * tR V R * det V R = ∑ R ∈ F, g R by rw [hg]]
  have hf0 : ∀ R, 0 ≤ f R := fun R => by
    rw [hf]
    exact mul_nonneg (sq_nonneg _) (density_nonneg V R)
  have hfs : Summable f := hf ▸ summable_coeff_sq_mul_density hV hfin
  have hg0 : ∀ R ∉ F, g R = 0 := fun R hR => by
    rw [hg]
    change R.area * tR V R * det V R = 0
    rw [mul_assoc, hF R hR, mul_zero]
  have hgs : Summable g := summable_of_ne_finset_zero hg0
  have hD : ∀ R : Rect, R.area * DeltaF cube V R = 9 * f R - 3 / 2 * g R := fun R => by
    rw [hf, hg]
    exact area_mul_DeltaF_cube hV hfin R
  have hDs : Summable fun R : Rect => R.area * DeltaF cube V R := by
    simp_rw [hD]
    exact (hfs.mul_left 9).sub (hgs.mul_left _)
  -- the box identity
  have hbox : ∀ a b c d : ℤ, a < b → c < d →
      9 * ∑' R, (boxSet a b c d).indicator f R - 3 / 2 * ∑' R, (boxSet a b c d).indicator g R =
        PhiF cube V a c - PhiF cube V a d - PhiF cube V b c + PhiF cube V b d := by
    intro a b c d hab hcd
    have h1 := telescopeF isProfile_cube hV hfin hab hcd
    rw [sum_box_tsum_tile_eq hDs] at h1
    rw [← h1, ← (hfs.indicator _).tsum_mul_left, ← (hgs.indicator _).tsum_mul_left,
      ← ((hfs.indicator _).mul_left 9).tsum_sub ((hgs.indicator _).mul_left _)]
    refine tsum_congr fun R => ?_
    by_cases hR : R ∈ boxSet a b c d
    · rw [Set.indicator_of_mem hR, Set.indicator_of_mem hR, Set.indicator_of_mem hR, hD R]
    · rw [Set.indicator_of_notMem hR, Set.indicator_of_notMem hR, Set.indicator_of_notMem hR]
      ring
  have hboxg : ∀ a b c d : ℤ, (∀ R ∈ F, R ∈ boxSet a b c d) →
      ∑' R, (boxSet a b c d).indicator g R = ∑ R ∈ F, g R := by
    intro a b c d hFb
    rw [tsum_eq_sum (s := F) fun R hR => Set.indicator_apply_eq_zero.mpr fun _ => hg0 R hR]
    exact Finset.sum_congr rfl fun R hR => Set.indicator_of_mem (hFb R hR) g
  have hboxf : ∀ a b c d : ℤ, ∑' R, (boxSet a b c d).indicator f R ≤ ∑' R, f R :=
    fun a b c d => Summable.tsum_le_tsum
      (fun R => Set.indicator_le_self' (fun R _ => hf0 R) R) (hfs.indicator _) hfs
  obtain ⟨U, -, hU⟩ := exists_scale_bound F
  -- lower bound: `|V| + (3/2) G ≤ 9 ∑ a_R² q_R`
  have step1 : ∀ a : ℤ, a < -U →
      PhiF cube V a a + 3 / 2 * ∑ R ∈ F, g R ≤ 9 * ∑' R, f R := by
    intro a ha
    have hev : ∀ᶠ n : ℕ in atTop, PhiF cube V a a + 3 / 2 * ∑ R ∈ F, g R ≤
        9 * ∑' R, f R + PhiF cube V a n + PhiF cube V n a := by
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop U,
        tendsto_natCast_atTop_atTop.eventually_gt_atTop a] with n hnU hna
      have hb := hbox a n a n hna hna
      rw [hboxg a n a n fun R hR =>
        mem_boxSet_of_abs_le (hU R hR).1 (hU R hR).2 ha hnU ha hnU] at hb
      have hle := hboxf a n a n
      have h0 := PhiF_cube_nonneg V n n
      linarith
    have hlim : Tendsto (fun n : ℕ => 9 * ∑' R, f R + PhiF cube V a n + PhiF cube V n a) atTop
        (𝓝 (9 * ∑' R, f R + 0 + 0)) :=
      (tendsto_const_nhds.add (tendsto_PhiF_cube_snd hV hfin a)).add
        (tendsto_PhiF_cube_fst hV hfin a)
    rw [add_zero, add_zero] at hlim
    exact ge_of_tendsto hlim hev
  have hlow : (volume V).toReal + 3 / 2 * ∑ R ∈ F, g R ≤ 9 * ∑' R, f R := by
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨N₀, hN₀⟩ := PhiF_cube_diag_lower hV hfin
      (((volume V).toReal + 3 / 2 * ∑ R ∈ F, g R - 9 * ∑' R, f R) / 2) (by linarith)
    have hUle : U ≤ (U.toNat : ℤ) := Int.self_le_toNat U
    have h1 := hN₀ (N₀ + U.toNat + 1) (by omega)
    have h2 := step1 (-((N₀ + U.toNat + 1 : ℕ) : ℤ)) (by push_cast; omega)
    linarith
  -- upper bound: `9 ∑ a_R² q_R ≤ |V| + (3/2) G`
  have hup : 9 * ∑' R, f R ≤ (volume V).toReal + 3 / 2 * ∑ R ∈ F, g R := by
    have hT : ∑' R, f R ≤ ((volume V).toReal + 3 / 2 * ∑ R ∈ F, g R) / 9 := by
      refine hfs.tsum_le_of_sum_le fun s => ?_
      obtain ⟨W, hW0, hW⟩ := exists_scale_bound (s ∪ F)
      have hev : ∀ᶠ n : ℕ in atTop, 9 * ∑ R ∈ s, f R ≤
          (volume V).toReal + 3 / 2 * ∑ R ∈ F, g R + PhiF cube V n n := by
        filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop W] with n hnW
        have hmem : ∀ R ∈ s ∪ F, R ∈ boxSet (-W - 1) n (-W - 1) n := fun R hR =>
          mem_boxSet_of_abs_le (hW R hR).1 (hW R hR).2 (by omega) hnW (by omega) hnW
        have hb := hbox (-W - 1) n (-W - 1) n (by omega) (by omega)
        rw [hboxg _ _ _ _ fun R hR => hmem R (Finset.mem_union_right s hR)] at hb
        have hs_le : ∑ R ∈ s, f R ≤ ∑' R, (boxSet (-W - 1) n (-W - 1) n).indicator f R := by
          rw [← Finset.sum_congr rfl fun R hR =>
            Set.indicator_of_mem (hmem R (Finset.mem_union_left F hR)) f]
          exact (hfs.indicator _).sum_le_tsum s
            (fun R _ => Set.indicator_nonneg (fun R _ => hf0 R) R)
        have h1 := PhiF_cube_le_volume hV hfin (-W - 1) (-W - 1)
        have h2 := PhiF_cube_nonneg V (-W - 1) n
        have h3 := PhiF_cube_nonneg V n (-W - 1)
        linarith
      have hlim : Tendsto (fun n : ℕ =>
          (volume V).toReal + 3 / 2 * ∑ R ∈ F, g R + PhiF cube V n n) atTop
          (𝓝 ((volume V).toReal + 3 / 2 * ∑ R ∈ F, g R + 0)) :=
        tendsto_const_nhds.add (tendsto_PhiF_cube_diag hV hfin)
      rw [add_zero] at hlim
      have h9 := ge_of_tendsto hlim hev
      linarith
    linarith
  linarith

/-- The determinant formula as an identity for `∫_V (S 1_V)²`. -/
theorem lintegral_sqFunSq_of_det_finite {V : Set (ℝ × ℝ)} (hV : MeasurableSet V)
    (hfin : volume V ≠ ∞) (F : Finset Rect) (hF : ∀ R ∉ F, tR V R * det V R = 0) :
    ∫⁻ p in V, sqFunSq V p = ENNReal.ofReal
      ((volume V).toReal / 9 + 1 / 6 * ∑ R ∈ F, R.area * tR V R * det V R) := by
  rw [lintegral_sqFunSq_eq hV hfin, ← ENNReal.ofReal_tsum_of_nonneg
    (fun R => mul_nonneg (sq_nonneg _) (density_nonneg V R))
    (summable_coeff_sq_mul_density hV hfin), determinant_formula_finite hV hfin F hF]

end SFBelow.TwoParameter
