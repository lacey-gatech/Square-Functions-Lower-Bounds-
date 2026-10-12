import SFBelow.TwoParameter.Telescope

/-!
# Proof of the two-parameter theorem (paper, Theorem 5.1; blueprint, Section 6.4)
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

noncomputable section

namespace SFBelow.TwoParameter

/-! ### The local bound `|R| Δ_R ≤ (45/8) a_R² √q_R` -/

theorem area_mul_Delta_le {V : Set (ℝ × ℝ)} (hV : MeasurableSet V) (hfin : volume V ≠ ∞)
    (R : Rect) : R.area * Delta V R ≤ 45 / 8 * (coeff V R ^ 2 * Real.sqrt (density V R)) := by
  obtain ⟨I, J⟩ := R
  have hloc := local_inequality (a := density V (I.left, J.left)) (b := density V (I.left, J.right))
    (c := density V (I.right, J.left)) (d := density V (I.right, J.right))
    ⟨density_nonneg _ _, density_le_one _ _⟩ ⟨density_nonneg _ _, density_le_one _ _⟩
    ⟨density_nonneg _ _, density_le_one _ _⟩ ⟨density_nonneg _ _, density_le_one _ _⟩
  rw [← density_eq_avg4 hV I J] at hloc
  have hA := (Rect.area_pos (I, J)).le
  have hsq : coeff V (I, J) ^ 2 = Rect.area (I, J) *
      ((density V (I.left, J.left) - density V (I.left, J.right)
        - density V (I.right, J.left) + density V (I.right, J.right)) / 4) ^ 2 := by
    rw [coeff_eq hV hfin, mul_pow, Real.sq_sqrt hA]
  rw [hsq]
  calc Rect.area (I, J) * Delta V (I, J)
      ≤ Rect.area (I, J) * (45 / 8 * Real.sqrt (density V (I, J)) *
          ((density V (I.left, J.left) - density V (I.left, J.right)
            - density V (I.right, J.left) + density V (I.right, J.right)) / 4) ^ 2) :=
        mul_le_mul_of_nonneg_left hloc hA
    _ = _ := by ring

/-! ### Summability -/

theorem coeff_sq_mul_sqrt_nonneg (V : Set (ℝ × ℝ)) (R : Rect) :
    0 ≤ coeff V R ^ 2 * Real.sqrt (density V R) := mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)

theorem summable_coeff_sq_mul_sqrt {V : Set (ℝ × ℝ)} (hV : MeasurableSet V)
    (hfin : volume V ≠ ∞) : Summable fun R => coeff V R ^ 2 * Real.sqrt (density V R) :=
  Summable.of_nonneg_of_le (coeff_sq_mul_sqrt_nonneg V)
    (fun R => mul_le_of_le_one_right (sq_nonneg _) (Real.sqrt_le_one.mpr (density_le_one V R)))
    (summable_coeff_sq hV hfin)

theorem summable_coeff_sq_mul_density {V : Set (ℝ × ℝ)} (hV : MeasurableSet V)
    (hfin : volume V ≠ ∞) : Summable fun R => coeff V R ^ 2 * density V R :=
  Summable.of_nonneg_of_le (fun R => mul_nonneg (sq_nonneg _) (density_nonneg V R))
    (fun R => mul_le_of_le_one_right (sq_nonneg _) (density_le_one V R))
    (summable_coeff_sq hV hfin)

/-- Summing a nonnegative summable family over the tiles of a box of scales gives at most
its full sum. -/
theorem sum_box_tsum_tile_le {f : Rect → ℝ} (hf : ∀ R, 0 ≤ f R) (hs : Summable f) (a b c d : ℤ) :
    ∑ m ∈ Finset.Ioc a b, ∑ k ∈ Finset.Ioc c d,
      ∑' R : {R : Rect // R.1.scale = m ∧ R.2.scale = k}, f R.1 ≤ ∑' R, f R := by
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
  refine Summable.tsum_le_tsum (fun R => ?_)
    (summable_sum fun m _ => summable_sum fun k _ => hind m k) hs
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
  split_ifs <;> simp [hf R]

/-! ### The box bound and Theorem 5.1 -/

theorem box_bound {V : Set (ℝ × ℝ)} (hV : MeasurableSet V) (hfin : volume V ≠ ∞) {a b c d : ℤ}
    (hab : a < b) (hcd : c < d) :
    Phi V a c - Phi V a d - Phi V b c + Phi V b d ≤
      45 / 8 * (∑' R : Rect, ENNReal.ofReal (coeff V R ^ 2 * Real.sqrt (density V R))).toReal := by
  have hs := summable_coeff_sq_mul_sqrt hV hfin
  have hst : ∀ m k : ℤ, Summable fun R : {R : Rect // R.1.scale = m ∧ R.2.scale = k} =>
      coeff V R.1 ^ 2 * Real.sqrt (density V R.1) := fun m k =>
    hs.comp_injective Subtype.val_injective
  rw [← ENNReal.ofReal_tsum_of_nonneg (coeff_sq_mul_sqrt_nonneg V) hs,
    ENNReal.toReal_ofReal (tsum_nonneg (coeff_sq_mul_sqrt_nonneg V)), ← telescope hV hfin hab hcd]
  calc ∑ m ∈ Finset.Ioc a b, ∑ k ∈ Finset.Ioc c d,
        ∑' R : {R : Rect // R.1.scale = m ∧ R.2.scale = k}, R.1.area * Delta V R.1
      ≤ ∑ m ∈ Finset.Ioc a b, ∑ k ∈ Finset.Ioc c d,
        ∑' R : {R : Rect // R.1.scale = m ∧ R.2.scale = k},
          45 / 8 * (coeff V R.1 ^ 2 * Real.sqrt (density V R.1)) := by
        refine Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun k _ => ?_
        exact Summable.tsum_le_tsum (fun R => area_mul_Delta_le hV hfin R.1)
          (hasSum_area_mul_Delta hV hfin m k).summable ((hst m k).mul_left _)
    _ = 45 / 8 * ∑ m ∈ Finset.Ioc a b, ∑ k ∈ Finset.Ioc c d,
        ∑' R : {R : Rect // R.1.scale = m ∧ R.2.scale = k},
          coeff V R.1 ^ 2 * Real.sqrt (density V R.1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => (hst m k).tsum_mul_left _
    _ ≤ 45 / 8 * ∑' R, coeff V R ^ 2 * Real.sqrt (density V R) :=
        mul_le_mul_of_nonneg_left (sum_box_tsum_tile_le (coeff_sq_mul_sqrt_nonneg V) hs a b c d)
          (by norm_num)

theorem tendsto_Phi_snd {V : Set (ℝ × ℝ)} (hV : MeasurableSet V) (hfin : volume V ≠ ∞) (a : ℤ) :
    Tendsto (fun n : ℕ => Phi V a n) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => -(3 / 2 : ℝ) * ((a : ℝ) + ((n : ℤ) : ℝ))) atTop atBot :=
    Tendsto.const_mul_atTop_of_neg (by norm_num) (tendsto_atTop_add_const_left atTop (a : ℝ)
      (by simpa using tendsto_natCast_atTop_atTop))
  have h2 := ((tendsto_rpow_atBot_of_base_gt_one 2 (by norm_num)).comp h1).const_mul
    ((volume V).toReal ^ (5 / 2 : ℝ))
  rw [mul_zero] at h2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2
    (fun n => (Phi_bounds hV hfin a n).1) (fun n => (Phi_bounds hV hfin a n).2)

theorem tendsto_Phi_fst {V : Set (ℝ × ℝ)} (hV : MeasurableSet V) (hfin : volume V ≠ ∞) (c : ℤ) :
    Tendsto (fun n : ℕ => Phi V n c) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => -(3 / 2 : ℝ) * (((n : ℤ) : ℝ) + (c : ℝ))) atTop atBot :=
    Tendsto.const_mul_atTop_of_neg (by norm_num) (tendsto_atTop_add_const_right atTop (c : ℝ)
      (by simpa using tendsto_natCast_atTop_atTop))
  have h2 := ((tendsto_rpow_atBot_of_base_gt_one 2 (by norm_num)).comp h1).const_mul
    ((volume V).toReal ^ (5 / 2 : ℝ))
  rw [mul_zero] at h2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2
    (fun n => (Phi_bounds hV hfin n c).1) (fun n => (Phi_bounds hV hfin n c).2)

/-- Theorem 5.1, inequality (5.2). -/
theorem sqrt_density_bound {V : Set (ℝ × ℝ)} (hV : MeasurableSet V) (hfin : volume V ≠ ∞) :
    ENNReal.ofReal (8 / 45) * volume V ≤
      ∑' R : Rect, ENNReal.ofReal (coeff V R ^ 2 * Real.sqrt (density V R)) := by
  have hs := summable_coeff_sq_mul_sqrt hV hfin
  have hbox : ∀ a b c d : ℤ, a < b → c < d → Phi V a c - Phi V a d - Phi V b c + Phi V b d ≤
      45 / 8 * ∑' R, coeff V R ^ 2 * Real.sqrt (density V R) := by
    intro a b c d hab hcd
    have h := box_bound hV hfin hab hcd
    rwa [← ENNReal.ofReal_tsum_of_nonneg (coeff_sq_mul_sqrt_nonneg V) hs,
      ENNReal.toReal_ofReal (tsum_nonneg (coeff_sq_mul_sqrt_nonneg V))] at h
  rw [← ENNReal.ofReal_tsum_of_nonneg (coeff_sq_mul_sqrt_nonneg V) hs,
    ← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  set T := ∑' R, coeff V R ^ 2 * Real.sqrt (density V R) with hT
  -- `Φ(a, c) ≤ (45/8) T`: let `b = d = n → ∞` in the box bound
  have hPhi : ∀ a c : ℤ, Phi V a c ≤ 45 / 8 * T := by
    intro a c
    have hev : ∀ᶠ n : ℕ in atTop, Phi V a c ≤ 45 / 8 * T + Phi V a n + Phi V n c := by
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop a,
        tendsto_natCast_atTop_atTop.eventually_gt_atTop c] with n han hcn
      have h := hbox a n c n han hcn
      have h0 := (Phi_bounds hV hfin n n).1
      linarith
    have hlim : Tendsto (fun n : ℕ => 45 / 8 * T + Phi V a n + Phi V n c) atTop
        (𝓝 (45 / 8 * T + 0 + 0)) :=
      (tendsto_const_nhds.add (tendsto_Phi_snd hV hfin a)).add (tendsto_Phi_fst hV hfin c)
    rw [add_zero, add_zero] at hlim
    exact ge_of_tendsto hlim hev
  -- `|V| ≤ (45/8) T`, using Lemma 5.6 (ii)
  by_contra hlt
  have hlt' : 45 / 8 * T < (volume V).toReal := by linarith [not_le.mp hlt]
  obtain ⟨N₀, hN₀⟩ := Phi_diag_lower hV hfin (((volume V).toReal - 45 / 8 * T) / 2)
    (by linarith)
  have h1 := hN₀ N₀ le_rfl
  have h2 := hPhi (-N₀) (-N₀)
  linarith

/-- The arithmetic–geometric mean step `√q ≤ 4/45 + (45/16) q`. -/
theorem sqrt_le_amgm {q : ℝ} (hq : 0 ≤ q) : Real.sqrt q ≤ 4 / 45 + 45 / 16 * q := by
  nlinarith [sq_nonneg (Real.sqrt q - 8 / 45), Real.sq_sqrt hq]

/-- Theorem 5.1, inequality (5.3). -/
theorem lower_bound {V : Set (ℝ × ℝ)} (hV : MeasurableSet V) (hfin : volume V ≠ ∞) :
    ENNReal.ofReal (64 / 2025) * volume V ≤ ∫⁻ p in V, sqFunSq V p := by
  have hX := summable_coeff_sq hV hfin
  have hXle := tsum_coeff_sq_le hV hfin
  have hs1 := summable_coeff_sq_mul_sqrt hV hfin
  have hs2 := summable_coeff_sq_mul_density hV hfin
  have hnn2 : ∀ R, 0 ≤ coeff V R ^ 2 * density V R :=
    fun R => mul_nonneg (sq_nonneg _) (density_nonneg V R)
  -- `(8/45) |V| ≤ ∑ a_R² √q_R` (inequality (5.2))
  have hY : 8 / 45 * (volume V).toReal ≤ ∑' R, coeff V R ^ 2 * Real.sqrt (density V R) := by
    have h := sqrt_density_bound hV hfin
    rw [← ENNReal.ofReal_tsum_of_nonneg (coeff_sq_mul_sqrt_nonneg V) hs1,
      ← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_mul (by norm_num)] at h
    exact (ENNReal.ofReal_le_ofReal_iff (tsum_nonneg (coeff_sq_mul_sqrt_nonneg V))).mp h
  -- AM–GM: `∑ a_R² √q_R ≤ (4/45) ∑ a_R² + (45/16) ∑ a_R² q_R`
  have hY' : ∑' R, coeff V R ^ 2 * Real.sqrt (density V R) ≤
      4 / 45 * ∑' R, coeff V R ^ 2 + 45 / 16 * ∑' R, coeff V R ^ 2 * density V R := by
    rw [← hX.tsum_mul_left, ← hs2.tsum_mul_left, ← (hX.mul_left _).tsum_add (hs2.mul_left _)]
    refine Summable.tsum_le_tsum (fun R => ?_) hs1 ((hX.mul_left _).add (hs2.mul_left _))
    have h := sqrt_le_amgm (density_nonneg V R)
    nlinarith [sq_nonneg (coeff V R)]
  have hZ : 64 / 2025 * (volume V).toReal ≤ ∑' R, coeff V R ^ 2 * density V R := by
    linarith
  rw [lintegral_sqFunSq_eq hV hfin, ← ENNReal.ofReal_tsum_of_nonneg hnn2 hs2,
    ← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal hZ

end SFBelow.TwoParameter
