import SFBelow.Heat

/-!
# The heat kernel on `ℝ` (Section 6)

Derivatives, bounds and the heat equation for `h_s(x) = s^{-1/2} gauss(x/√s)`.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal Real ContDiff

noncomputable section

namespace SFBelow
namespace Heat

theorem h1_gauss_contDiff : ContDiff ℝ ∞ gauss := by
  unfold gauss; fun_prop

theorem h1_hasDerivAt_g (k : ℕ) (y : ℝ) :
    HasDerivAt (iteratedDeriv k gauss) (iteratedDeriv (k + 1) gauss y) y := by
  rw [iteratedDeriv_succ]
  exact (((contDiff_infty.mp h1_gauss_contDiff (k + 1)).differentiable_iteratedDeriv' k) y).hasDerivAt

theorem h1_continuous_g (k : ℕ) : Continuous (iteratedDeriv k gauss) :=
  (contDiff_infty.mp h1_gauss_contDiff k).continuous_iteratedDeriv' k

theorem h1_gauss_pos (y : ℝ) : 0 < gauss y := by
  unfold gauss; positivity

theorem h1_hasDerivAt_gauss (y : ℝ) : HasDerivAt gauss (-(y / 2) * gauss y) y := by
  unfold gauss
  have h1 : HasDerivAt (fun y : ℝ => -(y ^ 2) / 4) (-(2 * y) / 4) y := by
    have := ((hasDerivAt_pow 2 y).neg).div_const 4
    simpa using this
  have h2 := (h1.exp).const_mul ((4 * π) ^ (-(1 / 2 : ℝ)))
  convert h2 using 1
  ring

theorem h1_g_one (y : ℝ) : iteratedDeriv 1 gauss y = -(y / 2) * gauss y := by
  rw [iteratedDeriv_one]; exact (h1_hasDerivAt_gauss y).deriv

theorem h1_g_rec (k : ℕ) (y : ℝ) :
    iteratedDeriv (k + 2) gauss y =
      -(1 / 2) * (y * iteratedDeriv (k + 1) gauss y + (k + 1) * iteratedDeriv k gauss y) := by
  induction k generalizing y with
  | zero =>
    have hf : iteratedDeriv 1 gauss = fun y => -(y / 2) * gauss y := funext h1_g_one
    have hd : HasDerivAt (fun y => -(y / 2) * gauss y)
        (-(1 / 2) * gauss y + -(y / 2) * (-(y / 2) * gauss y)) y := by
      exact (((hasDerivAt_id y).div_const 2).neg.mul (h1_hasDerivAt_gauss y)).congr_deriv
        (by simp)
    have := h1_hasDerivAt_g 1 y
    rw [hf] at this
    rw [this.unique hd, iteratedDeriv_zero, hf]
    simp; ring
  | succ k ih =>
    have hf : iteratedDeriv (k + 2) gauss = fun y =>
        -(1 / 2) * (y * iteratedDeriv (k + 1) gauss y + (k + 1) * iteratedDeriv k gauss y) :=
      funext ih
    have hd : HasDerivAt (fun y =>
        -(1 / 2) * (y * iteratedDeriv (k + 1) gauss y + (k + 1) * iteratedDeriv k gauss y))
        (-(1 / 2) * ((1 * iteratedDeriv (k + 1) gauss y + y * iteratedDeriv (k + 2) gauss y) +
          (k + 1) * iteratedDeriv (k + 1) gauss y)) y := by
      exact ((((hasDerivAt_id y).mul (h1_hasDerivAt_g (k + 1) y)).add
        ((h1_hasDerivAt_g k y).const_mul ((k : ℝ) + 1))).const_mul (-(1 / 2 : ℝ))).congr_deriv
        (by simp)
    have := h1_hasDerivAt_g (k + 2) y
    rw [hf] at this
    rw [show k + 1 + 2 = k + 2 + 1 from rfl, this.unique hd]
    push_cast; ring

/-- Hermite structure: `gauss^{(k)} = p_k · gauss`. -/
theorem h1_g_poly (k : ℕ) : ∃ p : Polynomial ℝ, ∀ y, iteratedDeriv k gauss y = p.eval y * gauss y := by
  induction k with
  | zero => exact ⟨1, fun y => by simp⟩
  | succ k ih =>
    obtain ⟨p, hp⟩ := ih
    refine ⟨p.derivative - Polynomial.C (1 / 2) * Polynomial.X * p, fun y => ?_⟩
    have hf : iteratedDeriv k gauss = fun y => p.eval y * gauss y := funext hp
    have hd : HasDerivAt (fun y => p.eval y * gauss y)
        (p.derivative.eval y * gauss y + p.eval y * (-(y / 2) * gauss y)) y :=
      (p.hasDerivAt y).mul (h1_hasDerivAt_gauss y)
    have := h1_hasDerivAt_g k y
    rw [hf] at this
    rw [this.unique hd]
    simp; ring


theorem heat_eq {s : ℝ} (hs : 0 < s) (x : ℝ) :
    heat s x = (4 * π * s) ^ (-(1 / 2 : ℝ)) * Real.exp (-(x ^ 2) / (4 * s)) := by
  simp only [heat, heatD, iteratedDeriv_zero, gauss]
  rw [Real.mul_rpow (by positivity) hs.le, div_pow, Real.sq_sqrt hs.le]
  have : -(((0:ℕ):ℝ) + 1) / 2 = -(1/2 : ℝ) := by norm_num
  rw [this]
  have h2 : -(x ^ 2 / s) / 4 = -(x ^ 2) / (4 * s) := by field_simp
  rw [h2]; ring

theorem heat_pos {s : ℝ} (hs : 0 < s) (x : ℝ) : 0 < heat s x := by
  rw [heat_eq hs]; positivity

theorem heat_even (s x : ℝ) : heat s (-x) = heat s x := by
  simp only [heat, heatD, iteratedDeriv_zero, gauss, neg_div, neg_sq]

theorem heat_le {s : ℝ} (hs : 0 < s) (x : ℝ) :
    heat s x ≤ (4 * π * s) ^ (-(1 / 2 : ℝ)) := by
  rw [heat_eq hs]
  apply mul_le_of_le_one_right (by positivity)
  rw [Real.exp_le_one_iff]
  have : 0 ≤ x ^ 2 / (4 * s) := by positivity
  rw [neg_div]; linarith

theorem integral_heat {s : ℝ} (hs : 0 < s) : ∫ x, heat s x = 1 := by
  simp_rw [heat_eq hs]
  rw [integral_const_mul]
  have : (fun x : ℝ => Real.exp (-(x ^ 2) / (4 * s))) = fun x => Real.exp (-(1 / (4 * s)) * x ^ 2) := by
    funext x; congr 1; field_simp
  rw [this, integral_gaussian]
  have h2 : π / (1 / (4 * s)) = 4 * π * s := by field_simp
  rw [h2, Real.sqrt_eq_rpow, ← Real.rpow_add (by positivity)]
  norm_num

theorem heat_le_heat {s₀ s s₁ : ℝ} (hs₀ : 0 < s₀) (hs : s₀ ≤ s) (hs₁ : s ≤ s₁) (x : ℝ) :
    heat s x ≤ Real.sqrt (s₁ / s₀) * heat s₁ x := by
  have hs' : 0 < s := hs₀.trans_le hs
  have hs₁' : 0 < s₁ := hs'.trans_le hs₁
  rw [heat_eq hs', heat_eq hs₁']
  have key : Real.sqrt (s₁ / s₀) * (4 * π * s₁) ^ (-(1 / 2 : ℝ)) = (4 * π * s₀) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_neg (by positivity), Real.rpow_neg (by positivity),
      Real.div_rpow hs₁'.le hs₀.le, Real.mul_rpow (by positivity) hs₁'.le,
      Real.mul_rpow (by positivity) hs₀.le]
    have h1 : 0 < s₀ ^ (1 / 2 : ℝ) := by positivity
    have h2 : 0 < s₁ ^ (1 / 2 : ℝ) := by positivity
    have h3 : 0 < (4 * π) ^ (1 / 2 : ℝ) := by positivity
    field_simp
  rw [← mul_assoc, key]
  apply mul_le_mul
  · rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
    apply inv_anti₀ (by positivity)
    apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
    nlinarith [Real.pi_pos]
  · rw [Real.exp_le_exp, neg_div, neg_div, neg_le_neg_iff]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    linarith
  · positivity
  · positivity

theorem continuous_heatD (k : ℕ) {s : ℝ} (_hs : 0 < s) : Continuous (heatD k s) := by
  unfold heatD
  exact continuous_const.mul ((h1_continuous_g k).comp (continuous_id.div_const _))

theorem hasDerivAt_heatD_x (k : ℕ) {s : ℝ} (hs : 0 < s) (x : ℝ) :
    HasDerivAt (heatD k s) (heatD (k + 1) s x) x := by
  unfold heatD
  have h1 : HasDerivAt (fun x : ℝ => x / Real.sqrt s) (1 / Real.sqrt s) x := by
    simpa using (hasDerivAt_id x).div_const (Real.sqrt s)
  have h2 := ((h1_hasDerivAt_g k (x / Real.sqrt s)).comp x h1).const_mul (s ^ (-((k : ℝ) + 1) / 2))
  refine h2.congr_deriv ?_
  have hsq : Real.sqrt s ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
  have : s ^ (-(((k + 1 : ℕ) : ℝ) + 1) / 2) = s ^ (-((k : ℝ) + 1) / 2) * (1 / Real.sqrt s) := by
    rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg hs.le, ← Real.rpow_add hs]
    congr 1; push_cast; ring
  rw [this]; ring

theorem hasDerivAt_heatD_s (k : ℕ) {s : ℝ} (hs : 0 < s) (x : ℝ) :
    HasDerivAt (fun s => heatD k s x) (heatD (k + 2) s x) s := by
  unfold heatD
  have hsq : Real.sqrt s ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
  have h1 : HasDerivAt (fun s : ℝ => s ^ (-((k : ℝ) + 1) / 2))
      ((-((k : ℝ) + 1) / 2) * s ^ (-((k : ℝ) + 1) / 2 - 1)) s :=
    Real.hasDerivAt_rpow_const (Or.inl hs.ne')
  have h2 : HasDerivAt (fun s : ℝ => x / Real.sqrt s)
      ((0 * Real.sqrt s - x * (1 / (2 * Real.sqrt s))) / (Real.sqrt s) ^ 2) s :=
    (hasDerivAt_const s x).div (Real.hasDerivAt_sqrt hs.ne') hsq
  have h3 := (h1_hasDerivAt_g k (x / Real.sqrt s)).comp s h2
  have h4 := h1.mul h3
  refine h4.congr_deriv ?_
  (try simp only [Function.comp_apply])
  rw [h1_g_rec]
  have e1 : s ^ (-((k : ℝ) + 1) / 2 - 1) = s ^ (-((k : ℝ) + 1) / 2) * s⁻¹ := by
    rw [Real.rpow_sub_one hs.ne', div_eq_mul_inv]
  have e2 : s ^ (-(((k + 2 : ℕ) : ℝ) + 1) / 2) = s ^ (-((k : ℝ) + 1) / 2) * s⁻¹ := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hs]
    congr 1; push_cast; ring
  rw [e1, e2]
  have hu : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs.le
  have hs_inv : s⁻¹ = (Real.sqrt s ^ 2)⁻¹ := by rw [hu]
  rw [hs_inv]
  field_simp
  ring

theorem h1_poly_bound (p : Polynomial ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y : ℝ, |p.eval y| ≤ M * Real.exp |y| := by
  refine ⟨∑ i ∈ Finset.range (p.natDegree + 1), |p.coeff i| * (i.factorial : ℝ),
    Finset.sum_nonneg (fun i _ => by positivity), fun y => ?_⟩
  rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul, abs_pow]
  have h := Real.pow_div_factorial_le_exp |y| (abs_nonneg y) i
  have hf : (0 : ℝ) < i.factorial := by positivity
  rw [div_le_iff₀ hf] at h
  calc |p.coeff i| * |y| ^ i ≤ |p.coeff i| * (Real.exp |y| * i.factorial) :=
        mul_le_mul_of_nonneg_left h (abs_nonneg _)
    _ = |p.coeff i| * i.factorial * Real.exp |y| := by ring

theorem h1_exp_bound (y : ℝ) :
    Real.exp |y| * Real.exp (-(y ^ 2) / 4) ≤ Real.exp 2 * Real.exp (-(y ^ 2) / 8) := by
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  nlinarith [sq_nonneg (|y| - 4), sq_abs y]

theorem heatD_bound (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 < s → ∀ x : ℝ,
    |heatD k s x| ≤ C * s ^ (-(k : ℝ) / 2) * heat (2 * s) x := by
  obtain ⟨p, hp⟩ := h1_g_poly k
  obtain ⟨M, hM0, hM⟩ := h1_poly_bound p
  refine ⟨M * Real.exp 2 * (4 * π) ^ (-(1 / 2 : ℝ)) * (8 * π) ^ (1 / 2 : ℝ), by positivity,
    fun s hs x => ?_⟩
  have hs2 : 0 < 2 * s := by positivity
  rw [heat_eq hs2, heatD, hp, gauss]
  set y := x / Real.sqrt s with hy
  have hy2 : y ^ 2 = x ^ 2 / s := by rw [hy, div_pow, Real.sq_sqrt hs.le]
  have e1 : -(x ^ 2) / (4 * (2 * s)) = -(y ^ 2) / 8 := by rw [hy2]; field_simp; ring
  have e2 : (4 * π * (2 * s)) ^ (-(1 / 2 : ℝ)) = (8 * π) ^ (-(1 / 2 : ℝ)) * s ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.mul_rpow (by positivity) hs.le]; congr 1; ring
  have e3 : s ^ (-((k : ℝ) + 1) / 2) = s ^ (-(k : ℝ) / 2) * s ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_add hs]; congr 1; ring
  have hc : (8 * π) ^ (1 / 2 : ℝ) * (8 * π) ^ (-(1 / 2 : ℝ)) = 1 := by
    rw [← Real.rpow_add (by positivity)]; norm_num
  rw [e1, e2, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < s ^ (-((k : ℝ) + 1) / 2)),
    abs_of_pos (by positivity : 0 < (4 * π) ^ (-(1 / 2 : ℝ)) * Real.exp (-(y ^ 2) / 4)), e3]
  have hpos : 0 < s ^ (-(k : ℝ) / 2) * s ^ (-(1 / 2 : ℝ)) * (4 * π) ^ (-(1 / 2 : ℝ)) := by
    positivity
  have key : |p.eval y| * Real.exp (-(y ^ 2) / 4) ≤ M * Real.exp 2 * Real.exp (-(y ^ 2) / 8) :=
    calc |p.eval y| * Real.exp (-(y ^ 2) / 4) ≤ M * Real.exp |y| * Real.exp (-(y ^ 2) / 4) :=
          mul_le_mul_of_nonneg_right (hM y) (Real.exp_pos _).le
      _ = M * (Real.exp |y| * Real.exp (-(y ^ 2) / 4)) := by ring
      _ ≤ M * (Real.exp 2 * Real.exp (-(y ^ 2) / 8)) :=
          mul_le_mul_of_nonneg_left (h1_exp_bound y) hM0
      _ = _ := by ring
  set K := s ^ (-(k : ℝ) / 2) * s ^ (-(1 / 2 : ℝ)) * (4 * π) ^ (-(1 / 2 : ℝ)) with hK
  calc s ^ (-(k : ℝ) / 2) * s ^ (-(1 / 2 : ℝ)) * (|p.eval y| *
        ((4 * π) ^ (-(1 / 2 : ℝ)) * Real.exp (-(y ^ 2) / 4)))
        = K * (|p.eval y| * Real.exp (-(y ^ 2) / 4)) := by rw [hK]; ring
    _ ≤ K * (M * Real.exp 2 * Real.exp (-(y ^ 2) / 8)) :=
        mul_le_mul_of_nonneg_left key hpos.le
    _ = _ := by
        rw [hK]
        linear_combination (-(s ^ (-(k : ℝ) / 2) * s ^ (-(1 / 2 : ℝ)) * (4 * π) ^ (-(1 / 2 : ℝ)) *
          M * Real.exp 2 * Real.exp (-(y ^ 2) / 8))) * hc

theorem h1_integrable_heat {s : ℝ} (hs : 0 < s) : Integrable (heat s) := by
  have : heat s = fun x => (4 * π * s) ^ (-(1 / 2 : ℝ)) * Real.exp (-(1 / (4 * s)) * x ^ 2) := by
    funext x; rw [heat_eq hs]; congr 2; field_simp
  rw [this]
  exact (integrable_exp_neg_mul_sq (by positivity)).const_mul _

theorem integrable_heatD (k : ℕ) {s : ℝ} (hs : 0 < s) : Integrable (heatD k s) := by
  obtain ⟨C, hC0, hC⟩ := heatD_bound k
  refine Integrable.mono' ((h1_integrable_heat (by positivity : 0 < 2 * s)).const_mul
    (C * s ^ (-(k : ℝ) / 2))) (continuous_heatD k hs).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs]
  exact hC s hs x

end Heat
end SFBelow
