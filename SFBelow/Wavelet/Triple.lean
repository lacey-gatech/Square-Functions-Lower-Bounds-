import SFBelow.Wavelet

/-!
# Triple integrals of wavelets (paper, proof of Lemma 4.8)
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

noncomputable section

namespace SFBelow
namespace WaveletSystem

variable {n : ℕ} {Λ : Type*} [Fintype Λ] (W : WaveletSystem n Λ)

theorem g2a_bdd (K : DyadicCube n × Λ) : ∃ c, ∀ x, |W.w K x| ≤ c := by
  obtain ⟨C, hC⟩ := W.decay_w 0
  refine ⟨C * (Real.sqrt (K.1.side ^ n))⁻¹, fun x => ?_⟩
  have h := hC K x
  rwa [neg_zero, Real.rpow_zero, mul_one] at h

theorem g2a_int2 (I J : DyadicCube n × Λ) : Integrable (fun x => W.w I x * W.w J x) :=
  (W.memLp_w I 2).integrable_mul (W.memLp_w J 2)

theorem g2a_int3 (I J K : DyadicCube n × Λ) (y : Fin n → ℝ) :
    Integrable (fun x => W.w I x * W.w J x * (W.w K x - W.w K y)) := by
  obtain ⟨c, hc⟩ := W.g2a_bdd K
  refine (W.g2a_int2 I J).mul_bdd (c := c + c)
    ((W.measurable_w K).sub measurable_const).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs]
  exact (abs_sub _ _).trans (add_le_add (hc x) (hc y))

/-- Subtracting the value at the center of the smallest cube. -/
theorem integral_triple_eq {I J : DyadicCube n × Λ} (hIJ : I ≠ J) (K : DyadicCube n × Λ) :
    ∫ x, W.w I x * W.w J x * W.w K x = ∫ x, W.w I x * W.w J x * (W.w K x - W.w K I.1.center) := by
  classical
  have h0 : ∫ x, W.w I x * W.w J x = 0 := by
    rw [W.integral_w_mul_w I J]; simp [hIJ]
  obtain ⟨c, hc⟩ := W.g2a_bdd K
  have h3 : Integrable (fun x => W.w I x * W.w J x * W.w K x) :=
    (W.g2a_int2 I J).mul_bdd (c := c) (W.measurable_w K).aestronglyMeasurable
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hc x)
  have h4 : Integrable (fun x => W.w I x * W.w J x * W.w K I.1.center) :=
    (W.g2a_int2 I J).mul_const _
  have e : (fun x => W.w I x * W.w J x * (W.w K x - W.w K I.1.center)) =
      fun x => W.w I x * W.w J x * W.w K x - W.w I x * W.w J x * W.w K I.1.center := by
    funext x; ring
  rw [e, integral_sub h3 h4, integral_mul_const, h0, zero_mul, sub_zero]

theorem g2a_pm : ∃ C, 0 ≤ C ∧ ∀ (j : Λ) (z v : Fin n → ℝ),
    Summable (fun k : Fin n → ℤ =>
      |W.ψ j (z + v - fun i => (k i : ℝ)) - W.ψ j (z - fun i => (k i : ℝ))|) ∧
    ∑' k : Fin n → ℤ, |W.ψ j (z + v - fun i => (k i : ℝ)) - W.ψ j (z - fun i => (k i : ℝ))| ≤
      C * ‖v‖ ^ (1 / 2 : ℝ) := by
  have hN : (n : ℝ) < n + 1 := by linarith
  obtain ⟨C₁, hC₁⟩ := W.weighted_holder ((n : ℝ) + 1)
  obtain ⟨C₀, hC₀0, hC₀⟩ := W.decay_uniform ((n : ℝ) + 1)
  obtain ⟨C₂, hC₂⟩ := lattice_sum_le hN
  have hC₂0 : 0 ≤ C₂ :=
    le_trans (tsum_nonneg fun k => Real.rpow_nonneg (by positivity) _) (hC₂ 0).2
  refine ⟨|C₁| * C₂ + 2 * C₀ * C₂, by positivity, fun j z v => ?_⟩
  set f := fun k : Fin n → ℤ =>
    |W.ψ j (z + v - fun i => (k i : ℝ)) - W.ψ j (z - fun i => (k i : ℝ))| with hf
  have hf0 : ∀ k, 0 ≤ f k := fun k => abs_nonneg _
  have hv0 : 0 ≤ ‖v‖ ^ (1 / 2 : ℝ) := by positivity
  rcases le_or_gt ‖v‖ 1 with hv | hv
  · set g := fun k : Fin n → ℤ =>
      |C₁| * ‖v‖ ^ (1 / 2 : ℝ) * (1 + ‖z - fun i => (k i : ℝ)‖) ^ (-((n : ℝ) + 1)) with hg
    have hfg : ∀ k, f k ≤ g k := by
      intro k
      have h := hC₁ j (z - fun i => (k i : ℝ)) v hv
      rw [sub_add_eq_add_sub] at h
      refine h.trans ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hv0)
        (Real.rpow_nonneg (by positivity) _)
    have hgs : Summable g := (hC₂ z).1.mul_left _
    have hs : Summable f := Summable.of_nonneg_of_le hf0 hfg hgs
    refine ⟨hs, ?_⟩
    calc ∑' k, f k ≤ ∑' k, g k := hs.tsum_le_tsum hfg hgs
      _ = |C₁| * ‖v‖ ^ (1 / 2 : ℝ) *
          ∑' k : Fin n → ℤ, (1 + ‖z - fun i => (k i : ℝ)‖) ^ (-((n : ℝ) + 1)) := tsum_mul_left
      _ ≤ |C₁| * ‖v‖ ^ (1 / 2 : ℝ) * C₂ := by gcongr; exact (hC₂ z).2
      _ ≤ (|C₁| * C₂ + 2 * C₀ * C₂) * ‖v‖ ^ (1 / 2 : ℝ) := by
          have : 0 ≤ 2 * C₀ * C₂ * ‖v‖ ^ (1 / 2 : ℝ) := by positivity
          nlinarith
  · set g := fun k : Fin n → ℤ =>
      C₀ * (1 + ‖z + v - fun i => (k i : ℝ)‖) ^ (-((n : ℝ) + 1)) +
        C₀ * (1 + ‖z - fun i => (k i : ℝ)‖) ^ (-((n : ℝ) + 1)) with hg
    have hfg : ∀ k, f k ≤ g k := by
      intro k
      exact (abs_sub _ _).trans (add_le_add (hC₀ j _) (hC₀ j _))
    have hgs : Summable g := ((hC₂ (z + v)).1.mul_left _).add ((hC₂ z).1.mul_left _)
    have hs : Summable f := Summable.of_nonneg_of_le hf0 hfg hgs
    refine ⟨hs, ?_⟩
    have hv1 : 1 ≤ ‖v‖ ^ (1 / 2 : ℝ) := Real.one_le_rpow hv.le (by norm_num)
    calc ∑' k, f k ≤ ∑' k, g k := hs.tsum_le_tsum hfg hgs
      _ = C₀ * ∑' k : Fin n → ℤ, (1 + ‖z + v - fun i => (k i : ℝ)‖) ^ (-((n : ℝ) + 1)) +
          C₀ * ∑' k : Fin n → ℤ, (1 + ‖z - fun i => (k i : ℝ)‖) ^ (-((n : ℝ) + 1)) := by
          rw [Summable.tsum_add ((hC₂ (z + v)).1.mul_left _) ((hC₂ z).1.mul_left _),
            tsum_mul_left, tsum_mul_left]
      _ ≤ C₀ * C₂ + C₀ * C₂ := by
          gcongr
          · exact (hC₂ (z + v)).2
          · exact (hC₂ z).2
      _ ≤ (|C₁| * C₂ + 2 * C₀ * C₂) * ‖v‖ ^ (1 / 2 : ℝ) := by
          have h1 : 0 ≤ |C₁| * C₂ * ‖v‖ ^ (1 / 2 : ℝ) := by positivity
          have h2 : 2 * C₀ * C₂ ≤ 2 * C₀ * C₂ * ‖v‖ ^ (1 / 2 : ℝ) :=
            le_mul_of_one_le_right (by positivity) hv1
          nlinarith

/-- Periodized modulus of continuity of the generators. -/
theorem periodized_modulus : ∃ C, ∀ (j : Λ) (z v : Fin n → ℝ),
    ∑' k : Fin n → ℤ, |W.ψ j (z + v - fun i => (k i : ℝ)) - W.ψ j (z - fun i => (k i : ℝ))| ≤
      C * ‖v‖ ^ (1 / 2 : ℝ) := by
  obtain ⟨C, _, hC⟩ := W.g2a_pm
  exact ⟨C, fun j z v => (hC j z v).2⟩

theorem g2a_scaled (K : DyadicCube n × Λ) {u : ℤ} (hK : K.1.scale = u) (x y : Fin n → ℝ) :
    Real.sqrt (((2 : ℝ) ^ u) ^ n) * |W.w K x - W.w K y| =
      |W.ψ K.2 ((fun i => y i / (2 : ℝ) ^ u - 1 / 2) + ((2 : ℝ) ^ u)⁻¹ • (x - y) -
          fun i => (K.1.pos i : ℝ)) -
        W.ψ K.2 ((fun i => y i / (2 : ℝ) ^ u - 1 / 2) - fun i => (K.1.pos i : ℝ))| := by
  have hside : K.1.side = (2 : ℝ) ^ u := by rw [DyadicCube.side, hK]
  have hU : 0 < (2 : ℝ) ^ u := zpow_pos (by norm_num) u
  have hU' := hU.ne'
  have hσ : 0 < Real.sqrt (((2 : ℝ) ^ u) ^ n) := Real.sqrt_pos.mpr (pow_pos hU n)
  have e1 : K.1.side⁻¹ • (x - K.1.center) = (fun i => y i / (2 : ℝ) ^ u - 1 / 2) +
      ((2 : ℝ) ^ u)⁻¹ • (x - y) - fun i => (K.1.pos i : ℝ) := by
    funext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, DyadicCube.center, hside]
    field_simp
    ring
  have e2 : K.1.side⁻¹ • (y - K.1.center) =
      (fun i => y i / (2 : ℝ) ^ u - 1 / 2) - fun i => (K.1.pos i : ℝ) := by
    funext i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, DyadicCube.center, hside]
    field_simp
    ring
  simp only [w]
  rw [e1, e2, hside, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hσ), ← mul_assoc,
    mul_inv_cancel₀ hσ.ne', one_mul]

theorem g2a_sumK : ∃ C, 0 ≤ C ∧ ∀ (u : ℤ) (F : Finset (DyadicCube n × Λ)),
    (∀ K ∈ F, K.1.scale = u) → ∀ x y : Fin n → ℝ,
      ∑ K ∈ F, Real.sqrt (((2 : ℝ) ^ u) ^ n) * |W.w K x - W.w K y| ≤
        C * ‖((2 : ℝ) ^ u)⁻¹ • (x - y)‖ ^ (1 / 2 : ℝ) := by
  classical
  obtain ⟨CP, hCP0, hCP⟩ := W.g2a_pm
  refine ⟨Fintype.card Λ * CP, by positivity, fun u F hF x y => ?_⟩
  set z : Fin n → ℝ := fun i => y i / (2 : ℝ) ^ u - 1 / 2 with hz
  set v : Fin n → ℝ := ((2 : ℝ) ^ u)⁻¹ • (x - y) with hv
  set g : Λ × (Fin n → ℤ) → ℝ := fun p =>
    |W.ψ p.1 (z + v - fun i => (p.2 i : ℝ)) - W.ψ p.1 (z - fun i => (p.2 i : ℝ))| with hg
  set φ : DyadicCube n × Λ → Λ × (Fin n → ℤ) := fun K => (K.2, K.1.pos) with hφ
  have hinj : Set.InjOn φ F := by
    intro K hK K' hK' h
    simp only [φ, Prod.mk.injEq] at h
    have h1 := hF K hK
    have h2 := hF K' hK'
    exact Prod.ext (DyadicCube.ext (h1.trans h2.symm) h.2) h.1
  calc ∑ K ∈ F, Real.sqrt (((2 : ℝ) ^ u) ^ n) * |W.w K x - W.w K y|
      = ∑ K ∈ F, g (φ K) := Finset.sum_congr rfl (fun K hK => W.g2a_scaled K (hF K hK) x y)
    _ = ∑ p ∈ F.image φ, g p := (Finset.sum_image hinj).symm
    _ ≤ ∑ p ∈ (Finset.univ : Finset Λ) ×ˢ (F.image (fun K => K.1.pos)), g p := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro p hp
          obtain ⟨K, hK, rfl⟩ := Finset.mem_image.mp hp
          exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_image_of_mem _ hK⟩
        · intro p _ _; exact abs_nonneg _
    _ = ∑ j : Λ, ∑ k ∈ F.image (fun K => K.1.pos), g (j, k) := Finset.sum_product _ _ _
    _ ≤ ∑ _j : Λ, CP * ‖v‖ ^ (1 / 2 : ℝ) := by
        apply Finset.sum_le_sum
        intro j _
        obtain ⟨hs, ht⟩ := hCP j z v
        exact (hs.sum_le_tsum _ (fun k _ => abs_nonneg _)).trans ht
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

omit [Fintype Λ] in
theorem g2a_int_scale {P : ℝ} (hP : (n : ℝ) < P) (c : Fin n → ℝ) {s : ℝ} (hs : 0 < s) :
    Integrable (fun x : Fin n → ℝ => (1 + ‖x - c‖ / s) ^ (-P)) ∧
    ∫ x : Fin n → ℝ, (1 + ‖x - c‖ / s) ^ (-P) = s ^ n * ∫ y : Fin n → ℝ, (1 + ‖y‖) ^ (-P) := by
  set f : (Fin n → ℝ) → ℝ := fun y => (1 + ‖y‖) ^ (-P) with hf_def
  have hf : Integrable f := integrable_one_add_norm (by rw [Module.finrank_fin_fun]; exact hP)
  have e : (fun x : Fin n → ℝ => (1 + ‖x - c‖ / s) ^ (-P)) =
      fun x => (fun y => f (s⁻¹ • y)) (x - c) := by
    funext x
    simp only [f, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs), inv_mul_eq_div]
  rw [e]
  refine ⟨(hf.comp_smul (inv_ne_zero hs.ne')).comp_sub_right c, ?_⟩
  rw [integral_sub_right_eq_self (fun y => f (s⁻¹ • y)) c,
    Measure.integral_comp_inv_smul_of_nonneg volume f hs.le, Module.finrank_fin_fun, smul_eq_mul]

omit [Fintype Λ] in
theorem g2a_sqrt_ratio {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    (s / t) ^ ((n : ℝ) / 2) = Real.sqrt (s ^ n) / Real.sqrt (t ^ n) := by
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.div_rpow (by positivity) (by positivity),
    ← div_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  congr 1
  ring


theorem g2a_pointwise : ∃ CP, ∀ I J : DyadicCube n × Λ, I.1.scale ≤ J.1.scale →
    ∀ U : ℝ, 0 < U → ∀ x : Fin n → ℝ,
      |W.w I x * W.w J x| * ‖U⁻¹ • (x - I.1.center)‖ ^ (1 / 2 : ℝ) ≤
        CP * (Real.sqrt (I.1.side ^ n))⁻¹ * (Real.sqrt (J.1.side ^ n))⁻¹ *
          (1 + ‖I.1.center - J.1.center‖ / J.1.side) ^ (-((n : ℝ) + 1)) *
          (I.1.side / U) ^ (1 / 2 : ℝ) *
          (1 + ‖x - I.1.center‖ / I.1.side) ^ (-((n : ℝ) + 3 / 2)) := by
  obtain ⟨C1, hC1⟩ := W.decay_w (2 * (n : ℝ) + 3)
  obtain ⟨C2, hC2⟩ := W.decay_w ((n : ℝ) + 1)
  refine ⟨C1 * C2, fun I J hIJ U hU x => ?_⟩
  have h1 := hC1 I x
  have h2 := hC2 J x
  set s := I.1.side with hs_def
  set t := J.1.side with ht_def
  have hs : 0 < s := I.1.side_pos
  have ht : 0 < t := J.1.side_pos
  have hst : s ≤ t := zpow_le_zpow_right₀ (by norm_num) hIJ
  set r := 1 + ‖x - I.1.center‖ / s with hr_def
  set q := 1 + ‖x - J.1.center‖ / t with hq_def
  set d := 1 + ‖I.1.center - J.1.center‖ / t with hd_def
  have hr1 : 1 ≤ r := by
    have : 0 ≤ ‖x - I.1.center‖ / s := by positivity
    linarith
  have hr : 0 < r := by linarith
  have hq : 0 < q := by positivity
  have hd : 0 < d := by positivity
  have hdqr : d ≤ q * r := by
    have e : ‖I.1.center - J.1.center‖ ≤ ‖x - J.1.center‖ + ‖x - I.1.center‖ := by
      calc ‖I.1.center - J.1.center‖ = ‖(x - J.1.center) - (x - I.1.center)‖ := by
            congr 1; abel
        _ ≤ _ := norm_sub_le _ _
    have e2 : ‖x - I.1.center‖ / t ≤ ‖x - I.1.center‖ / s :=
      div_le_div_of_nonneg_left (norm_nonneg _) hs hst
    have e3 : ‖I.1.center - J.1.center‖ / t ≤ ‖x - J.1.center‖ / t + ‖x - I.1.center‖ / t := by
      rw [← add_div]; exact div_le_div_of_nonneg_right e ht.le
    have e4 : 0 ≤ ‖x - J.1.center‖ / t * (‖x - I.1.center‖ / s) := by positivity
    simp only [hd_def, hq_def, hr_def]
    nlinarith
  have h3 : q ^ (-((n : ℝ) + 1)) ≤ d ^ (-((n : ℝ) + 1)) * r ^ ((n : ℝ) + 1) := by
    calc q ^ (-((n : ℝ) + 1)) ≤ (d / r) ^ (-((n : ℝ) + 1)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) (by rw [div_le_iff₀ hr]; exact hdqr)
            (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith)
      _ = d ^ (-((n : ℝ) + 1)) * r ^ ((n : ℝ) + 1) := by
          rw [Real.div_rpow hd.le hr.le, Real.rpow_neg hr.le ((n : ℝ) + 1), div_inv_eq_mul]
  have h4 : ‖U⁻¹ • (x - I.1.center)‖ ^ (1 / 2 : ℝ) ≤ (s / U) ^ (1 / 2 : ℝ) * r ^ (1 / 2 : ℝ) := by
    rw [← Real.mul_rpow (by positivity) hr.le]
    apply Real.rpow_le_rpow (norm_nonneg _) _ (by norm_num)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hU), hr_def, mul_add, mul_one]
    have e : s / U * (‖x - I.1.center‖ / s) = U⁻¹ * ‖x - I.1.center‖ := by field_simp
    rw [e]
    have : 0 ≤ s / U := by positivity
    linarith
  have hc2 : 0 ≤ C2 * (Real.sqrt (t ^ n))⁻¹ := by
    have hp : 0 < q ^ (-((n : ℝ) + 1)) := Real.rpow_pos_of_pos hq _
    have := (abs_nonneg _).trans h2
    exact (mul_nonneg_iff_of_pos_right hp).mp this
  have hJ' : |W.w J x| ≤ C2 * (Real.sqrt (t ^ n))⁻¹ * (d ^ (-((n : ℝ) + 1)) * r ^ ((n : ℝ) + 1)) :=
    h2.trans (mul_le_mul_of_nonneg_left h3 hc2)
  calc |W.w I x * W.w J x| * ‖U⁻¹ • (x - I.1.center)‖ ^ (1 / 2 : ℝ)
      = |W.w I x| * |W.w J x| * ‖U⁻¹ • (x - I.1.center)‖ ^ (1 / 2 : ℝ) := by rw [abs_mul]
    _ ≤ (C1 * (Real.sqrt (s ^ n))⁻¹ * r ^ (-(2 * (n : ℝ) + 3))) *
          (C2 * (Real.sqrt (t ^ n))⁻¹ * (d ^ (-((n : ℝ) + 1)) * r ^ ((n : ℝ) + 1))) *
          ((s / U) ^ (1 / 2 : ℝ) * r ^ (1 / 2 : ℝ)) :=
        mul_le_mul (mul_le_mul h1 hJ' (abs_nonneg _) ((abs_nonneg _).trans h1)) h4
          (by positivity) (mul_nonneg ((abs_nonneg _).trans h1) ((abs_nonneg _).trans hJ'))
    _ = C1 * C2 * (Real.sqrt (s ^ n))⁻¹ * (Real.sqrt (t ^ n))⁻¹ * d ^ (-((n : ℝ) + 1)) *
          (s / U) ^ (1 / 2 : ℝ) *
          (r ^ (-(2 * (n : ℝ) + 3)) * r ^ ((n : ℝ) + 1) * r ^ (1 / 2 : ℝ)) := by ring
    _ = _ := by
        rw [← Real.rpow_add hr, ← Real.rpow_add hr]
        congr 2
        ring

/-- The bound for the triple integrals `∫ w_I w_J w_K` (proof of Lemma 4.8). -/
theorem triple_bound : ∃ C, ∀ I J : DyadicCube n × Λ, I ≠ J → I.1.scale ≤ J.1.scale →
    ∀ u : ℤ, J.1.scale ≤ u →
      ∑' K : {K : DyadicCube n × Λ // K.1.scale = u ∧ K ≠ I ∧ K ≠ J},
          Real.sqrt (((2 : ℝ) ^ u) ^ n) * |∫ x, W.w I x * W.w J x * W.w K x| ≤
        C * (I.1.side / (2 : ℝ) ^ u) ^ (1 / 2 : ℝ) * (I.1.side / J.1.side) ^ ((n : ℝ) / 2) *
          (1 + ‖I.1.center - J.1.center‖ / J.1.side) ^ (-((n : ℝ) + 1)) := by
  classical
  obtain ⟨CS, hCS0, hCS⟩ := W.g2a_sumK
  obtain ⟨CP, hCP⟩ := W.g2a_pointwise
  have hP : (n : ℝ) < (n : ℝ) + 3 / 2 := by linarith
  set A : ℝ := ∫ y : Fin n → ℝ, (1 + ‖y‖) ^ (-((n : ℝ) + 3 / 2)) with hA
  refine ⟨CS * CP * A, fun I J hIJ hIJs u _ => ?_⟩
  set U : ℝ := (2 : ℝ) ^ u with hU_def
  have hU : 0 < U := zpow_pos (by norm_num) u
  obtain ⟨hint, hval⟩ := g2a_int_scale hP I.1.center I.1.side_pos
  have hpt := hCP I J hIJs U hU
  set s := I.1.side with hs_def
  set t := J.1.side with ht_def
  have hs : 0 < s := I.1.side_pos
  have ht : 0 < t := J.1.side_pos
  set D := (1 + ‖I.1.center - J.1.center‖ / t) ^ (-((n : ℝ) + 1)) with hD
  set B := CS * (CP * (Real.sqrt (s ^ n))⁻¹ * (Real.sqrt (t ^ n))⁻¹ * D *
    (s / U) ^ (1 / 2 : ℝ)) with hB
  apply Real.tsum_le_of_sum_le (fun K => mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _))
  intro F
  set G := F.map (Function.Embedding.subtype _) with hG
  have hGu : ∀ K ∈ G, K.1.scale = u := by
    intro K hK
    obtain ⟨K', _, rfl⟩ := Finset.mem_map.mp hK
    exact K'.2.1
  calc ∑ K ∈ F, Real.sqrt (U ^ n) * |∫ x, W.w I x * W.w J x * W.w K x|
      ≤ ∑ K ∈ F, ∫ x, Real.sqrt (U ^ n) *
          |W.w I x * W.w J x * (W.w K x - W.w K I.1.center)| := by
        apply Finset.sum_le_sum
        intro K _
        rw [W.integral_triple_eq hIJ, integral_const_mul]
        exact mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (Real.sqrt_nonneg _)
    _ = ∫ x, ∑ K ∈ F, Real.sqrt (U ^ n) *
          |W.w I x * W.w J x * (W.w K x - W.w K I.1.center)| := by
        rw [integral_finsetSum]
        intro K _
        exact ((W.g2a_int3 I J K.1 I.1.center).abs).const_mul _
    _ ≤ ∫ x, B * (1 + ‖x - I.1.center‖ / s) ^ (-((n : ℝ) + 3 / 2)) := by
        apply integral_mono_of_nonneg
        · exact Eventually.of_forall fun x => Finset.sum_nonneg fun K _ => by positivity
        · exact hint.const_mul _
        · refine Eventually.of_forall fun x => ?_
          show ∑ K ∈ F, Real.sqrt (U ^ n) *
              |W.w I x * W.w J x * (W.w K x - W.w K I.1.center)| ≤
            B * (1 + ‖x - I.1.center‖ / s) ^ (-((n : ℝ) + 3 / 2))
          have e : ∑ K ∈ F, Real.sqrt (U ^ n) *
              |W.w I x * W.w J x * (W.w K x - W.w K I.1.center)| =
              |W.w I x * W.w J x| * ∑ K ∈ G, Real.sqrt (U ^ n) * |W.w K x - W.w K I.1.center| := by
            rw [Finset.sum_map, Finset.mul_sum]
            refine Finset.sum_congr rfl fun K _ => ?_
            rw [abs_mul]
            simp only [Function.Embedding.coe_subtype]
            ring
          rw [e]
          calc |W.w I x * W.w J x| * ∑ K ∈ G, Real.sqrt (U ^ n) * |W.w K x - W.w K I.1.center|
              ≤ |W.w I x * W.w J x| * (CS * ‖U⁻¹ • (x - I.1.center)‖ ^ (1 / 2 : ℝ)) :=
                mul_le_mul_of_nonneg_left (hCS u G hGu x I.1.center) (abs_nonneg _)
            _ = CS * (|W.w I x * W.w J x| * ‖U⁻¹ • (x - I.1.center)‖ ^ (1 / 2 : ℝ)) := by ring
            _ ≤ CS * (CP * (Real.sqrt (s ^ n))⁻¹ * (Real.sqrt (t ^ n))⁻¹ * D *
                  (s / U) ^ (1 / 2 : ℝ) * (1 + ‖x - I.1.center‖ / s) ^ (-((n : ℝ) + 3 / 2))) :=
                mul_le_mul_of_nonneg_left (hpt x) hCS0
            _ = B * (1 + ‖x - I.1.center‖ / s) ^ (-((n : ℝ) + 3 / 2)) := by
                simp only [hB]; ring
    _ = B * (s ^ n * A) := by rw [integral_const_mul, hval]
    _ = CS * CP * A * (s / U) ^ (1 / 2 : ℝ) * (s / t) ^ ((n : ℝ) / 2) * D := by
        rw [g2a_sqrt_ratio hs ht]
        have h2 : 0 < Real.sqrt (s ^ n) := Real.sqrt_pos.mpr (by positivity)
        have h3 : 0 < Real.sqrt (t ^ n) := Real.sqrt_pos.mpr (by positivity)
        set σs := Real.sqrt (s ^ n) with hσs
        set σt := Real.sqrt (t ^ n) with hσt
        have h1 : s ^ n = σs ^ 2 := (Real.sq_sqrt (by positivity)).symm
        rw [h1, hB]
        field_simp

end WaveletSystem
end SFBelow
