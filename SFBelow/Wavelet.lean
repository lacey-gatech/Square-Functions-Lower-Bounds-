import SFBelow.CalderonZygmund

/-!
# Wavelet square functions (paper, Section 4; blueprint, Chapter 5)

Setting, definitions and basic lemmas.  The main results are proved in the modules
`SFBelow.Wavelet.Kernel`, `.Projection`, `.Triple`, `.Cubic`, `.LowerBound` (Theorem 4.2),
`.Pointwise` and `.Weighted` (Theorem 4.15).  The Calderón–Zygmund theorem
`calderonZygmund_L4` is proved in `SFBelow.CalderonZygmund`.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

noncomputable section

namespace SFBelow

/-! ### Elementary lemmas -/

theorem elem_aux_flip_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι)
    (G : (ι → Bool) → ℝ) (hG : ∀ ε, G (Function.update ε a (!ε a)) = G ε) :
    ∑ ε : ι → Bool, G ε * (if ε a then (1 : ℝ) else -1) = 0 := by
  have hinv : Function.Involutive (fun ε : ι → Bool => Function.update ε a (!ε a)) := by
    intro ε
    ext i
    by_cases hi : i = a
    · subst hi; simp
    · simp [Function.update_of_ne hi]
  have h := Fintype.sum_bijective _ hinv.bijective
    (fun ε => G ε * (if ε a then (1 : ℝ) else -1))
    (fun ε => -(G ε * (if ε a then (1 : ℝ) else -1))) (by
      intro ε
      simp only [hG, Function.update_self]
      rcases Bool.eq_false_or_eq_true (ε a) with h | h <;> simp [h])
  rw [Finset.sum_neg_distrib] at h
  linarith

theorem elem_aux_second {ι : Type*} [Fintype ι] [DecidableEq ι] (b : ι → ℝ) (s : Finset ι) :
    ∑ ε : ι → Bool, (∑ i ∈ s, (if ε i then (1 : ℝ) else -1) * b i) ^ 2 =
      2 ^ Fintype.card ι * ∑ i ∈ s, b i ^ 2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hS : ∀ ε : ι → Bool, (∑ i ∈ s, (if (Function.update ε a (!ε a)) i then (1 : ℝ) else -1) * b i)
        = ∑ i ∈ s, (if ε i then (1 : ℝ) else -1) * b i := by
      intro ε
      apply Finset.sum_congr rfl
      intro i hi
      have : i ≠ a := fun h => ha (h ▸ hi)
      rw [Function.update_of_ne this]
    have hp : ∀ (x : Bool) (S c : ℝ), ((if x then (1:ℝ) else -1) * c + S) ^ 2
        = S ^ 2 + c ^ 2 + (2 * c * S) * (if x then (1:ℝ) else -1) := by
      intro x S c; cases x <;> simp <;> ring
    have h0 : ∑ ε : ι → Bool, (2 * b a * ∑ i ∈ s, (if ε i then (1 : ℝ) else -1) * b i)
        * (if ε a then (1:ℝ) else -1) = 0 :=
      elem_aux_flip_sum a _ (fun ε => by simp only [hS])
    simp only [Finset.sum_insert ha, hp, Finset.sum_add_distrib, h0, ih]
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_bool]
    ring

theorem elem_aux_fourth {ι : Type*} [Fintype ι] [DecidableEq ι] (b : ι → ℝ) (s : Finset ι) :
    ∑ ε : ι → Bool, (∑ i ∈ s, (if ε i then (1 : ℝ) else -1) * b i) ^ 4 =
      2 ^ Fintype.card ι * (3 * (∑ i ∈ s, b i ^ 2) ^ 2 - 2 * ∑ i ∈ s, b i ^ 4) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hS : ∀ ε : ι → Bool, (∑ i ∈ s, (if (Function.update ε a (!ε a)) i then (1 : ℝ) else -1) * b i)
        = ∑ i ∈ s, (if ε i then (1 : ℝ) else -1) * b i := by
      intro ε
      apply Finset.sum_congr rfl
      intro i hi
      have : i ≠ a := fun h => ha (h ▸ hi)
      rw [Function.update_of_ne this]
    have hp : ∀ (x : Bool) (S c : ℝ), ((if x then (1:ℝ) else -1) * c + S) ^ 4
        = S ^ 4 + 6 * c ^ 2 * S ^ 2 + c ^ 4
          + (4 * c * S ^ 3 + 4 * c ^ 3 * S) * (if x then (1:ℝ) else -1) := by
      intro x S c; cases x <;> simp <;> ring
    have h0 : ∑ ε : ι → Bool, (4 * b a * (∑ i ∈ s, (if ε i then (1 : ℝ) else -1) * b i) ^ 3
        + 4 * b a ^ 3 * ∑ i ∈ s, (if ε i then (1 : ℝ) else -1) * b i)
        * (if ε a then (1:ℝ) else -1) = 0 :=
      elem_aux_flip_sum a _ (fun ε => by simp only [hS])
    have h6 : ∑ ε : ι → Bool, 6 * b a ^ 2 * (∑ i ∈ s, (if ε i then (1 : ℝ) else -1) * b i) ^ 2
        = 6 * b a ^ 2 * (2 ^ Fintype.card ι * ∑ i ∈ s, b i ^ 2) := by
      rw [← Finset.mul_sum, elem_aux_second]
    simp only [Finset.sum_insert ha, hp, Finset.sum_add_distrib, h0, ih, h6]
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_bool]
    ring

/-- Rademacher fourth moment, as an average over sign vectors. -/
theorem rademacher_fourth {ι : Type*} [Fintype ι] [DecidableEq ι] (b : ι → ℝ) :
    ∑ ε : ι → Bool, (∑ i, (if ε i then (1 : ℝ) else -1) * b i) ^ 4 =
      2 ^ Fintype.card ι * (3 * (∑ i, b i ^ 2) ^ 2 - 2 * ∑ i, b i ^ 4) :=
  elem_aux_fourth b Finset.univ

theorem eLpNorm_three_le {X : Type*} [MeasurableSpace X] (μ : Measure X) {h : X → ℝ}
    (hh : AEStronglyMeasurable h μ) :
    eLpNorm h 3 μ ^ 3 ≤ eLpNorm h 2 μ * eLpNorm h 4 μ ^ 2 := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hh,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hh,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hh]
  simp only [ENNReal.toReal_ofNat]
  have hm : AEMeasurable (fun x => ‖h x‖ₑ) μ := hh.enorm
  have key := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hm (hm.pow_const 2)
  have e1 : ∀ x, ((fun x => ‖h x‖ₑ) * fun x => ‖h x‖ₑ ^ 2) x = ‖h x‖ₑ ^ (3:ℝ) := by
    intro x
    simp only [Pi.mul_apply]
    rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, ENNReal.rpow_natCast]
    ring
  have e2 : ∀ x, (‖h x‖ₑ ^ 2) ^ (2:ℝ) = ‖h x‖ₑ ^ (4:ℝ) := by
    intro x
    rw [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, ENNReal.rpow_natCast,
      show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, ENNReal.rpow_natCast]
    ring
  simp only [e1, e2] at key
  have l1 : ((∫⁻ x, ‖h x‖ₑ ^ (3:ℝ) ∂μ) ^ (1 / (3:ℝ))) ^ 3 = ∫⁻ x, ‖h x‖ₑ ^ (3:ℝ) ∂μ := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have l2 : ((∫⁻ x, ‖h x‖ₑ ^ (4:ℝ) ∂μ) ^ (1 / (4:ℝ))) ^ 2 = (∫⁻ x, ‖h x‖ₑ ^ (4:ℝ) ∂μ) ^ (1 / (2:ℝ)) := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  rw [l1, l2]
  exact key

/-- The pointwise cubic identity behind `∫ g³ - 3 ∫ g Q_g = W₃ - 2 W₁`. -/
theorem cubic_algebra {ι : Type*} [DecidableEq ι] (F : Finset ι) (y : ι → ℝ) :
    (∑ i ∈ F, y i) ^ 3 - 3 * (∑ i ∈ F, y i) * (∑ i ∈ F, y i ^ 2) =
      (∑ i ∈ F, ∑ j ∈ F, ∑ k ∈ F, if i ≠ j ∧ j ≠ k ∧ i ≠ k then y i * y j * y k else 0)
        - 2 * ∑ i ∈ F, y i ^ 3 := by
  have h1 : ∀ i j k : ι, (if i ≠ j ∧ j ≠ k ∧ i ≠ k then y i * y j * y k else 0) =
      y i * y j * y k - (if i = j then y i * y j * y k else 0)
        - (if j = k then y i * y j * y k else 0) - (if i = k then y i * y j * y k else 0)
        + 2 * (if i = j then (if j = k then y i * y j * y k else 0) else 0) := by
    intro i j k
    by_cases hij : i = j <;> by_cases hjk : j = k <;> by_cases hik : i = k <;> (simp_all; try ring)
  simp only [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have p1 : ∑ i ∈ F, ∑ j ∈ F, ∑ k ∈ F, y i * y j * y k = (∑ i ∈ F, y i) ^ 3 := by
    rw [pow_three, Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    ring
  have p2 : ∑ i ∈ F, ∑ j ∈ F, ∑ k ∈ F, (if i = j then y i * y j * y k else 0)
      = (∑ i ∈ F, y i) * (∑ i ∈ F, y i ^ 2) := by
    rw [Finset.sum_mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, hi, ite_true]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    ring
  have p3 : ∑ i ∈ F, ∑ j ∈ F, ∑ k ∈ F, (if j = k then y i * y j * y k else 0)
      = (∑ i ∈ F, y i) * (∑ i ∈ F, y i ^ 2) := by
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j hj => ?_))
    simp only [Finset.sum_ite_eq, hj, ite_true]
    ring
  have p4 : ∑ i ∈ F, ∑ j ∈ F, ∑ k ∈ F, (if i = k then y i * y j * y k else 0)
      = (∑ i ∈ F, y i) * (∑ i ∈ F, y i ^ 2) := by
    rw [Finset.sum_mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i hi => Finset.sum_congr rfl (fun j _ => ?_))
    simp only [Finset.sum_ite_eq, hi, ite_true]
    ring
  have p5 : ∑ i ∈ F, ∑ j ∈ F, ∑ k ∈ F,
      2 * (if i = j then (if j = k then y i * y j * y k else 0) else 0)
      = 2 * ∑ i ∈ F, y i ^ 3 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    simp only [← Finset.mul_sum, Finset.sum_ite_irrel, Finset.sum_const_zero,
      Finset.sum_ite_eq, hi, ite_true]
    ring
  rw [p1, p2, p3, p4, p5]
  ring

/-- Schur's test, finite form. -/
theorem schur_test {α β : Type*} (S : Finset α) (T : Finset β) (M : α → β → ℝ)
    (hM : ∀ i j, 0 ≤ M i j) {R C : ℝ} (hR : ∀ i ∈ S, ∑ j ∈ T, M i j ≤ R)
    (hC : ∀ j ∈ T, ∑ i ∈ S, M i j ≤ C) (x : α → ℝ) (y : β → ℝ) :
    ∑ i ∈ S, ∑ j ∈ T, M i j * |x i| * |y j| ≤
      Real.sqrt (R * C) * Real.sqrt (∑ i ∈ S, x i ^ 2) * Real.sqrt (∑ j ∈ T, y j ^ 2) := by
  rcases S.eq_empty_or_nonempty with hS | ⟨i0, hi0⟩
  · subst hS; simp only [Finset.sum_empty]; positivity
  rcases T.eq_empty_or_nonempty with hT | ⟨j0, hj0⟩
  · subst hT; simp only [Finset.sum_empty, Finset.sum_const_zero]; positivity
  have hR0 : 0 ≤ R := le_trans (Finset.sum_nonneg fun j _ => hM i0 j) (hR i0 hi0)
  have hC0 : 0 ≤ C := le_trans (Finset.sum_nonneg fun i _ => hM i j0) (hC j0 hj0)
  have hA : ∑ p ∈ S ×ˢ T, (Real.sqrt (M p.1 p.2) * |x p.1|) ^ 2 ≤ R * ∑ i ∈ S, x i ^ 2 := by
    rw [Finset.sum_product]
    calc ∑ i ∈ S, ∑ j ∈ T, (Real.sqrt (M i j) * |x i|) ^ 2
        = ∑ i ∈ S, x i ^ 2 * ∑ j ∈ T, M i j := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [mul_pow, Real.sq_sqrt (hM i j), sq_abs]; ring
      _ ≤ ∑ i ∈ S, x i ^ 2 * R :=
          Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hR i hi) (sq_nonneg _)
      _ = R * ∑ i ∈ S, x i ^ 2 := by rw [← Finset.sum_mul]; ring
  have hB : ∑ p ∈ S ×ˢ T, (Real.sqrt (M p.1 p.2) * |y p.2|) ^ 2 ≤ C * ∑ j ∈ T, y j ^ 2 := by
    rw [Finset.sum_product, Finset.sum_comm]
    calc ∑ j ∈ T, ∑ i ∈ S, (Real.sqrt (M i j) * |y j|) ^ 2
        = ∑ j ∈ T, y j ^ 2 * ∑ i ∈ S, M i j := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [mul_pow, Real.sq_sqrt (hM i j), sq_abs]; ring
      _ ≤ ∑ j ∈ T, y j ^ 2 * C :=
          Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hC j hj) (sq_nonneg _)
      _ = C * ∑ j ∈ T, y j ^ 2 := by rw [← Finset.sum_mul]; ring
  have hCS := Real.sum_mul_le_sqrt_mul_sqrt (S ×ˢ T)
    (fun p => Real.sqrt (M p.1 p.2) * |x p.1|) (fun p => Real.sqrt (M p.1 p.2) * |y p.2|)
  have hL : ∑ i ∈ S, ∑ j ∈ T, M i j * |x i| * |y j| =
      ∑ p ∈ S ×ˢ T, (Real.sqrt (M p.1 p.2) * |x p.1|) * (Real.sqrt (M p.1 p.2) * |y p.2|) := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    have := Real.mul_self_sqrt (hM i j)
    calc M i j * |x i| * |y j| = (Real.sqrt (M i j) * Real.sqrt (M i j)) * |x i| * |y j| := by
          rw [this]
      _ = _ := by ring
  rw [hL]
  calc _ ≤ _ := hCS
    _ ≤ Real.sqrt (R * ∑ i ∈ S, x i ^ 2) * Real.sqrt (C * ∑ j ∈ T, y j ^ 2) :=
        mul_le_mul (Real.sqrt_le_sqrt hA) (Real.sqrt_le_sqrt hB) (Real.sqrt_nonneg _)
          (Real.sqrt_nonneg _)
    _ = Real.sqrt (R * C) * Real.sqrt (∑ i ∈ S, x i ^ 2) * Real.sqrt (∑ j ∈ T, y j ^ 2) := by
        rw [Real.sqrt_mul hR0, Real.sqrt_mul hC0, Real.sqrt_mul hR0]; ring

theorem elem_aux_geom_bound {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (S : Finset ℤ) (p : ℤ → Prop)
    [DecidablePred p] (g : ℤ → ℕ)
    (hg : ∀ a ∈ S, ∀ b ∈ S, p a → p b → g a = g b → a = b) :
    ∑ t ∈ S, (if p t then r ^ g t else 0) ≤ (1 - r)⁻¹ := by
  rw [← Finset.sum_filter]
  have hinj : Set.InjOn g (S.filter p : Set ℤ) := by
    intro a ha b hb hab
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at ha hb
    exact hg a ha.1 b hb.1 ha.2 hb.2 hab
  rw [← Finset.sum_image (f := fun n : ℕ => r ^ n) hinj, ← tsum_geometric_of_lt_one hr0 hr1]
  exact Summable.sum_le_tsum _ (fun i _ => pow_nonneg hr0 i) (summable_geometric_of_lt_one hr0 hr1)

/-- The scale sum `∑_{s ≤ t} (s/t)^α e_s e_t ≤ (1 - 2^{-α})⁻¹ ∑ e_s²` (scales `2^s`). -/
theorem scale_sum {α : ℝ} (hα : 0 < α) (S : Finset ℤ) (e : ℤ → ℝ) (he : ∀ s, 0 ≤ e s) :
    ∑ s ∈ S, ∑ t ∈ S, (if s ≤ t then (2 : ℝ) ^ (-(α * ((t : ℝ) - s))) * e s * e t else 0) ≤
      (1 - (2 : ℝ) ^ (-α))⁻¹ * ∑ s ∈ S, e s ^ 2 := by
  -- nonnegativity of `e` is not needed: `e s * e t ≤ (e s ^ 2 + e t ^ 2) / 2` always holds
  have _ := he
  set r := (2 : ℝ) ^ (-α) with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hw : ∀ s t : ℤ, s ≤ t → (2 : ℝ) ^ (-(α * ((t : ℝ) - s))) = r ^ (t - s).toNat := by
    intro s t hst
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
    congr 1
    have h1 : (((t - s).toNat : ℤ) : ℝ) = ((t - s : ℤ) : ℝ) := by
      rw [Int.toNat_of_nonneg (by omega)]
    push_cast at h1
    rw [h1]; ring
  have hpt : ∀ s ∈ S, ∀ t ∈ S,
      (if s ≤ t then (2 : ℝ) ^ (-(α * ((t : ℝ) - s))) * e s * e t else 0) ≤
        (if s ≤ t then r ^ (t - s).toNat else 0) * (e s ^ 2 / 2) +
          (if s ≤ t then r ^ (t - s).toNat else 0) * (e t ^ 2 / 2) := by
    intro s _ t _
    split_ifs with h
    · rw [hw s t h]
      have h2 : e s * e t ≤ e s ^ 2 / 2 + e t ^ 2 / 2 := by nlinarith [sq_nonneg (e s - e t)]
      have hp : 0 ≤ r ^ (t - s).toNat := pow_nonneg hr0 _
      calc r ^ (t - s).toNat * e s * e t = r ^ (t - s).toNat * (e s * e t) := by ring
        _ ≤ r ^ (t - s).toNat * (e s ^ 2 / 2 + e t ^ 2 / 2) := mul_le_mul_of_nonneg_left h2 hp
        _ = _ := by ring
    · simp
  have hA : ∀ s ∈ S, ∑ t ∈ S, (if s ≤ t then r ^ (t - s).toNat else 0) * (e s ^ 2 / 2) ≤
      (1 - r)⁻¹ * (e s ^ 2 / 2) := by
    intro s _
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (elem_aux_geom_bound hr0 hr1 S (fun t => s ≤ t)
      (fun t => (t - s).toNat) (by intro a _ b _ ha hb hab; omega))
      (by positivity)
  have hB : ∀ t ∈ S, ∑ s ∈ S, (if s ≤ t then r ^ (t - s).toNat else 0) * (e t ^ 2 / 2) ≤
      (1 - r)⁻¹ * (e t ^ 2 / 2) := by
    intro t _
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (elem_aux_geom_bound hr0 hr1 S (fun s => s ≤ t)
      (fun s => (t - s).toNat) (by intro a _ b _ ha hb hab; omega))
      (by positivity)
  calc _ ≤ ∑ s ∈ S, ∑ t ∈ S, ((if s ≤ t then r ^ (t - s).toNat else 0) * (e s ^ 2 / 2) +
          (if s ≤ t then r ^ (t - s).toNat else 0) * (e t ^ 2 / 2)) :=
        Finset.sum_le_sum fun s hs => Finset.sum_le_sum fun t ht => hpt s hs t ht
    _ = ∑ s ∈ S, ∑ t ∈ S, (if s ≤ t then r ^ (t - s).toNat else 0) * (e s ^ 2 / 2) +
          ∑ t ∈ S, ∑ s ∈ S, (if s ≤ t then r ^ (t - s).toNat else 0) * (e t ^ 2 / 2) := by
        simp only [Finset.sum_add_distrib]
        congr 1
        exact Finset.sum_comm
    _ ≤ ∑ s ∈ S, (1 - r)⁻¹ * (e s ^ 2 / 2) + ∑ t ∈ S, (1 - r)⁻¹ * (e t ^ 2 / 2) :=
        add_le_add (Finset.sum_le_sum hA) (Finset.sum_le_sum hB)
    _ = (1 - r)⁻¹ * ∑ s ∈ S, e s ^ 2 := by
        rw [← Finset.mul_sum, ← mul_add, ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl (fun s _ => ?_)
        ring

/-- Choice of `δ` and `η` at the end of the proof of Theorem 4.2. -/
theorem choose_constants (n : ℕ) {B C : ℝ} (hB : 0 < B) (hC : 0 < C) :
    ∃ δ η : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 < η ∧ ∀ x : ℝ, 0 ≤ x →
      1 ≤ 3 * x + B * δ + C * δ ^ (-(1 + (n : ℝ) / 4)) * Real.sqrt x → η ≤ x := by
  set δ := min 1 (1 / (4 * B)) with hδ
  have hδpos : 0 < δ := lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hBδ : B * δ ≤ 1 / 4 := by
    have : δ ≤ 1 / (4 * B) := min_le_right _ _
    calc B * δ ≤ B * (1 / (4 * B)) := mul_le_mul_of_nonneg_left this hB.le
      _ = 1 / 4 := by field_simp
  set K := C * δ ^ (-(1 + (n : ℝ) / 4)) with hK
  have hKpos : 0 < K := mul_pos hC (Real.rpow_pos_of_pos hδpos _)
  refine ⟨δ, min (1 / 12) ((1 / (4 * K)) ^ 2), hδpos, hδ1, by positivity, ?_⟩
  intro x hx h
  by_contra hlt
  have hlt : x < min (1 / 12) ((1 / (4 * K)) ^ 2) := not_le.mp hlt
  have h1 : x < 1 / 12 := lt_of_lt_of_le hlt (min_le_left _ _)
  have h2 : x < (1 / (4 * K)) ^ 2 := lt_of_lt_of_le hlt (min_le_right _ _)
  have h3 : Real.sqrt x < 1 / (4 * K) := (Real.sqrt_lt' (by positivity)).mpr h2
  have h4 : K * Real.sqrt x < 1 / 4 := by
    calc K * Real.sqrt x < K * (1 / (4 * K)) := mul_lt_mul_of_pos_left h3 hKpos
      _ = 1 / 4 := by field_simp
  linarith

/-- Step 1 of Lemma 4.19: a layer with little mass. -/
theorem exists_thin_layer {n : ℕ} (V : Set (Fin n → ℝ)) (c : Fin n → ℝ) {ℓ θ : ℝ} (hℓ : 0 < ℓ)
    (hθ : 0 < θ) (hθ' : θ ≤ 1 / 4) :
    ∃ lam : ℝ, 2 + 2 * θ ≤ lam ∧ lam ≤ 3 ∧
      volume (V ∩ (Metric.closedBall c (lam * ℓ / 2) \ Metric.closedBall c ((lam - 2 * θ) * ℓ / 2))) ≤
        ENNReal.ofReal (4 * θ) * volume (V ∩ Metric.closedBall c (3 * ℓ / 2)) := by
  set J : ℕ := ⌊1 / (2 * θ)⌋₊ with hJ
  have h2θ : 0 < 2 * θ := by linarith
  have hJ2 : 2 ≤ J := by
    apply Nat.le_floor
    rw [le_div_iff₀ h2θ]; push_cast; linarith
  have hJle : (J : ℝ) ≤ 1 / (2 * θ) := Nat.floor_le (by positivity)
  have hJlt : 1 / (2 * θ) < (J : ℝ) + 1 := Nat.lt_floor_add_one _
  have hJ2r : (2 : ℝ) ≤ J := by exact_mod_cast hJ2
  have h4θJ : 1 ≤ (J : ℝ) * (4 * θ) := by
    rw [div_lt_iff₀ h2θ] at hJlt
    nlinarith
  have h2θJ : 2 * θ * J ≤ 1 := by
    rw [le_div_iff₀ h2θ] at hJle; linarith
  let lamf : ℕ → ℝ := fun j => 2 + 2 * θ * ((j : ℝ) + 1)
  let L : ℕ → Set (Fin n → ℝ) := fun j =>
    Metric.closedBall c (lamf j * ℓ / 2) \ Metric.closedBall c ((lamf j - 2 * θ) * ℓ / 2)
  have hLm : ∀ j, MeasurableSet (L j) := fun j =>
    Metric.isClosed_closedBall.measurableSet.diff Metric.isClosed_closedBall.measurableSet
  have hLsub : ∀ j ∈ Finset.range J, L j ⊆ Metric.closedBall c (3 * ℓ / 2) := by
    intro j hj x hx
    have hj' : ((j : ℝ) + 1) ≤ J := by
      have := Finset.mem_range.mp hj; exact_mod_cast this
    simp only [L, lamf, Set.mem_sdiff, Metric.mem_closedBall] at hx ⊢
    have h5 : 2 * θ * ((j : ℝ) + 1) ≤ 1 := by nlinarith
    have h6 : (2 + 2 * θ * ((j : ℝ) + 1)) * ℓ / 2 ≤ 3 * ℓ / 2 := by nlinarith
    linarith [hx.1]
  have hLdisj : Set.PairwiseDisjoint (↑(Finset.range J) : Set ℕ) L := by
    intro j _ k _ hjk
    rw [Function.onFun, Set.disjoint_left]
    intro x hx1 hx2
    simp only [L, lamf, Set.mem_sdiff, Metric.mem_closedBall, not_le] at hx1 hx2
    rcases lt_or_gt_of_ne hjk with h | h
    · have h' : (j : ℝ) + 1 ≤ k := by exact_mod_cast h
      have : 2 * θ * ℓ * ((j : ℝ) + 1) ≤ 2 * θ * ℓ * k :=
        mul_le_mul_of_nonneg_left h' (by positivity)
      nlinarith [hx1.1, hx2.2]
    · have h' : (k : ℝ) + 1 ≤ j := by exact_mod_cast h
      have : 2 * θ * ℓ * ((k : ℝ) + 1) ≤ 2 * θ * ℓ * j :=
        mul_le_mul_of_nonneg_left h' (by positivity)
      nlinarith [hx1.2, hx2.1]
  set m := volume (V ∩ Metric.closedBall c (3 * ℓ / 2)) with hm
  have hsum : ∑ j ∈ Finset.range J, volume (V ∩ L j) ≤ m := by
    have e1 : ∀ j, volume (V ∩ L j) = (volume.restrict V) (L j) := by
      intro j; rw [Measure.restrict_apply (hLm j), Set.inter_comm]
    simp only [e1]
    rw [← measure_biUnion_finset hLdisj (fun j _ => hLm j)]
    calc (volume.restrict V) (⋃ j ∈ Finset.range J, L j)
        ≤ (volume.restrict V) (Metric.closedBall c (3 * ℓ / 2)) :=
          measure_mono (Set.iUnion₂_subset hLsub)
      _ = m := by
          rw [Measure.restrict_apply Metric.isClosed_closedBall.measurableSet, Set.inter_comm]
  have hne : (Finset.range J).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
  obtain ⟨j0, hj0, hmin⟩ :=
    Finset.exists_min_image (Finset.range J) (fun j => volume (V ∩ L j)) hne
  have hcard : (J : ℝ≥0∞) * volume (V ∩ L j0) ≤ m := by
    have := Finset.card_nsmul_le_sum (Finset.range J) (fun j => volume (V ∩ L j)) _ hmin
    rw [Finset.card_range, nsmul_eq_mul] at this
    exact this.trans hsum
  have hJe : 1 ≤ (J : ℝ≥0∞) * ENNReal.ofReal (4 * θ) := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg J)]
    exact ENNReal.one_le_ofReal.mpr h4θJ
  have hj0' : ((j0 : ℝ) + 1) ≤ J := by
    have := Finset.mem_range.mp hj0; exact_mod_cast this
  refine ⟨lamf j0, ?_, ?_, ?_⟩
  · have : (0 : ℝ) ≤ j0 := Nat.cast_nonneg _
    simp only [lamf]; nlinarith
  · simp only [lamf]; nlinarith
  · calc volume (V ∩ L j0) = 1 * volume (V ∩ L j0) := (one_mul _).symm
      _ ≤ ((J : ℝ≥0∞) * ENNReal.ofReal (4 * θ)) * volume (V ∩ L j0) := by gcongr
      _ = ENNReal.ofReal (4 * θ) * ((J : ℝ≥0∞) * volume (V ∩ L j0)) := by ring
      _ ≤ ENNReal.ofReal (4 * θ) * m := by gcongr



/-- Rapidly decaying measurable functions lie in every `Lᵖ`. -/
theorem memLp_of_decay {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : AEStronglyMeasurable f)
    (hdec : ∀ r : ℝ, 0 ≤ r → ∃ C, ∀ x, |f x| ≤ C * (1 + ‖x‖) ^ (-r)) (p : ℝ≥0∞) :
    MemLp f p := by
  rcases eq_or_ne p 0 with rfl | hp0
  · exact memLp_zero_iff_aestronglyMeasurable.mpr hf
  rcases eq_or_ne p ∞ with rfl | hpt
  · obtain ⟨C, hC⟩ := hdec 0 le_rfl
    refine memLp_top_of_bound hf C (Eventually.of_forall fun x => ?_)
    have := hC x
    rw [neg_zero, Real.rpow_zero, mul_one] at this
    rwa [Real.norm_eq_abs]
  have hpos : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
  obtain ⟨C, hC⟩ := hdec (((n : ℝ) + 1) / p.toReal) (by positivity)
  rw [← integrable_norm_rpow_iff hf hp0 hpt]
  have hint : Integrable fun x : Fin n → ℝ => |C| ^ p.toReal * (1 + ‖x‖) ^ (-((n : ℝ) + 1)) :=
    (integrable_one_add_norm (by rw [Module.finrank_fin_fun]; linarith)).const_mul _
  refine hint.mono' (hf.norm.aemeasurable.pow_const _).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  have h1 : 0 ≤ 1 + ‖x‖ := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.norm_eq_abs]
  calc |f x| ^ p.toReal ≤ (|C| * (1 + ‖x‖) ^ (-(((n : ℝ) + 1) / p.toReal))) ^ p.toReal := by
        gcongr
        exact (hC x).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
    _ = |C| ^ p.toReal * (1 + ‖x‖) ^ (-((n : ℝ) + 1)) := by
        rw [Real.mul_rpow (abs_nonneg C) (by positivity), ← Real.rpow_mul h1]
        congr 2
        field_simp

/-- A wavelet system on `ℝⁿ` with finitely many generators, Lipschitz with rapid decay,
whose rescaled translates form a Hilbert basis of `L²(ℝⁿ)`. -/
structure WaveletSystem (n : ℕ) (Λ : Type*) [Fintype Λ] where
  ψ : Λ → (Fin n → ℝ) → ℝ
  lipschitz : ∀ j, ∃ K : ℝ≥0, LipschitzWith K (ψ j)
  decay : ∀ j (r : ℝ), ∃ C : ℝ, ∀ x, |ψ j x| ≤ C * (1 + ‖x‖) ^ (-r)
  basis : HilbertBasis (DyadicCube n × Λ) ℝ (Lp ℝ 2 (volume : Measure (Fin n → ℝ)))
  basis_spec : ∀ I : DyadicCube n × Λ,
    (basis I : (Fin n → ℝ) → ℝ) =ᵐ[volume]
      fun x => (Real.sqrt (I.1.side ^ n))⁻¹ * ψ I.2 (I.1.side⁻¹ • (x - I.1.center))

namespace WaveletSystem

variable {n : ℕ} {Λ : Type*} [Fintype Λ] (W : WaveletSystem n Λ)

/-- `w_I(x) = |Q|^{-1/2} ψ^λ((x - c_Q)/ℓ(Q))`. -/
def w (I : DyadicCube n × Λ) (x : Fin n → ℝ) : ℝ :=
  (Real.sqrt (I.1.side ^ n))⁻¹ * W.ψ I.2 (I.1.side⁻¹ • (x - I.1.center))

def coeff (f : (Fin n → ℝ) → ℝ) (I : DyadicCube n × Λ) : ℝ := ∫ x, f x * W.w I x

/-- `(S_w f)²`, valued in `[0, ∞]`. -/
def sqFunSq (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ≥0∞ :=
  ∑' I, ENNReal.ofReal (W.coeff f I ^ 2 * W.w I x ^ 2)

/-- `(S_{≤ s₀} f)²`. -/
def sqFunSqLE (s₀ : ℝ) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ≥0∞ :=
  ∑' I : {I : DyadicCube n × Λ // I.1.side ≤ s₀}, ENNReal.ofReal (W.coeff f I ^ 2 * W.w I x ^ 2)

/-- `(S_{> s₀} f)²`. -/
def sqFunSqGT (s₀ : ℝ) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ≥0∞ :=
  ∑' I : {I : DyadicCube n × Λ // s₀ < I.1.side}, ENNReal.ofReal (W.coeff f I ^ 2 * W.w I x ^ 2)

/-- The kernel of `T_ε`. -/
def kernel (F : Finset (DyadicCube n × Λ)) (ε : DyadicCube n × Λ → ℝ) (x y : Fin n → ℝ) : ℝ :=
  ∑ I ∈ F, ε I * W.w I x * W.w I y

/-- The uniform `L⁴` bound of Lemma 4.5 for sign-modulated finite projections. -/
def UniformL4Bound (U : ℝ) : Prop :=
  ∀ (F : Finset (DyadicCube n × Λ)) (ε : DyadicCube n × Λ → ℝ), (∀ I, |ε I| ≤ 1) →
    ∀ f : (Fin n → ℝ) → ℝ, MemLp f 4 →
      eLpNorm (fun x => ∑ I ∈ F, ε I * W.coeff f I * W.w I x) 4 volume ≤
        ENNReal.ofReal U * eLpNorm f 4 volume

theorem basis_ae_eq_w (I : DyadicCube n × Λ) :
    (W.basis I : (Fin n → ℝ) → ℝ) =ᵐ[volume] W.w I := W.basis_spec I

theorem continuous_ψ (j : Λ) : Continuous (W.ψ j) := (W.lipschitz j).choose_spec.continuous

theorem continuous_w (I : DyadicCube n × Λ) : Continuous (W.w I) :=
  continuous_const.mul ((W.continuous_ψ I.2).comp (by fun_prop))

theorem measurable_w (I : DyadicCube n × Λ) : Measurable (W.w I) := (W.continuous_w I).measurable

/-- Decay bounds uniform over the finitely many generators. -/
theorem decay_uniform (r : ℝ) : ∃ C, 0 ≤ C ∧ ∀ j x, |W.ψ j x| ≤ C * (1 + ‖x‖) ^ (-r) := by
  choose C hC using fun j => W.decay j r
  refine ⟨∑ j, |C j|, Finset.sum_nonneg fun j _ => abs_nonneg _, fun j x => ?_⟩
  calc |W.ψ j x| ≤ C j * (1 + ‖x‖) ^ (-r) := hC j x
    _ ≤ |C j| * (1 + ‖x‖) ^ (-r) := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    _ ≤ (∑ j, |C j|) * (1 + ‖x‖) ^ (-r) := mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun j _ => abs_nonneg (C j)) (Finset.mem_univ j)) (by positivity)

omit [Fintype Λ] in
theorem norm_smul_sub (I : DyadicCube n × Λ) (x : Fin n → ℝ) :
    ‖I.1.side⁻¹ • (x - I.1.center)‖ = ‖x - I.1.center‖ / I.1.side := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr I.1.side_pos), inv_mul_eq_div]

theorem decay_w (N : ℝ) : ∃ C, ∀ (I : DyadicCube n × Λ) x,
    |W.w I x| ≤ C * (Real.sqrt (I.1.side ^ n))⁻¹ * (1 + ‖x - I.1.center‖ / I.1.side) ^ (-N) := by
  obtain ⟨C, _, hC⟩ := W.decay_uniform N
  refine ⟨C, fun I x => ?_⟩
  rw [w, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  calc (Real.sqrt (I.1.side ^ n))⁻¹ * |W.ψ I.2 (I.1.side⁻¹ • (x - I.1.center))|
      ≤ (Real.sqrt (I.1.side ^ n))⁻¹ * (C * (1 + ‖I.1.side⁻¹ • (x - I.1.center)‖) ^ (-N)) :=
        mul_le_mul_of_nonneg_left (hC _ _) (by positivity)
    _ = _ := by rw [norm_smul_sub]; ring

theorem memLp_w (I : DyadicCube n × Λ) (p : ℝ≥0∞) : MemLp (W.w I) p := by
  refine memLp_of_decay (W.measurable_w I).aestronglyMeasurable (fun r hr => ?_) p
  obtain ⟨C, hC⟩ := W.decay_w r
  have hs := I.1.side_pos
  set M : ℝ := (1 + ‖I.1.center‖) * (1 + I.1.side)
  have hM : 0 < M := by positivity
  refine ⟨C * (Real.sqrt (I.1.side ^ n))⁻¹ * M ^ r, fun x => ?_⟩
  have hC0 : 0 ≤ C := by
    have h := (abs_nonneg _).trans (hC I x)
    have hp : 0 < (Real.sqrt (I.1.side ^ n))⁻¹ * (1 + ‖x - I.1.center‖ / I.1.side) ^ (-r) := by
      positivity
    nlinarith
  have hle : (1 + ‖x‖) / M ≤ 1 + ‖x - I.1.center‖ / I.1.side := by
    rw [div_le_iff₀ hM]
    have h1 : ‖x‖ ≤ ‖x - I.1.center‖ + ‖I.1.center‖ := by
      calc ‖x‖ = ‖(x - I.1.center) + I.1.center‖ := by rw [sub_add_cancel]
        _ ≤ _ := norm_add_le _ _
    have h2 : 0 ≤ ‖x - I.1.center‖ / I.1.side := by positivity
    have h3 : ‖x - I.1.center‖ = ‖x - I.1.center‖ / I.1.side * I.1.side := by field_simp
    simp only [M]
    nlinarith [norm_nonneg I.1.center, norm_nonneg (x - I.1.center)]
  have hpow : (1 + ‖x - I.1.center‖ / I.1.side) ^ (-r) ≤ M ^ r * (1 + ‖x‖) ^ (-r) := by
    calc (1 + ‖x - I.1.center‖ / I.1.side) ^ (-r) ≤ ((1 + ‖x‖) / M) ^ (-r) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hle (by linarith)
      _ = M ^ r * (1 + ‖x‖) ^ (-r) := by
          rw [Real.div_rpow (by positivity) hM.le, Real.rpow_neg hM.le, div_inv_eq_mul]
          ring
  calc |W.w I x| ≤ C * (Real.sqrt (I.1.side ^ n))⁻¹ * (1 + ‖x - I.1.center‖ / I.1.side) ^ (-r) :=
        hC I x
    _ ≤ C * (Real.sqrt (I.1.side ^ n))⁻¹ * (M ^ r * (1 + ‖x‖) ^ (-r)) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = _ := by ring

open Classical in
/-- `∫ w_I w_J = δ_{IJ}`. -/
theorem integral_w_mul_w (I J : DyadicCube n × Λ) :
    ∫ x, W.w I x * W.w J x = if I = J then 1 else 0 := by
  have h := (orthonormal_iff_ite.mp W.basis.orthonormal) I J
  rw [MeasureTheory.L2.inner_def] at h
  rw [← h]
  refine integral_congr_ae ?_
  filter_upwards [W.basis_ae_eq_w I, W.basis_ae_eq_w J] with x h1 h2
  rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]

theorem integral_w_sq (I : DyadicCube n × Λ) : ∫ x, W.w I x ^ 2 = 1 := by
  simp_rw [sq]
  rw [W.integral_w_mul_w I I]
  simp

theorem inner_basis_toLp {f : (Fin n → ℝ) → ℝ} (hf : MemLp f 2) (I : DyadicCube n × Λ) :
    inner ℝ (W.basis I) (hf.toLp f) = W.coeff f I := by
  rw [MeasureTheory.L2.inner_def, coeff]
  refine integral_congr_ae ?_
  filter_upwards [W.basis_ae_eq_w I, hf.coeFn_toLp] with x h1 h2
  rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]

omit [Fintype Λ] in
theorem memLp_indicator {V : Set (Fin n → ℝ)} (hV : MeasurableSet V) (hfin : volume V ≠ ∞)
    (p : ℝ≥0∞) : MemLp (V.indicator (1 : (Fin n → ℝ) → ℝ)) p :=
  memLp_indicator_const p hV (1 : ℝ) (Or.inr hfin)

theorem integrable_coeff_mul_w_sq (f : (Fin n → ℝ) → ℝ) (I : DyadicCube n × Λ) :
    Integrable fun x => W.coeff f I ^ 2 * W.w I x ^ 2 :=
  ((W.memLp_w I 2).integrable_sq).const_mul _

/-- Parseval: `∑_I ⟨1_V, w_I⟩² = |V|`. -/
theorem hasSum_coeff_sq_indicator {V : Set (Fin n → ℝ)} (hV : MeasurableSet V)
    (hfin : volume V ≠ ∞) :
    HasSum (fun I => W.coeff (V.indicator 1) I ^ 2) (volume V).toReal := by
  have hf := memLp_indicator hV hfin 2
  have h := W.basis.hasSum_inner_mul_inner (hf.toLp _) (hf.toLp _)
  have e : ∀ I, inner ℝ (hf.toLp (V.indicator 1)) (W.basis I) *
      inner ℝ (W.basis I) (hf.toLp (V.indicator 1)) = W.coeff (V.indicator 1) I ^ 2 :=
    fun I => by rw [real_inner_comm, W.inner_basis_toLp hf I, sq]
  simp_rw [e] at h
  convert h using 1
  rw [MeasureTheory.L2.inner_def]
  have h2 : ∀ᵐ x ∂(volume : Measure (Fin n → ℝ)),
      inner ℝ ((hf.toLp (V.indicator (1 : (Fin n → ℝ) → ℝ))) x)
        ((hf.toLp (V.indicator (1 : (Fin n → ℝ) → ℝ))) x) = V.indicator 1 x := by
    filter_upwards [hf.coeFn_toLp] with x h1
    rw [h1, RCLike.inner_apply, conj_trivial]
    by_cases hx : x ∈ V <;> simp [hx]
  rw [integral_congr_ae h2, integral_indicator_one hV, measureReal_def]

include W in
/-- Wavelet systems exist only in positive dimension: `L²` of a point is one-dimensional. -/
theorem n_pos : 0 < n := by
  classical
  rcases Nat.eq_zero_or_pos n with hn | hn
  · exfalso
    subst hn
    have hvol : (volume : Measure (Fin 0 → ℝ)) = Measure.dirac (fun i => Fin.elim0 i) := by
      rw [volume_pi]
      exact Measure.pi_of_empty _ _
    have hfin : volume (univ : Set (Fin 0 → ℝ)) ≠ ∞ := by
      rw [hvol]
      simp
    have hP := W.hasSum_coeff_sq_indicator MeasurableSet.univ hfin
    have hone : (volume (univ : Set (Fin 0 → ℝ))).toReal = 1 := by
      rw [hvol]
      simp
    rw [hone] at hP
    rcases isEmpty_or_nonempty Λ with hΛ | ⟨⟨j⟩⟩
    · exact one_ne_zero (hP.unique hasSum_empty)
    · have hint : ∀ f : (Fin 0 → ℝ) → ℝ, ∫ x, f x = f (fun i => Fin.elim0 i) := fun f => by
        rw [hvol, integral_dirac]
      have hsq : ∀ I : DyadicCube 0 × Λ, W.coeff (univ.indicator 1) I ^ 2 = 1 := fun I => by
        have h1 := W.integral_w_sq I
        rw [hint] at h1
        rw [coeff, hint]
        simpa using h1
      have hne : ((⟨0, fun i => Fin.elim0 i⟩ : DyadicCube 0), j) ≠ (⟨1, fun i => Fin.elim0 i⟩, j) := by
        intro h
        have := congrArg (fun I : DyadicCube 0 × Λ => I.1.scale) h
        simp at this
      have h2 := sum_le_hasSum ({((⟨0, fun i => Fin.elim0 i⟩ : DyadicCube 0), j),
        ((⟨1, fun i => Fin.elim0 i⟩ : DyadicCube 0), j)} : Finset (DyadicCube 0 × Λ))
        (fun I _ => sq_nonneg _) hP
      rw [Finset.sum_pair hne, hsq, hsq] at h2
      norm_num at h2
  · exact hn

theorem lintegral_sqFunSq_indicator {V : Set (Fin n → ℝ)} (hV : MeasurableSet V)
    (hfin : volume V ≠ ∞) : ∫⁻ x, W.sqFunSq (V.indicator 1) x = volume V := by
  have hP := W.hasSum_coeff_sq_indicator hV hfin
  simp only [sqFunSq]
  rw [lintegral_tsum fun I => (((W.measurable_w I).pow_const 2).const_mul _).ennreal_ofReal.aemeasurable]
  have hterm : ∀ I, ∫⁻ x, ENNReal.ofReal (W.coeff (V.indicator 1) I ^ 2 * W.w I x ^ 2) =
      ENNReal.ofReal (W.coeff (V.indicator 1) I ^ 2) := fun I => by
    rw [← ofReal_integral_eq_lintegral_ofReal (W.integrable_coeff_mul_w_sq _ I)
      (Eventually.of_forall fun x => by positivity), integral_const_mul, W.integral_w_sq, mul_one]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun I => sq_nonneg _) hP.summable, hP.tsum_eq,
    ENNReal.ofReal_toReal hfin]

theorem lintegral_sqFunSq_on {V : Set (Fin n → ℝ)} (_hV : MeasurableSet V) (_hfin : volume V ≠ ∞) :
    ∫⁻ x in V, W.sqFunSq (V.indicator 1) x =
      ∑' I, ENNReal.ofReal (W.coeff (V.indicator 1) I ^ 2 * ∫ x in V, W.w I x ^ 2) := by
  simp only [sqFunSq]
  rw [lintegral_tsum fun I => (((W.measurable_w I).pow_const 2).const_mul _).ennreal_ofReal.aemeasurable]
  refine tsum_congr fun I => ?_
  rw [← ofReal_integral_eq_lintegral_ofReal (W.integrable_coeff_mul_w_sq _ I).integrableOn
    (Eventually.of_forall fun x => by positivity), integral_const_mul]

theorem weighted_holder (N : ℝ) : ∃ C, ∀ (j : Λ) (z v : Fin n → ℝ), ‖v‖ ≤ 1 →
    |W.ψ j (z + v) - W.ψ j z| ≤ C * ‖v‖ ^ (1 / 2 : ℝ) * (1 + ‖z‖) ^ (-N) := by
  set N' := max N 0
  have hN' : 0 ≤ N' := le_max_right _ _
  choose K hK using W.lipschitz
  obtain ⟨C₂, hC₂0, hC₂⟩ := W.decay_uniform (2 * N')
  set L : ℝ := ∑ j, (K j : ℝ)
  have hL0 : 0 ≤ L := Finset.sum_nonneg fun j _ => (K j).2
  set C₃ : ℝ := C₂ * (2 ^ (2 * N') + 1)
  refine ⟨Real.sqrt (L * C₃), fun j z v hv => ?_⟩
  have hz1 : 1 ≤ 1 + ‖z‖ := by linarith [norm_nonneg z]
  -- Lipschitz bound
  have ha : |W.ψ j (z + v) - W.ψ j z| ≤ L * ‖v‖ := by
    have h := (hK j).dist_le_mul (z + v) z
    rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (f := fun j => (K j : ℝ)) (fun j _ => (K j).2) (Finset.mem_univ j))
      (norm_nonneg _))
  -- decay bound
  have hzv : (1 + ‖z‖) / 2 ≤ 1 + ‖z + v‖ := by
    have h := norm_sub_norm_le z (-v)
    rw [sub_neg_eq_add, norm_neg] at h
    rcases le_or_gt ‖z‖ 1 with h1 | h1
    · linarith [norm_nonneg (z + v)]
    · linarith
  have hb : |W.ψ j (z + v) - W.ψ j z| ≤ C₃ * (1 + ‖z‖) ^ (-(2 * N')) := by
    have e1 : (1 + ‖z + v‖) ^ (-(2 * N')) ≤ 2 ^ (2 * N') * (1 + ‖z‖) ^ (-(2 * N')) := by
      calc (1 + ‖z + v‖) ^ (-(2 * N')) ≤ ((1 + ‖z‖) / 2) ^ (-(2 * N')) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hzv (by linarith)
        _ = 2 ^ (2 * N') * (1 + ‖z‖) ^ (-(2 * N')) := by
            rw [Real.div_rpow (by positivity) (by norm_num), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
              div_inv_eq_mul]
            ring
    calc |W.ψ j (z + v) - W.ψ j z| ≤ |W.ψ j (z + v)| + |W.ψ j z| := abs_sub _ _
      _ ≤ C₂ * (1 + ‖z + v‖) ^ (-(2 * N')) + C₂ * (1 + ‖z‖) ^ (-(2 * N')) :=
          add_le_add (hC₂ j _) (hC₂ j _)
      _ ≤ C₂ * (2 ^ (2 * N') * (1 + ‖z‖) ^ (-(2 * N'))) + C₂ * (1 + ‖z‖) ^ (-(2 * N')) := by
          gcongr
      _ = C₃ * (1 + ‖z‖) ^ (-(2 * N')) := by simp only [C₃]; ring
  have hC₃ : 0 ≤ C₃ := by positivity
  have hsq : |W.ψ j (z + v) - W.ψ j z| ≤
      Real.sqrt ((L * ‖v‖) * (C₃ * (1 + ‖z‖) ^ (-(2 * N')))) := by
    refine Real.le_sqrt_of_sq_le ?_
    have h0 := abs_nonneg (W.ψ j (z + v) - W.ψ j z)
    nlinarith [mul_le_mul ha hb h0 (by positivity)]
  have hX : Real.sqrt ((1 + ‖z‖) ^ (-(2 * N'))) = (1 + ‖z‖) ^ (-N') := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
    congr 1
    ring
  have hsplit : Real.sqrt ((L * ‖v‖) * (C₃ * (1 + ‖z‖) ^ (-(2 * N')))) =
      Real.sqrt (L * C₃) * ‖v‖ ^ (1 / 2 : ℝ) * (1 + ‖z‖) ^ (-N') := by
    rw [show (L * ‖v‖) * (C₃ * (1 + ‖z‖) ^ (-(2 * N'))) =
        (L * C₃) * (‖v‖ * (1 + ‖z‖) ^ (-(2 * N'))) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_mul (norm_nonneg _), hX, Real.sqrt_eq_rpow ‖v‖]
    ring
  calc |W.ψ j (z + v) - W.ψ j z| ≤ Real.sqrt (L * C₃) * ‖v‖ ^ (1 / 2 : ℝ) * (1 + ‖z‖) ^ (-N') :=
        hsq.trans_eq hsplit
    _ ≤ Real.sqrt (L * C₃) * ‖v‖ ^ (1 / 2 : ℝ) * (1 + ‖z‖) ^ (-N) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hz1
          (by linarith [le_max_left N 0])) (by positivity)

theorem kernel_symm (F : Finset (DyadicCube n × Λ)) (ε : DyadicCube n × Λ → ℝ) (x y : Fin n → ℝ) :
    W.kernel F ε x y = W.kernel F ε y x := by
  unfold kernel
  exact Finset.sum_congr rfl fun I _ => by ring

theorem integrable_w_mul {f : (Fin n → ℝ) → ℝ} (hf : MemLp f 2) (I : DyadicCube n × Λ) :
    Integrable fun y => W.w I y * f y :=
  (W.memLp_w I 2).integrable_mul hf

theorem kernel_rep (F : Finset (DyadicCube n × Λ)) (ε : DyadicCube n × Λ → ℝ)
    {f : (Fin n → ℝ) → ℝ} (hf : MemLp f 2) (x : Fin n → ℝ) :
    ∑ I ∈ F, ε I * W.coeff f I * W.w I x = ∫ y, W.kernel F ε x y * f y := by
  simp only [kernel, Finset.sum_mul]
  rw [integral_finsetSum _ fun I _ => (W.integrable_w_mul hf I).const_mul (ε I * W.w I x) |>.congr
    (Eventually.of_forall fun y => by simp only; ring)]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [coeff, ← integral_const_mul, ← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only
  ring

omit [Fintype Λ] in
theorem eLpNorm_toLp_eq {f : (Fin n → ℝ) → ℝ} (hf : MemLp f 2) :
    eLpNorm f 2 volume = ENNReal.ofReal ‖hf.toLp f‖ := by
  rw [Lp.norm_toLp, ENNReal.ofReal_toReal hf.eLpNorm_ne_top]

theorem L2_bound (F : Finset (DyadicCube n × Λ)) (ε : DyadicCube n × Λ → ℝ) (hε : ∀ I, |ε I| ≤ 1)
    {f : (Fin n → ℝ) → ℝ} (hf : MemLp f 2) :
    eLpNorm (fun x => ∑ I ∈ F, ε I * W.coeff f I * W.w I x) 2 volume ≤ eLpNorm f 2 volume := by
  set g : Lp ℝ 2 (volume : Measure (Fin n → ℝ)) :=
    ∑ I ∈ F, (ε I * W.coeff f I) • W.basis I with hg_def
  have hg : (g : (Fin n → ℝ) → ℝ) =ᵐ[volume] fun x => ∑ I ∈ F, ε I * W.coeff f I * W.w I x := by
    filter_upwards [Lp.coeFn_fun_finsetSum F (fun I => (ε I * W.coeff f I) • W.basis I),
      ae_all_iff.mpr fun I => Lp.coeFn_smul (ε I * W.coeff f I) (W.basis I),
      ae_all_iff.mpr fun I => W.basis_ae_eq_w I] with x h1 h2 h3
    rw [h1]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [h2 I, Pi.smul_apply, h3 I, smul_eq_mul]
  rw [← eLpNorm_congr_ae hg, eLpNorm_toLp_eq hf, show eLpNorm (⇑g) 2 volume = ENNReal.ofReal ‖g‖
    by rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top g)]]
  refine ENNReal.ofReal_le_ofReal ?_
  have hnorm : ‖g‖ ^ 2 ≤ ‖hf.toLp f‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hg_def, W.basis.orthonormal.inner_sum]
    calc ∑ I ∈ F, (starRingEnd ℝ) (ε I * W.coeff f I) * (ε I * W.coeff f I)
        = ∑ I ∈ F, (ε I * W.coeff f I) ^ 2 := by
          refine Finset.sum_congr rfl fun I _ => ?_
          rw [conj_trivial, sq]
      _ ≤ ∑ I ∈ F, ‖inner ℝ (W.basis I) (hf.toLp f)‖ ^ 2 := by
          refine Finset.sum_le_sum fun I _ => ?_
          rw [W.inner_basis_toLp hf I, Real.norm_eq_abs, sq_abs, mul_pow]
          have := hε I
          have h1 : ε I ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) this
          nlinarith [sq_nonneg (W.coeff f I)]
      _ ≤ ‖hf.toLp f‖ ^ 2 := W.basis.orthonormal.sum_inner_products_le _
  exact pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero |>.mp hnorm

end WaveletSystem

/-- Wavelet stopping cubes: maximal dyadic `Q` with `|V ∩ 3Q| > τ |3Q|`. -/
def IsWStopping {n : ℕ} (τ : ℝ) (V : Set (Fin n → ℝ)) (Q : DyadicCube n) : Prop :=
  DyadicCube.IsMaximal (fun Q => ENNReal.ofReal (τ * (3 * Q.side) ^ n) < volume (V ∩ Q.dilate 3)) Q

end SFBelow
