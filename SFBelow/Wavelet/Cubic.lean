import SFBelow.Wavelet.Triple

/-!
# The cubic estimate for small coefficients (paper, Lemma 4.8)
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

noncomputable section

namespace SFBelow
namespace WaveletSystem

variable {n : ℕ} {Λ : Type*} [Fintype Λ] (W : WaveletSystem n Λ)

omit [Fintype Λ] in
theorem g2b_ite_pos {p : Prop} [Decidable p] (h : p) (x y : ℝ) : (if p then x else y) = x := by
  simp [h]

omit [Fintype Λ] in
theorem g2b_ite_neg {p : Prop} [Decidable p] (h : ¬p) (x y : ℝ) : (if p then x else y) = y := by
  simp [h]

theorem g2b_w_bound : ∃ C, 0 ≤ C ∧ ∀ (I : DyadicCube n × Λ) x,
    |W.w I x| ≤ C * (Real.sqrt (I.1.side ^ n))⁻¹ := by
  obtain ⟨C, hC0, hC⟩ := W.decay_uniform 0
  refine ⟨C, hC0, fun I x => ?_⟩
  rw [w, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  have := hC I.2 (I.1.side⁻¹ • (x - I.1.center))
  rw [neg_zero, Real.rpow_zero, mul_one] at this
  calc (Real.sqrt (I.1.side ^ n))⁻¹ * |W.ψ I.2 (I.1.side⁻¹ • (x - I.1.center))|
      ≤ (Real.sqrt (I.1.side ^ n))⁻¹ * C := mul_le_mul_of_nonneg_left this (by positivity)
    _ = _ := mul_comm _ _

theorem g2b_int3 (I J K : DyadicCube n × Λ) :
    Integrable (fun x => W.w I x * W.w J x * W.w K x) :=
  ((W.memLp_w I 2).integrable_mul (W.memLp_w J 2)).mul_of_top_left (W.memLp_w K ⊤)

theorem g2b_cube_bound : ∃ C, 0 ≤ C ∧ ∀ (I : DyadicCube n × Λ),
    |∫ x, W.w I x ^ 3| ≤ C * (Real.sqrt (I.1.side ^ n))⁻¹ := by
  obtain ⟨C, hC0, hC⟩ := W.g2b_w_bound
  refine ⟨C, hC0, fun I => ?_⟩
  have hi : Integrable (fun x => W.w I x ^ 3) := by
    have := W.g2b_int3 I I I
    refine this.congr (Eventually.of_forall fun x => ?_)
    simp only; ring
  have hi2 : Integrable (fun x => C * (Real.sqrt (I.1.side ^ n))⁻¹ * W.w I x ^ 2) :=
    (W.memLp_w I 2).integrable_sq.const_mul _
  calc |∫ x, W.w I x ^ 3| ≤ ∫ x, |W.w I x ^ 3| := abs_integral_le_integral_abs
    _ ≤ ∫ x, C * (Real.sqrt (I.1.side ^ n))⁻¹ * W.w I x ^ 2 := by
        refine integral_mono hi.abs hi2 (fun x => ?_)
        simp only
        rw [abs_pow, pow_succ, ← sq_abs (W.w I x), mul_comm]
        exact mul_le_mul_of_nonneg_right (hC I x) (sq_nonneg _)
    _ = C * (Real.sqrt (I.1.side ^ n))⁻¹ := by
        rw [integral_const_mul, W.integral_w_sq, mul_one]

omit [Fintype Λ] in
theorem g2b_norm_div (v : Fin n → ℝ) {c : ℝ} (hc : 0 < c) :
    ‖v‖ / c = ‖c⁻¹ • v‖ := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc), inv_mul_eq_div]

/-- Sums over cubes of a fixed scale of a function of the position. -/
theorem g2b_sum_pos_le (S : Finset (DyadicCube n × Λ)) (t : ℤ) (hS : ∀ J ∈ S, J.1.scale = t)
    (h : (Fin n → ℤ) → ℝ) (h0 : ∀ k, 0 ≤ h k) (B : ℝ)
    (hB : ∀ u : Finset (Fin n → ℤ), ∑ k ∈ u, h k ≤ B) :
    ∑ J ∈ S, h J.1.pos ≤ Fintype.card Λ * B := by
  classical
  have hinj : Set.InjOn (fun J : DyadicCube n × Λ => (J.1.pos, J.2)) (S : Set _) := by
    intro J hJ K hK hJK
    simp only [Prod.mk.injEq] at hJK
    have h1 : J.1 = K.1 := DyadicCube.ext ((hS J hJ).trans (hS K hK).symm) hJK.1
    exact Prod.ext h1 hJK.2
  calc ∑ J ∈ S, h J.1.pos
      = ∑ p ∈ S.image (fun J : DyadicCube n × Λ => (J.1.pos, J.2)), h p.1 := by
        rw [Finset.sum_image hinj]
    _ ≤ ∑ p ∈ (S.image (fun J : DyadicCube n × Λ => J.1.pos)) ×ˢ (Finset.univ : Finset Λ), h p.1 := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro p hp
          simp only [Finset.mem_image] at hp
          obtain ⟨J, hJ, rfl⟩ := hp
          simp only [Finset.mem_product, Finset.mem_image, Finset.mem_univ, and_true]
          exact ⟨J, hJ, rfl⟩
        · intro p _ _; exact h0 _
    _ = ∑ k ∈ S.image (fun J : DyadicCube n × Λ => J.1.pos), ∑ _l : Λ, h k := by
        rw [Finset.sum_product]
    _ = Fintype.card Λ * ∑ k ∈ S.image (fun J : DyadicCube n × Λ => J.1.pos), h k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ Fintype.card Λ * B := mul_le_mul_of_nonneg_left (hB _) (Nat.cast_nonneg _)

omit [Fintype Λ] in
theorem g2b_center_div (J : DyadicCube n × Λ) (x : Fin n → ℝ) :
    ‖x - J.1.center‖ / J.1.side =
      ‖(fun i => x i / J.1.side - 1 / 2) - fun i => (J.1.pos i : ℝ)‖ := by
  rw [g2b_norm_div _ J.1.side_pos]
  congr 1
  funext i
  have hs := J.1.side_pos.ne'
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, DyadicCube.center]
  field_simp
  ring

theorem g2b_lattice_scale : ∃ C₁, 0 ≤ C₁ ∧ ∀ (t : ℤ) (x : Fin n → ℝ)
    (S : Finset (DyadicCube n × Λ)), (∀ J ∈ S, J.1.scale = t) →
      ∑ J ∈ S, (1 + ‖x - J.1.center‖ / J.1.side) ^ (-((n : ℝ) + 1)) ≤
        Fintype.card Λ * C₁ := by
  obtain ⟨C, hC⟩ := lattice_aux_partial (n := n) (N := (n : ℝ) + 1) (by linarith)
  refine ⟨max C 0, le_max_right _ _, fun t x S hS => ?_⟩
  have hside : ∀ J ∈ S, J.1.side = (2 : ℝ) ^ t := fun J hJ => by
    rw [DyadicCube.side, hS J hJ]
  have e : ∑ J ∈ S, (1 + ‖x - J.1.center‖ / J.1.side) ^ (-((n : ℝ) + 1)) =
      ∑ J ∈ S, (fun k : Fin n → ℤ =>
        (1 + ‖(fun i => x i / (2 : ℝ) ^ t - 1 / 2) - fun i => (k i : ℝ)‖) ^ (-((n : ℝ) + 1)))
          J.1.pos := by
    refine Finset.sum_congr rfl fun J hJ => ?_
    rw [g2b_center_div, hside J hJ]
  rw [e]
  exact g2b_sum_pos_le S t hS _ (fun k => Real.rpow_nonneg (by positivity) _) _
    (fun u => (hC _ u).trans (le_max_left _ _))
omit [Fintype Λ] in
theorem g2b_fine_lattice : ∃ C₂, 0 ≤ C₂ ∧ ∀ (m : ℕ) (b : Fin n → ℝ) (u : Finset (Fin n → ℤ)),
    ∑ k ∈ u, (1 + ‖(fun i => ((k i : ℝ) + 1 / 2) / (2 : ℝ) ^ m) - b‖) ^ (-((n : ℝ) + 1)) ≤
      C₂ * ((2 : ℝ) ^ m) ^ n := by
  classical
  obtain ⟨C, hC⟩ := lattice_aux_partial (n := n) (N := (n : ℝ) + 1) (by linarith)
  refine ⟨max C 0, le_max_right _ _, fun m b u => ?_⟩
  set D : ℤ := 2 ^ m with hD
  have hDpos : 0 < D := by positivity
  have hDr : ((D : ℤ) : ℝ) = (2 : ℝ) ^ m := by rw [hD]; push_cast; rfl
  set r : (Fin n → ℤ) → (Fin n → ℤ) := fun k i => k i % D with hr
  set q : (Fin n → ℤ) → (Fin n → ℤ) := fun k i => k i / D with hq
  set R : Finset (Fin n → ℤ) := Fintype.piFinset (fun _ : Fin n => Finset.Ico (0 : ℤ) D) with hR
  have hmaps : ∀ k ∈ u, r k ∈ R := by
    intro k _
    rw [hR, Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Ico]
    exact ⟨Int.emod_nonneg _ hDpos.ne', Int.emod_lt_of_pos _ hDpos⟩
  have hcard : (R.card : ℝ) = ((2 : ℝ) ^ m) ^ n := by
    rw [hR, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Int.card_Ico, sub_zero]
    have : D.toNat = 2 ^ m := by
      rw [hD]
      have : (2 : ℤ) ^ m = ((2 ^ m : ℕ) : ℤ) := by push_cast; rfl
      rw [this, Int.toNat_natCast]
    rw [this]
    push_cast
    rfl
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  calc ∑ ρ ∈ R, ∑ k ∈ u with r k = ρ,
        (1 + ‖(fun i => ((k i : ℝ) + 1 / 2) / (2 : ℝ) ^ m) - b‖) ^ (-((n : ℝ) + 1))
      ≤ ∑ _ρ ∈ R, max C 0 := by
        refine Finset.sum_le_sum fun ρ _ => ?_
        set a : Fin n → ℝ := b - fun i => ((ρ i : ℝ) + 1 / 2) / (2 : ℝ) ^ m with ha
        have hterm : ∀ k ∈ u.filter (fun k => r k = ρ),
            (1 + ‖(fun i => ((k i : ℝ) + 1 / 2) / (2 : ℝ) ^ m) - b‖) ^ (-((n : ℝ) + 1)) =
              (1 + ‖a - fun i => ((q k i : ℤ) : ℝ)‖) ^ (-((n : ℝ) + 1)) := by
          intro k hk
          rw [Finset.mem_filter] at hk
          have hk2 := hk.2
          congr 2
          rw [← norm_neg]
          congr 1
          funext i
          have hki : k i = D * (k i / D) + k i % D := (Int.mul_ediv_add_emod _ _).symm
          have hri : k i % D = ρ i := by rw [← hk2]
          have hkr : (k i : ℝ) = (D : ℝ) * ((k i / D : ℤ) : ℝ) + (ρ i : ℝ) := by
            rw [← hri]; exact_mod_cast hki
          simp only [Pi.neg_apply, Pi.sub_apply, ha, hq]
          rw [hkr, hDr]
          have h2 : (2 : ℝ) ^ m ≠ 0 := by positivity
          field_simp
          ring
        have hinj : Set.InjOn q ((u.filter (fun k => r k = ρ) : Finset _) : Set (Fin n → ℤ)) := by
          intro k hk k' hk' hkk'
          simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hk hk'
          funext i
          have e1 : k i = D * (k i / D) + k i % D := (Int.mul_ediv_add_emod _ _).symm
          have e2 : k' i = D * (k' i / D) + k' i % D := (Int.mul_ediv_add_emod _ _).symm
          have e3 : k i / D = k' i / D := congrFun hkk' i
          have e4 : k i % D = k' i % D := by
            have := congrFun (hk.2.trans hk'.2.symm) i
            exact this
          rw [e1, e2, e3, e4]
        rw [Finset.sum_congr rfl hterm]
        rw [← Finset.sum_image (f := fun p : Fin n → ℤ =>
          (1 + ‖a - fun i => ((p i : ℤ) : ℝ)‖) ^ (-((n : ℝ) + 1))) hinj]
        exact (hC a _).trans (le_max_left _ _)
    _ = max C 0 * ((2 : ℝ) ^ m) ^ n := by
        rw [Finset.sum_const, nsmul_eq_mul, hcard, mul_comm]
theorem g2b_fine_scale : ∃ C₂, 0 ≤ C₂ ∧ ∀ (s t : ℤ), s ≤ t → ∀ (y : Fin n → ℝ)
    (S : Finset (DyadicCube n × Λ)), (∀ I ∈ S, I.1.scale = s) →
      ∑ I ∈ S, (1 + ‖I.1.center - y‖ / (2 : ℝ) ^ t) ^ (-((n : ℝ) + 1)) ≤
        Fintype.card Λ * (C₂ * ((2 : ℝ) ^ t / (2 : ℝ) ^ s) ^ n) := by
  obtain ⟨C₂, hC₂0, hC₂⟩ := g2b_fine_lattice (n := n)
  refine ⟨C₂, hC₂0, fun s t hst y S hS => ?_⟩
  set m : ℕ := (t - s).toNat with hm
  have htm : (2 : ℝ) ^ t = (2 : ℝ) ^ s * (2 : ℝ) ^ m := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    congr 1
    rw [hm, Int.toNat_of_nonneg (by omega)]
    ring
  have hratio : (2 : ℝ) ^ t / (2 : ℝ) ^ s = (2 : ℝ) ^ m := by
    rw [htm]; field_simp
  have hpos : (0 : ℝ) < (2 : ℝ) ^ t := by positivity
  have e : ∀ I ∈ S, (1 + ‖I.1.center - y‖ / (2 : ℝ) ^ t) ^ (-((n : ℝ) + 1)) =
      (fun k : Fin n → ℤ => (1 + ‖(fun i => ((k i : ℝ) + 1 / 2) / (2 : ℝ) ^ m) -
        (fun i => y i / (2 : ℝ) ^ t)‖) ^ (-((n : ℝ) + 1))) I.1.pos := by
    intro I hI
    simp only
    rw [g2b_norm_div _ hpos]
    congr 3
    funext i
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, DyadicCube.center, DyadicCube.side,
      hS I hI]
    rw [htm]
    have h1 : (2 : ℝ) ^ s ≠ 0 := by positivity
    have h2 : (2 : ℝ) ^ m ≠ 0 := by positivity
    field_simp
  rw [Finset.sum_congr rfl e, hratio]
  exact g2b_sum_pos_le S s hS _ (fun k => Real.rpow_nonneg (by positivity) _) _
    (fun u => hC₂ m _ u)
theorem g2b_wsum_bound : ∃ C₃, 0 ≤ C₃ ∧ ∀ (u : ℤ) (x : Fin n → ℝ) (S : Finset (DyadicCube n × Λ)),
    (∀ K ∈ S, K.1.scale = u) →
      ∑ K ∈ S, |W.w K x| ≤ C₃ * (Real.sqrt (((2 : ℝ) ^ u) ^ n))⁻¹ := by
  obtain ⟨C, hC⟩ := W.decay_w ((n : ℝ) + 1)
  obtain ⟨C₁, hC₁0, hC₁⟩ := g2b_lattice_scale (n := n) (Λ := Λ)
  refine ⟨max C 0 * (Fintype.card Λ * C₁), by positivity, fun u x S hS => ?_⟩
  have hside : ∀ K ∈ S, K.1.side = (2 : ℝ) ^ u := fun K hK => by
    rw [DyadicCube.side, hS K hK]
  calc ∑ K ∈ S, |W.w K x|
      ≤ ∑ K ∈ S, max C 0 * (Real.sqrt (((2 : ℝ) ^ u) ^ n))⁻¹ *
          (1 + ‖x - K.1.center‖ / K.1.side) ^ (-((n : ℝ) + 1)) := by
        refine Finset.sum_le_sum fun K hK => ?_
        refine (hC K x).trans ?_
        rw [hside K hK]
        gcongr
        exact le_max_left _ _
    _ = max C 0 * (Real.sqrt (((2 : ℝ) ^ u) ^ n))⁻¹ *
          ∑ K ∈ S, (1 + ‖x - K.1.center‖ / K.1.side) ^ (-((n : ℝ) + 1)) := by
        rw [Finset.mul_sum]
    _ ≤ max C 0 * (Real.sqrt (((2 : ℝ) ^ u) ^ n))⁻¹ * (Fintype.card Λ * C₁) :=
        mul_le_mul_of_nonneg_left (hC₁ u x S hS) (by positivity)
    _ = _ := by ring

theorem g2b_summable (I J : DyadicCube n × Λ) (u : ℤ) :
    Summable (fun K : {K : DyadicCube n × Λ // K.1.scale = u ∧ K ≠ I ∧ K ≠ J} =>
      Real.sqrt (((2 : ℝ) ^ u) ^ n) * |∫ x, W.w I x * W.w J x * W.w K x|) := by
  classical
  obtain ⟨C₃, hC₃0, hC₃⟩ := W.g2b_wsum_bound
  set σ := Real.sqrt (((2 : ℝ) ^ u) ^ n) with hσ
  have hσpos : 0 < σ := Real.sqrt_pos.mpr (by positivity)
  have hIJ : Integrable (fun x => |W.w I x * W.w J x|) :=
    ((W.memLp_w I 2).integrable_mul (W.memLp_w J 2)).abs
  refine summable_of_sum_le (c := C₃ * ∫ x, |W.w I x * W.w J x|)
    (fun K => mul_nonneg hσpos.le (abs_nonneg _)) (fun s => ?_)
  have hint : ∀ K : DyadicCube n × Λ, Integrable (fun x => |W.w I x * W.w J x| * |W.w K x|) := by
    intro K
    refine (W.g2b_int3 I J K).abs.congr (Eventually.of_forall fun x => ?_)
    simp only [abs_mul]
  set S := s.map (Function.Embedding.subtype _) with hSdef
  have hS : ∀ K ∈ S, K.1.scale = u := by
    intro K hK
    rw [hSdef, Finset.mem_map] at hK
    obtain ⟨K', _, rfl⟩ := hK
    exact K'.2.1
  calc ∑ K ∈ s, σ * |∫ x, W.w I x * W.w J x * W.w K.1 x|
      = ∑ K ∈ S, σ * |∫ x, W.w I x * W.w J x * W.w K x| := by
        rw [hSdef, Finset.sum_map]; rfl
    _ ≤ ∑ K ∈ S, σ * ∫ x, |W.w I x * W.w J x| * |W.w K x| := by
        refine Finset.sum_le_sum fun K _ => mul_le_mul_of_nonneg_left ?_ hσpos.le
        refine abs_integral_le_integral_abs.trans_eq ?_
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only [abs_mul]
    _ = σ * ∫ x, |W.w I x * W.w J x| * ∑ K ∈ S, |W.w K x| := by
        rw [← Finset.mul_sum, ← integral_finsetSum _ (fun K _ => hint K)]
        congr 1
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only [Finset.mul_sum]
    _ ≤ σ * ∫ x, |W.w I x * W.w J x| * (C₃ * σ⁻¹) := by
        refine mul_le_mul_of_nonneg_left ?_ hσpos.le
        refine integral_mono ?_ (hIJ.mul_const _) (fun x => ?_)
        · have : Integrable (fun x => ∑ K ∈ S, |W.w I x * W.w J x| * |W.w K x|) :=
            integrable_finsetSum _ (fun K _ => hint K)
          refine this.congr (Eventually.of_forall fun x => ?_)
          simp only [Finset.mul_sum]
        · exact mul_le_mul_of_nonneg_left (hC₃ u x S hS) (abs_nonneg _)
    _ = C₃ * ∫ x, |W.w I x * W.w J x| := by
        rw [integral_mul_const]
        field_simp

theorem g2b_K_bound : ∃ C, 0 ≤ C ∧ ∀ I J : DyadicCube n × Λ, I ≠ J → I.1.scale ≤ J.1.scale →
    ∀ u : ℤ, J.1.scale ≤ u → ∀ T : Finset (DyadicCube n × Λ),
      (∀ K ∈ T, K.1.scale = u ∧ K ≠ I ∧ K ≠ J) →
      ∑ K ∈ T, Real.sqrt (((2 : ℝ) ^ u) ^ n) * |∫ x, W.w I x * W.w J x * W.w K x| ≤
        C * (I.1.side / (2 : ℝ) ^ u) ^ (1 / 2 : ℝ) * (I.1.side / J.1.side) ^ ((n : ℝ) / 2) *
          (1 + ‖I.1.center - J.1.center‖ / J.1.side) ^ (-((n : ℝ) + 1)) := by
  classical
  obtain ⟨C, hC⟩ := W.triple_bound
  refine ⟨|C|, abs_nonneg _, fun I J hIJ hsc u hu T hT => ?_⟩
  have hsum := W.g2b_summable I J u
  rw [← Finset.sum_subtype_of_mem _ hT]
  refine (hsum.sum_le_tsum (T.subtype _) (fun K _ => mul_nonneg (Real.sqrt_nonneg _)
    (abs_nonneg _))).trans ((hC I J hIJ hsc u hu).trans ?_)
  have := I.1.side_pos; have := J.1.side_pos
  gcongr
  exact le_abs_self C
omit [Fintype Λ] in
theorem g2b_two_pow_half (a u : ℤ) :
    ((2 : ℝ) ^ a / (2 : ℝ) ^ u) ^ (1 / 2 : ℝ) = (2 : ℝ) ^ (((a : ℝ) - u) / 2) := by
  rw [← zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), ← Real.rpow_intCast,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  push_cast
  ring_nf

omit [Fintype Λ] in
theorem g2b_geom (S : Finset ℤ) (a b : ℤ) :
    ∑ u ∈ S, (if b ≤ u then ((2 : ℝ) ^ a / (2 : ℝ) ^ u) ^ (1 / 2 : ℝ) else 0) ≤
      (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ * ((2 : ℝ) ^ a / (2 : ℝ) ^ b) ^ (1 / 2 : ℝ) := by
  set r : ℝ := (2 : ℝ) ^ (-(1 / 2 : ℝ)) with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have key : ∀ u : ℤ, b ≤ u → ((2 : ℝ) ^ a / (2 : ℝ) ^ u) ^ (1 / 2 : ℝ) =
      ((2 : ℝ) ^ a / (2 : ℝ) ^ b) ^ (1 / 2 : ℝ) * r ^ (u - b).toNat := by
    intro u hu
    rw [g2b_two_pow_half, g2b_two_pow_half, hr, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    have h1 : (((u - b).toNat : ℤ) : ℝ) = ((u - b : ℤ) : ℝ) := by
      rw [Int.toNat_of_nonneg (by omega)]
    push_cast at h1
    rw [h1]
    ring
  have hX : 0 ≤ ((2 : ℝ) ^ a / (2 : ℝ) ^ b) ^ (1 / 2 : ℝ) := by positivity
  calc ∑ u ∈ S, (if b ≤ u then ((2 : ℝ) ^ a / (2 : ℝ) ^ u) ^ (1 / 2 : ℝ) else 0)
      = ((2 : ℝ) ^ a / (2 : ℝ) ^ b) ^ (1 / 2 : ℝ) *
          ∑ u ∈ S, (if b ≤ u then r ^ (u - b).toNat else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        split_ifs with h
        · exact key u h
        · simp
    _ ≤ ((2 : ℝ) ^ a / (2 : ℝ) ^ b) ^ (1 / 2 : ℝ) * (1 - r)⁻¹ :=
        mul_le_mul_of_nonneg_left (elem_aux_geom_bound hr0 hr1 S (fun u => b ≤ u)
          (fun u => (u - b).toNat) (by intro x _ y _ hx hy hxy; omega)) hX
    _ = _ := mul_comm _ _

open Classical in
/-- The sum over the third (largest-scale) cube. -/
theorem g2b_IJ_bound : ∃ C, 0 ≤ C ∧ ∀ δ > 0, ∀ (F : Finset (DyadicCube n × Λ))
    (a : DyadicCube n × Λ → ℝ), (∀ I ∈ F, |a I| ≤ δ * Real.sqrt (I.1.side ^ n)) →
    ∀ I J : DyadicCube n × Λ, I ≠ J → I.1.scale ≤ J.1.scale →
      ∑ K ∈ F, (if J.1.scale ≤ K.1.scale ∧ K ≠ I ∧ K ≠ J then
          |a K| * |∫ x, W.w I x * W.w J x * W.w K x| else 0) ≤
        δ * C * (I.1.side / J.1.side) ^ (1 / 2 : ℝ) * (I.1.side / J.1.side) ^ ((n : ℝ) / 2) *
          (1 + ‖I.1.center - J.1.center‖ / J.1.side) ^ (-((n : ℝ) + 1)) := by
  classical
  obtain ⟨C, hC0, hC⟩ := W.g2b_K_bound
  set G : ℝ := (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ with hG
  have hG0 : 0 ≤ G := by
    have : (2 : ℝ) ^ (-(1 / 2 : ℝ)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
    rw [hG]; exact inv_nonneg.mpr (by linarith)
  refine ⟨C * G, mul_nonneg hC0 hG0, fun δ hδ F a ha I J hIJ hsc => ?_⟩
  set X : ℝ := (I.1.side / J.1.side) ^ ((n : ℝ) / 2) *
    (1 + ‖I.1.center - J.1.center‖ / J.1.side) ^ (-((n : ℝ) + 1)) with hX
  have hX0 : 0 ≤ X := by
    have := I.1.side_pos; have := J.1.side_pos
    positivity
  set f : DyadicCube n × Λ → ℝ := fun K =>
    Real.sqrt (((2 : ℝ) ^ K.1.scale) ^ n) * |∫ x, W.w I x * W.w J x * W.w K x| with hf
  set S : Finset ℤ := F.image (fun K => K.1.scale) with hS
  have hmaps : ∀ K ∈ F, K.1.scale ∈ S := fun K hK => Finset.mem_image_of_mem _ hK
  calc ∑ K ∈ F, (if J.1.scale ≤ K.1.scale ∧ K ≠ I ∧ K ≠ J then
          |a K| * |∫ x, W.w I x * W.w J x * W.w K x| else 0)
      ≤ ∑ K ∈ F, δ * (if J.1.scale ≤ K.1.scale ∧ K ≠ I ∧ K ≠ J then f K else 0) := by
        refine Finset.sum_le_sum fun K hK => ?_
        split_ifs with h
        · simp only [hf]
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (ha K hK) (abs_nonneg _)
        · simp
    _ = δ * ∑ u ∈ S, ∑ K ∈ F with K.1.scale = u,
          (if J.1.scale ≤ K.1.scale ∧ K ≠ I ∧ K ≠ J then f K else 0) := by
        rw [← Finset.mul_sum, Finset.sum_fiberwise_of_maps_to hmaps]
    _ ≤ δ * ∑ u ∈ S, (if J.1.scale ≤ u then
          C * (I.1.side / (2 : ℝ) ^ u) ^ (1 / 2 : ℝ) * X else 0) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ => ?_) hδ.le
        split_ifs with hu
        · have e : ∑ K ∈ F with K.1.scale = u,
              (if J.1.scale ≤ K.1.scale ∧ K ≠ I ∧ K ≠ J then f K else 0) =
              ∑ K ∈ (F.filter (fun K => K.1.scale = u)).filter (fun K => K ≠ I ∧ K ≠ J),
                Real.sqrt (((2 : ℝ) ^ u) ^ n) * |∫ x, W.w I x * W.w J x * W.w K x| := by
            conv_rhs => rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun K hK => ?_
            rw [Finset.mem_filter] at hK
            rw [hK.2]
            simp only [hu, true_and, hf, hK.2]
          rw [e]
          have := hC I J hIJ hsc u hu
            ((F.filter (fun K => K.1.scale = u)).filter (fun K => K ≠ I ∧ K ≠ J)) (by
              intro K hK
              simp only [Finset.mem_filter] at hK
              exact ⟨hK.1.2, hK.2⟩)
          refine this.trans (le_of_eq ?_)
          rw [hX]; ring
        · refine le_of_eq (Finset.sum_eq_zero fun K hK => ?_)
          rw [Finset.mem_filter] at hK
          rw [hK.2]
          simp [hu]
    _ = δ * (C * X * ∑ u ∈ S, (if J.1.scale ≤ u then
          ((2 : ℝ) ^ I.1.scale / (2 : ℝ) ^ u) ^ (1 / 2 : ℝ) else 0)) := by
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        split_ifs
        · simp only [DyadicCube.side]; ring
        · simp
    _ ≤ δ * (C * X * (G * ((2 : ℝ) ^ I.1.scale / (2 : ℝ) ^ J.1.scale) ^ (1 / 2 : ℝ))) := by
        gcongr
        exact g2b_geom S _ _
    _ = δ * (C * G) * (I.1.side / J.1.side) ^ (1 / 2 : ℝ) * (I.1.side / J.1.side) ^ ((n : ℝ) / 2) *
          (1 + ‖I.1.center - J.1.center‖ / J.1.side) ^ (-((n : ℝ) + 1)) := by
        simp only [hX, DyadicCube.side]; ring
omit [Fintype Λ] in
/-- The interaction matrix of two scales. -/
def g2b_M (I J : DyadicCube n × Λ) : ℝ :=
  (I.1.side / J.1.side) ^ ((n : ℝ) / 2) *
    (1 + ‖I.1.center - J.1.center‖ / J.1.side) ^ (-((n : ℝ) + 1))

omit [Fintype Λ] in
theorem g2b_M_nonneg (I J : DyadicCube n × Λ) : 0 ≤ g2b_M I J := by
  have := I.1.side_pos; have := J.1.side_pos
  unfold g2b_M; positivity

theorem g2b_pair_scales : ∃ C₄, 0 ≤ C₄ ∧ ∀ (F : Finset (DyadicCube n × Λ))
    (a : DyadicCube n × Λ → ℝ) (s t : ℤ), s ≤ t →
      ∑ I ∈ F with I.1.scale = s, ∑ J ∈ F with J.1.scale = t, g2b_M I J * |a I| * |a J| ≤
        C₄ * Real.sqrt (∑ I ∈ F with I.1.scale = s, a I ^ 2) *
          Real.sqrt (∑ J ∈ F with J.1.scale = t, a J ^ 2) := by
  classical
  obtain ⟨C₁, hC₁0, hC₁⟩ := g2b_lattice_scale (n := n) (Λ := Λ)
  obtain ⟨C₂, hC₂0, hC₂⟩ := g2b_fine_scale (n := n) (Λ := Λ)
  refine ⟨Real.sqrt ((Fintype.card Λ * C₁) * (Fintype.card Λ * C₂)), Real.sqrt_nonneg _,
    fun F a s t hst => ?_⟩
  set ρ : ℝ := (2 : ℝ) ^ s / (2 : ℝ) ^ t with hρ
  have hρ0 : 0 < ρ := by positivity
  have hM : ∀ I ∈ F.filter (fun I => I.1.scale = s), ∀ J ∈ F.filter (fun J => J.1.scale = t),
      g2b_M I J = ρ ^ ((n : ℝ) / 2) *
        (1 + ‖I.1.center - J.1.center‖ / J.1.side) ^ (-((n : ℝ) + 1)) := by
    intro I hI J hJ
    rw [Finset.mem_filter] at hI hJ
    simp only [g2b_M, DyadicCube.side, hI.2, hJ.2, hρ]
  have hsch := schur_test (F.filter (fun I => I.1.scale = s)) (F.filter (fun J => J.1.scale = t))
    g2b_M g2b_M_nonneg (R := Fintype.card Λ * C₁ * ρ ^ ((n : ℝ) / 2))
    (C := Fintype.card Λ * C₂ * ((2 : ℝ) ^ t / (2 : ℝ) ^ s) ^ n * ρ ^ ((n : ℝ) / 2))
    (fun I hI => by
      rw [Finset.sum_congr rfl (hM I hI), ← Finset.mul_sum, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact hC₁ t I.1.center _ (fun J hJ => (Finset.mem_filter.mp hJ).2))
    (fun J hJ => by
      rw [Finset.sum_congr rfl (fun I hI => hM I hI J hJ), ← Finset.mul_sum, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have hJs : J.1.side = (2 : ℝ) ^ t := by
        rw [DyadicCube.side, (Finset.mem_filter.mp hJ).2]
      rw [hJs]
      refine (hC₂ s t hst J.1.center _ (fun I hI => (Finset.mem_filter.mp hI).2)).trans
        (le_of_eq (by ring)))
    a a
  refine hsch.trans (le_of_eq ?_)
  congr 3
  have h1 : ρ ^ ((n : ℝ) / 2) * ρ ^ ((n : ℝ) / 2) = ρ ^ n := by
    rw [← Real.rpow_add hρ0, ← Real.rpow_natCast]; congr 1; ring
  have h2 : ρ ^ n * ((2 : ℝ) ^ t / (2 : ℝ) ^ s) ^ n = 1 := by
    rw [← mul_pow, hρ]
    have : (2 : ℝ) ^ s / (2 : ℝ) ^ t * ((2 : ℝ) ^ t / (2 : ℝ) ^ s) = 1 := by
      field_simp
    rw [this, one_pow]
  calc Fintype.card Λ * C₁ * ρ ^ ((n : ℝ) / 2) *
        (Fintype.card Λ * C₂ * ((2 : ℝ) ^ t / (2 : ℝ) ^ s) ^ n * ρ ^ ((n : ℝ) / 2))
      = (Fintype.card Λ * C₁) * (Fintype.card Λ * C₂) *
          ((ρ ^ ((n : ℝ) / 2) * ρ ^ ((n : ℝ) / 2)) * ((2 : ℝ) ^ t / (2 : ℝ) ^ s) ^ n) := by ring
    _ = _ := by rw [h1, h2, mul_one]
theorem g2b_scale_assembly : ∃ C₅, 0 ≤ C₅ ∧ ∀ (F : Finset (DyadicCube n × Λ))
    (a : DyadicCube n × Λ → ℝ),
      ∑ I ∈ F, ∑ J ∈ F, (if I.1.scale ≤ J.1.scale then
          (I.1.side / J.1.side) ^ (1 / 2 : ℝ) * g2b_M I J * |a I| * |a J| else 0) ≤
        C₅ * ∑ I ∈ F, a I ^ 2 := by
  classical
  obtain ⟨C₄, hC₄0, hC₄⟩ := g2b_pair_scales (n := n) (Λ := Λ)
  have hr1 : (2 : ℝ) ^ (-(1 / 2 : ℝ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  refine ⟨C₄ * (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹,
    mul_nonneg hC₄0 (inv_nonneg.mpr (by linarith)), fun F a => ?_⟩
  set S : Finset ℤ := F.image (fun K => K.1.scale) with hS
  have hmaps : ∀ K ∈ F, K.1.scale ∈ S := fun K hK => Finset.mem_image_of_mem _ hK
  set e : ℤ → ℝ := fun s => Real.sqrt (∑ I ∈ F with I.1.scale = s, a I ^ 2) with he
  have he0 : ∀ s, 0 ≤ e s := fun s => Real.sqrt_nonneg _
  set φ : DyadicCube n × Λ → DyadicCube n × Λ → ℝ := fun I J =>
    if I.1.scale ≤ J.1.scale then
      (I.1.side / J.1.side) ^ (1 / 2 : ℝ) * g2b_M I J * |a I| * |a J| else 0 with hφ
  have hA : ∑ I ∈ F, ∑ J ∈ F, φ I J =
      ∑ s ∈ S, ∑ t ∈ S, ∑ I ∈ F with I.1.scale = s, ∑ J ∈ F with J.1.scale = t, φ I J := by
    calc ∑ I ∈ F, ∑ J ∈ F, φ I J
        = ∑ I ∈ F, ∑ t ∈ S, ∑ J ∈ F with J.1.scale = t, φ I J :=
          Finset.sum_congr rfl fun I _ => (Finset.sum_fiberwise_of_maps_to hmaps _).symm
      _ = ∑ s ∈ S, ∑ I ∈ F with I.1.scale = s, ∑ t ∈ S, ∑ J ∈ F with J.1.scale = t, φ I J :=
          (Finset.sum_fiberwise_of_maps_to hmaps _).symm
      _ = _ := Finset.sum_congr rfl fun s _ => Finset.sum_comm
  have hB : ∀ s t : ℤ, ∑ I ∈ F with I.1.scale = s, ∑ J ∈ F with J.1.scale = t, φ I J ≤
      C₄ * (if s ≤ t then (2 : ℝ) ^ (-((1 / 2 : ℝ) * ((t : ℝ) - s))) * e s * e t else 0) := by
    intro s t
    by_cases hst : s ≤ t
    · rw [g2b_ite_pos hst]
      have e1 : ∑ I ∈ F with I.1.scale = s, ∑ J ∈ F with J.1.scale = t, φ I J =
          (2 : ℝ) ^ (-((1 / 2 : ℝ) * ((t : ℝ) - s))) *
            ∑ I ∈ F with I.1.scale = s, ∑ J ∈ F with J.1.scale = t, g2b_M I J * |a I| * |a J| := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun I hI => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun J hJ => ?_
        rw [Finset.mem_filter] at hI hJ
        simp only [hφ, hI.2, hJ.2, hst, ite_true, DyadicCube.side]
        rw [g2b_two_pow_half]
        have : ((s : ℝ) - t) / 2 = -((1 / 2 : ℝ) * ((t : ℝ) - s)) := by ring
        rw [this]; ring
      rw [e1]
      calc (2 : ℝ) ^ (-((1 / 2 : ℝ) * ((t : ℝ) - s))) *
            ∑ I ∈ F with I.1.scale = s, ∑ J ∈ F with J.1.scale = t, g2b_M I J * |a I| * |a J|
          ≤ (2 : ℝ) ^ (-((1 / 2 : ℝ) * ((t : ℝ) - s))) * (C₄ * e s * e t) :=
            mul_le_mul_of_nonneg_left (hC₄ F a s t hst) (by positivity)
        _ = _ := by ring
    · rw [g2b_ite_neg hst, mul_zero]
      refine le_of_eq (Finset.sum_eq_zero fun I hI => Finset.sum_eq_zero fun J hJ => ?_)
      rw [Finset.mem_filter] at hI hJ
      simp only [hφ, hI.2, hJ.2, hst, ite_false]
  have hD : ∑ s ∈ S, e s ^ 2 = ∑ I ∈ F, a I ^ 2 := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [he]
    exact Real.sq_sqrt (Finset.sum_nonneg fun I _ => sq_nonneg _)
  calc ∑ I ∈ F, ∑ J ∈ F, φ I J
      = ∑ s ∈ S, ∑ t ∈ S, ∑ I ∈ F with I.1.scale = s, ∑ J ∈ F with J.1.scale = t, φ I J := hA
    _ ≤ ∑ s ∈ S, ∑ t ∈ S,
          C₄ * (if s ≤ t then (2 : ℝ) ^ (-((1 / 2 : ℝ) * ((t : ℝ) - s))) * e s * e t else 0) :=
        Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun t _ => hB s t
    _ = C₄ * ∑ s ∈ S, ∑ t ∈ S,
          (if s ≤ t then (2 : ℝ) ^ (-((1 / 2 : ℝ) * ((t : ℝ) - s))) * e s * e t else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.mul_sum]
    _ ≤ C₄ * ((1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ * ∑ s ∈ S, e s ^ 2) :=
        mul_le_mul_of_nonneg_left (scale_sum (by norm_num) S e he0) hC₄0
    _ = _ := by rw [hD]; ring
omit [Fintype Λ] in
theorem g2b_sym {α : Type*} (F : Finset α) (σ : α → ℤ) (f : α → α → α → ℝ)
    (hf0 : ∀ I J K, 0 ≤ f I J K) (h12 : ∀ I J K, f I J K = f J I K)
    (h23 : ∀ I J K, f I J K = f I K J) :
    ∑ I ∈ F, ∑ J ∈ F, ∑ K ∈ F, f I J K ≤
      6 * ∑ I ∈ F, ∑ J ∈ F, ∑ K ∈ F, (if σ I ≤ σ J ∧ σ J ≤ σ K then f I J K else 0) := by
  set G : α → α → α → ℝ := fun I J K => if σ I ≤ σ J ∧ σ J ≤ σ K then f I J K else 0 with hG
  have hG0 : ∀ I J K, 0 ≤ G I J K := fun I J K => by
    simp only [hG]; split_ifs
    · exact hf0 I J K
    · exact le_rfl
  have hpt : ∀ I J K, f I J K ≤
      G I J K + G I K J + G J I K + G J K I + G K I J + G K J I := by
    intro I J K
    have p1 : f I K J = f I J K := (h23 I J K).symm
    have p2 : f J I K = f I J K := (h12 I J K).symm
    have p3 : f J K I = f I J K := by rw [← h23 J I K, ← h12 I J K]
    have p4 : f K I J = f I J K := by rw [← h12 I K J, ← h23 I J K]
    have p5 : f K J I = f I J K := by rw [← h23 K I J, ← h12 I K J, ← h23 I J K]
    have g1 := hG0 I J K; have g2 := hG0 I K J; have g3 := hG0 J I K
    have g4 := hG0 J K I; have g5 := hG0 K I J; have g6 := hG0 K J I
    rcases le_total (σ I) (σ J) with a1 | a1 <;> rcases le_total (σ J) (σ K) with a2 | a2 <;>
      rcases le_total (σ I) (σ K) with a3 | a3
    · have : G I J K = f I J K := by simp only [hG]; rw [g2b_ite_pos ⟨a1, a2⟩]
      linarith
    · have : G I J K = f I J K := by simp only [hG]; rw [g2b_ite_pos ⟨a1, a2⟩]
      linarith
    · have : G I K J = f I J K := by simp only [hG]; rw [g2b_ite_pos ⟨a3, a2⟩, p1]
      linarith
    · have : G K I J = f I J K := by simp only [hG]; rw [g2b_ite_pos ⟨a3, a1⟩, p4]
      linarith
    · have : G J I K = f I J K := by simp only [hG]; rw [g2b_ite_pos ⟨a1, a3⟩, p2]
      linarith
    · have : G J K I = f I J K := by simp only [hG]; rw [g2b_ite_pos ⟨a2, a3⟩, p3]
      linarith
    · have : G K J I = f I J K := by simp only [hG]; rw [g2b_ite_pos ⟨a2, a1⟩, p5]
      linarith
    · have : G K J I = f I J K := by simp only [hG]; rw [g2b_ite_pos ⟨a2, a1⟩, p5]
      linarith
  have s1 : ∑ I ∈ F, ∑ J ∈ F, ∑ K ∈ F, G I K J = ∑ I ∈ F, ∑ J ∈ F, ∑ K ∈ F, G I J K :=
    Finset.sum_congr rfl fun I _ => Finset.sum_comm
  have s2 : ∑ I ∈ F, ∑ J ∈ F, ∑ K ∈ F, G J I K = ∑ I ∈ F, ∑ J ∈ F, ∑ K ∈ F, G I J K :=
    Finset.sum_comm
  have s3 : ∑ I ∈ F, ∑ J ∈ F, ∑ K ∈ F, G J K I = ∑ I ∈ F, ∑ J ∈ F, ∑ K ∈ F, G I J K := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun I _ => Finset.sum_comm
  have s4 : ∑ I ∈ F, ∑ J ∈ F, ∑ K ∈ F, G K I J = ∑ I ∈ F, ∑ J ∈ F, ∑ K ∈ F, G I J K := by
    rw [Finset.sum_congr rfl fun I _ => Finset.sum_comm]
    exact Finset.sum_comm
  have s5 : ∑ I ∈ F, ∑ J ∈ F, ∑ K ∈ F, G K J I = ∑ I ∈ F, ∑ J ∈ F, ∑ K ∈ F, G I J K := by
    rw [Finset.sum_congr rfl fun I _ => Finset.sum_comm, Finset.sum_comm]
    exact Finset.sum_congr rfl fun I _ => Finset.sum_comm
  calc ∑ I ∈ F, ∑ J ∈ F, ∑ K ∈ F, f I J K
      ≤ ∑ I ∈ F, ∑ J ∈ F, ∑ K ∈ F,
          (G I J K + G I K J + G J I K + G J K I + G K I J + G K J I) :=
        Finset.sum_le_sum fun I _ => Finset.sum_le_sum fun J _ => Finset.sum_le_sum fun K _ =>
          hpt I J K
    _ = 6 * ∑ I ∈ F, ∑ J ∈ F, ∑ K ∈ F, G I J K := by
        simp only [Finset.sum_add_distrib]
        rw [s1, s2, s3, s4, s5]
        ring
open Classical in
theorem g2b_W3_bound : ∃ C₆, 0 ≤ C₆ ∧ ∀ δ > 0, ∀ (F : Finset (DyadicCube n × Λ))
    (a : DyadicCube n × Λ → ℝ), (∀ I ∈ F, |a I| ≤ δ * Real.sqrt (I.1.side ^ n)) →
      ∑ I ∈ F, ∑ J ∈ F, ∑ K ∈ F, (if I ≠ J ∧ J ≠ K ∧ I ≠ K then
          |a I| * |a J| * |a K| * |∫ x, W.w I x * W.w J x * W.w K x| else 0) ≤
        C₆ * δ * ∑ I ∈ F, a I ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := W.g2b_IJ_bound
  obtain ⟨C₅, hC₅0, hC₅⟩ := g2b_scale_assembly (n := n) (Λ := Λ)
  refine ⟨6 * C * C₅, by positivity, fun δ hδ F a ha => ?_⟩
  set f : DyadicCube n × Λ → DyadicCube n × Λ → DyadicCube n × Λ → ℝ := fun I J K =>
    if I ≠ J ∧ J ≠ K ∧ I ≠ K then
      |a I| * |a J| * |a K| * |∫ x, W.w I x * W.w J x * W.w K x| else 0 with hf
  have hf0 : ∀ I J K, 0 ≤ f I J K := fun I J K => by
    simp only [hf]; split_ifs
    · positivity
    · exact le_rfl
  have h12 : ∀ I J K, f I J K = f J I K := by
    intro I J K
    have hint : ∫ x, W.w I x * W.w J x * W.w K x = ∫ x, W.w J x * W.w I x * W.w K x := by
      congr 1; funext x; ring
    simp only [hf]
    by_cases h : I ≠ J ∧ J ≠ K ∧ I ≠ K
    · rw [g2b_ite_pos h, g2b_ite_pos ⟨h.1.symm, h.2.2, h.2.1⟩, hint]; ring
    · rw [g2b_ite_neg h, g2b_ite_neg (fun h' => h ⟨h'.1.symm, h'.2.2, h'.2.1⟩)]
  have h23 : ∀ I J K, f I J K = f I K J := by
    intro I J K
    have hint : ∫ x, W.w I x * W.w J x * W.w K x = ∫ x, W.w I x * W.w K x * W.w J x := by
      congr 1; funext x; ring
    simp only [hf]
    by_cases h : I ≠ J ∧ J ≠ K ∧ I ≠ K
    · rw [g2b_ite_pos h, g2b_ite_pos ⟨h.2.2, h.2.1.symm, h.1⟩, hint]; ring
    · rw [g2b_ite_neg h, g2b_ite_neg (fun h' => h ⟨h'.2.2, h'.2.1.symm, h'.1⟩)]
  have hsym := g2b_sym F (fun I => I.1.scale) f hf0 h12 h23
  have hIJ : ∀ I ∈ F, ∀ J ∈ F,
      ∑ K ∈ F, (if I.1.scale ≤ J.1.scale ∧ J.1.scale ≤ K.1.scale then f I J K else 0) ≤
        δ * C * (if I.1.scale ≤ J.1.scale then
          (I.1.side / J.1.side) ^ (1 / 2 : ℝ) * g2b_M I J * |a I| * |a J| else 0) := by
    intro I hI J hJ
    by_cases hsc : I.1.scale ≤ J.1.scale
    · rw [g2b_ite_pos hsc]
      by_cases hIJ : I = J
      · have h0 : ∀ K, f I J K = 0 := fun K => by
          simp only [hf]; rw [g2b_ite_neg (fun h => h.1 hIJ)]
        simp only [h0, ite_self, Finset.sum_const_zero]
        have := g2b_M_nonneg I J
        have := I.1.side_pos; have := J.1.side_pos
        positivity
      · have e : ∀ K ∈ F, (if I.1.scale ≤ J.1.scale ∧ J.1.scale ≤ K.1.scale then f I J K else 0) =
            |a I| * |a J| * (if J.1.scale ≤ K.1.scale ∧ K ≠ I ∧ K ≠ J then
              |a K| * |∫ x, W.w I x * W.w J x * W.w K x| else 0) := by
          intro K _
          simp only [hf]
          by_cases hK : J.1.scale ≤ K.1.scale ∧ K ≠ I ∧ K ≠ J
          · rw [g2b_ite_pos ⟨hsc, hK.1⟩, g2b_ite_pos hK,
              g2b_ite_pos ⟨hIJ, fun h => hK.2.2 h.symm, fun h => hK.2.1 h.symm⟩]
            ring
          · rw [g2b_ite_neg hK, mul_zero]
            by_cases hK1 : J.1.scale ≤ K.1.scale
            · rw [g2b_ite_pos ⟨hsc, hK1⟩, g2b_ite_neg]
              intro h
              exact hK ⟨hK1, fun h' => h.2.2 h'.symm, fun h' => h.2.1 h'.symm⟩
            · rw [g2b_ite_neg (fun h => hK1 h.2)]
        rw [Finset.sum_congr rfl e, ← Finset.mul_sum]
        have hb := hC δ hδ F a ha I J hIJ hsc
        calc |a I| * |a J| * ∑ K ∈ F, (if J.1.scale ≤ K.1.scale ∧ K ≠ I ∧ K ≠ J then
              |a K| * |∫ x, W.w I x * W.w J x * W.w K x| else 0)
            ≤ |a I| * |a J| * (δ * C * (I.1.side / J.1.side) ^ (1 / 2 : ℝ) *
                (I.1.side / J.1.side) ^ ((n : ℝ) / 2) *
                (1 + ‖I.1.center - J.1.center‖ / J.1.side) ^ (-((n : ℝ) + 1))) :=
              mul_le_mul_of_nonneg_left hb (by positivity)
          _ = _ := by simp only [g2b_M]; ring
    · rw [g2b_ite_neg hsc, mul_zero]
      refine le_of_eq (Finset.sum_eq_zero fun K _ => ?_)
      rw [g2b_ite_neg (fun h => hsc h.1)]
  calc ∑ I ∈ F, ∑ J ∈ F, ∑ K ∈ F, f I J K
      ≤ 6 * ∑ I ∈ F, ∑ J ∈ F, ∑ K ∈ F,
          (if I.1.scale ≤ J.1.scale ∧ J.1.scale ≤ K.1.scale then f I J K else 0) := hsym
    _ ≤ 6 * ∑ I ∈ F, ∑ J ∈ F, δ * C * (if I.1.scale ≤ J.1.scale then
          (I.1.side / J.1.side) ^ (1 / 2 : ℝ) * g2b_M I J * |a I| * |a J| else 0) := by
        gcongr with I hI J hJ
        exact hIJ I hI J hJ
    _ = 6 * (δ * C) * ∑ I ∈ F, ∑ J ∈ F, (if I.1.scale ≤ J.1.scale then
          (I.1.side / J.1.side) ^ (1 / 2 : ℝ) * g2b_M I J * |a I| * |a J| else 0) := by
        rw [Finset.sum_congr rfl (fun I _ => (Finset.mul_sum F _ (δ * C)).symm),
          ← Finset.mul_sum]
        ring
    _ ≤ 6 * (δ * C) * (C₅ * ∑ I ∈ F, a I ^ 2) :=
        mul_le_mul_of_nonneg_left (hC₅ F a) (by positivity)
    _ = 6 * C * C₅ * δ * ∑ I ∈ F, a I ^ 2 := by ring
omit [Fintype Λ] in
theorem g2b_cube_expand {ι : Type*} (F : Finset ι) (y : ι → ℝ) :
    (∑ i ∈ F, y i) ^ 3 = ∑ i ∈ F, ∑ j ∈ F, ∑ k ∈ F, y i * y j * y k := by
  rw [pow_three, Finset.sum_mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  ring

open Classical in
theorem g2b_identity (F : Finset (DyadicCube n × Λ)) (a : DyadicCube n × Λ → ℝ) :
    (∫ x, (∑ I ∈ F, a I * W.w I x) ^ 3) -
        3 * (∫ x, (∑ I ∈ F, a I * W.w I x) * (∑ I ∈ F, a I ^ 2 * W.w I x ^ 2)) =
      (∑ I ∈ F, ∑ J ∈ F, ∑ K ∈ F, if I ≠ J ∧ J ≠ K ∧ I ≠ K then
          a I * a J * a K * ∫ x, W.w I x * W.w J x * W.w K x else 0)
        - 2 * ∑ I ∈ F, a I ^ 3 * ∫ x, W.w I x ^ 3 := by
  have hint3 := W.g2b_int3
  have hg3 : Integrable (fun x => (∑ I ∈ F, a I * W.w I x) ^ 3) := by
    have : Integrable (fun x => ∑ I ∈ F, ∑ J ∈ F, ∑ K ∈ F,
        (a I * a J * a K) * (W.w I x * W.w J x * W.w K x)) :=
      integrable_finsetSum _ (fun I _ => integrable_finsetSum _ (fun J _ =>
        integrable_finsetSum _ (fun K _ => (hint3 I J K).const_mul _)))
    refine this.congr (Eventually.of_forall fun x => ?_)
    simp only
    rw [g2b_cube_expand]
    refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ =>
      Finset.sum_congr rfl fun K _ => ?_
    ring
  have hgQ : Integrable (fun x => (∑ I ∈ F, a I * W.w I x) * (∑ I ∈ F, a I ^ 2 * W.w I x ^ 2)) := by
    have : Integrable (fun x => ∑ I ∈ F, ∑ J ∈ F,
        (a I * a J ^ 2) * (W.w I x * W.w J x * W.w J x)) :=
      integrable_finsetSum _ (fun I _ => integrable_finsetSum _ (fun J _ =>
        (hint3 I J J).const_mul _))
    refine this.congr (Eventually.of_forall fun x => ?_)
    simp only
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
    ring
  have hTterm : ∀ I J K, Integrable (fun x => if I ≠ J ∧ J ≠ K ∧ I ≠ K then
      a I * W.w I x * (a J * W.w J x) * (a K * W.w K x) else 0) := by
    intro I J K
    by_cases hc : I ≠ J ∧ J ≠ K ∧ I ≠ K
    · simp only [g2b_ite_pos hc]
      refine ((hint3 I J K).const_mul (a I * a J * a K)).congr
        (Eventually.of_forall fun x => ?_)
      simp only; ring
    · simp only [g2b_ite_neg hc]
      exact integrable_zero _ _ _
  have hT : Integrable (fun x => ∑ I ∈ F, ∑ J ∈ F, ∑ K ∈ F, if I ≠ J ∧ J ≠ K ∧ I ≠ K then
      a I * W.w I x * (a J * W.w J x) * (a K * W.w K x) else 0) :=
    integrable_finsetSum _ (fun I _ => integrable_finsetSum _ (fun J _ =>
      integrable_finsetSum _ (fun K _ => hTterm I J K)))
  have hSterm : ∀ I, Integrable (fun x => (a I * W.w I x) ^ 3) := by
    intro I
    refine ((hint3 I I I).const_mul (a I ^ 3)).congr (Eventually.of_forall fun x => ?_)
    simp only; ring
  have hS : Integrable (fun x => ∑ I ∈ F, (a I * W.w I x) ^ 3) :=
    integrable_finsetSum _ (fun I _ => hSterm I)
  rw [← integral_const_mul, ← integral_sub hg3 (hgQ.const_mul 3)]
  have hpt : ∀ x, (∑ I ∈ F, a I * W.w I x) ^ 3 -
      3 * ((∑ I ∈ F, a I * W.w I x) * (∑ I ∈ F, a I ^ 2 * W.w I x ^ 2)) =
      (∑ I ∈ F, ∑ J ∈ F, ∑ K ∈ F, if I ≠ J ∧ J ≠ K ∧ I ≠ K then
        a I * W.w I x * (a J * W.w J x) * (a K * W.w K x) else 0) -
        2 * ∑ I ∈ F, (a I * W.w I x) ^ 3 := by
    intro x
    have := cubic_algebra F (fun I => a I * W.w I x)
    simp only [mul_pow] at this ⊢
    rw [← this]
    ring
  rw [integral_congr_ae (Eventually.of_forall hpt), integral_sub hT (hS.const_mul 2),
    integral_const_mul]
  congr 1
  · rw [integral_finsetSum _ (fun I _ => integrable_finsetSum _ (fun J _ =>
      integrable_finsetSum _ (fun K _ => hTterm I J K)))]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [integral_finsetSum _ (fun J _ => integrable_finsetSum _ (fun K _ => hTterm I J K))]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [integral_finsetSum _ (fun K _ => hTterm I J K)]
    refine Finset.sum_congr rfl fun K _ => ?_
    by_cases hc : I ≠ J ∧ J ≠ K ∧ I ≠ K
    · simp only [g2b_ite_pos hc]
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only; ring
    · simp only [g2b_ite_neg hc, integral_zero]
  · congr 1
    rw [integral_finsetSum _ (fun I _ => hSterm I)]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only; ring
/-- Lemma 4.8 (cubic estimate for small coefficients). -/
theorem cubic_estimate : ∃ B > 0, ∀ δ > 0, ∀ (F : Finset (DyadicCube n × Λ))
    (a : DyadicCube n × Λ → ℝ), (∀ I ∈ F, |a I| ≤ δ * Real.sqrt (I.1.side ^ n)) →
      |(∫ x, (∑ I ∈ F, a I * W.w I x) ^ 3) -
          3 * (∫ x, (∑ I ∈ F, a I * W.w I x) * (∑ I ∈ F, a I ^ 2 * W.w I x ^ 2))| ≤
        B * δ * ∑ I ∈ F, a I ^ 2 := by
  classical
  obtain ⟨C₆, hC₆0, hC₆⟩ := W.g2b_W3_bound
  obtain ⟨C₀, hC₀0, hC₀⟩ := W.g2b_cube_bound
  refine ⟨C₆ + 2 * C₀ + 1, by positivity, fun δ hδ F a ha => ?_⟩
  rw [W.g2b_identity F a]
  have hW3 : |∑ I ∈ F, ∑ J ∈ F, ∑ K ∈ F, (if I ≠ J ∧ J ≠ K ∧ I ≠ K then
      a I * a J * a K * ∫ x, W.w I x * W.w J x * W.w K x else 0)| ≤
      ∑ I ∈ F, ∑ J ∈ F, ∑ K ∈ F, (if I ≠ J ∧ J ≠ K ∧ I ≠ K then
          |a I| * |a J| * |a K| * |∫ x, W.w I x * W.w J x * W.w K x| else 0) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun I _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun J _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun K _ => ?_)
    by_cases hc : I ≠ J ∧ J ≠ K ∧ I ≠ K
    · rw [g2b_ite_pos hc, g2b_ite_pos hc]
      simp only [abs_mul, le_refl]
    · rw [g2b_ite_neg hc, g2b_ite_neg hc, abs_zero]
  have hW1 : |∑ I ∈ F, a I ^ 3 * ∫ x, W.w I x ^ 3| ≤ C₀ * δ * ∑ I ∈ F, a I ^ 2 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun I hI => ?_
    have hs : 0 < Real.sqrt (I.1.side ^ n) := Real.sqrt_pos.mpr (pow_pos I.1.side_pos n)
    have h1 : |a I| * (Real.sqrt (I.1.side ^ n))⁻¹ ≤ δ := by
      rw [← div_eq_mul_inv, div_le_iff₀ hs]; exact ha I hI
    rw [abs_mul, abs_pow]
    calc |a I| ^ 3 * |∫ x, W.w I x ^ 3|
        ≤ |a I| ^ 3 * (C₀ * (Real.sqrt (I.1.side ^ n))⁻¹) :=
          mul_le_mul_of_nonneg_left (hC₀ I) (by positivity)
      _ = C₀ * (|a I| * (Real.sqrt (I.1.side ^ n))⁻¹) * a I ^ 2 := by
          rw [← sq_abs (a I)]; ring
      _ ≤ C₀ * δ * a I ^ 2 := by gcongr
  have hS0 : 0 ≤ δ * ∑ I ∈ F, a I ^ 2 :=
    mul_nonneg hδ.le (Finset.sum_nonneg fun I _ => sq_nonneg _)
  calc _ ≤ |∑ I ∈ F, ∑ J ∈ F, ∑ K ∈ F, (if I ≠ J ∧ J ≠ K ∧ I ≠ K then
          a I * a J * a K * ∫ x, W.w I x * W.w J x * W.w K x else 0)| +
        |2 * ∑ I ∈ F, a I ^ 3 * ∫ x, W.w I x ^ 3| := abs_sub _ _
    _ ≤ C₆ * δ * ∑ I ∈ F, a I ^ 2 + 2 * (C₀ * δ * ∑ I ∈ F, a I ^ 2) := by
        rw [abs_mul, abs_two]
        gcongr
        exact hW3.trans (hC₆ δ hδ F a ha)
    _ ≤ (C₆ + 2 * C₀ + 1) * δ * ∑ I ∈ F, a I ^ 2 := by nlinarith

end WaveletSystem
end SFBelow
