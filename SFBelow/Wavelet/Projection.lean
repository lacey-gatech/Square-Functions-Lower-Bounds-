import SFBelow.Wavelet

/-!
# Projection bounds (paper, Lemma 4.5)

`L⁴` bounds for projections onto arbitrary sets of wavelet indices and for the associated
square functions, via Rademacher averaging.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

noncomputable section

namespace SFBelow
namespace WaveletSystem

variable {n : ℕ} {Λ : Type*} [Fintype Λ] (W : WaveletSystem n Λ)


omit [Fintype Λ] in
theorem g1_lintegral_abs_pow_four (g : (Fin n → ℝ) → ℝ) (hg : AEStronglyMeasurable g) :
    ∫⁻ x, ENNReal.ofReal (|g x| ^ 4) = eLpNorm g 4 volume ^ 4 := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hg]
  simp only [ENNReal.toReal_ofNat]
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num
  refine lintegral_congr fun x => ?_
  simp [Real.enorm_eq_ofReal_abs]

theorem g1_first {U : ℝ} (hU : W.UniformL4Bound U) (F : Finset (DyadicCube n × Λ))
    {f : (Fin n → ℝ) → ℝ} (hf4 : MemLp f 4) :
    eLpNorm (fun x => ∑ I ∈ F, W.coeff f I * W.w I x) 4 volume ≤
      ENNReal.ofReal U * eLpNorm f 4 volume := by
  have := hU F (fun _ => 1) (fun _ => by simp) f hf4
  simpa using this

omit [Fintype Λ] in
theorem g1_pow4_le {U : ℝ} {a b : ℝ≥0∞} (h : a ≤ ENNReal.ofReal U * b) :
    a ^ 4 ≤ ENNReal.ofReal (U ^ 4) * b ^ 4 := by
  rcases le_or_gt 0 U with hU0 | hU0
  · calc a ^ 4 ≤ (ENNReal.ofReal U * b) ^ 4 := pow_le_pow_left₀ zero_le h 4
      _ = ENNReal.ofReal (U ^ 4) * b ^ 4 := by rw [mul_pow, ENNReal.ofReal_pow hU0]
  · rw [ENNReal.ofReal_of_nonpos hU0.le, zero_mul, nonpos_iff_eq_zero] at h
    simp [h]

theorem g1_sum_four_le {ι : Type*} (s : Finset ι) (b : ι → ℝ) :
    ∑ i ∈ s, b i ^ 4 ≤ (∑ i ∈ s, b i ^ 2) ^ 2 := by
  have := Finset.sum_sq_le_sq_sum_of_nonneg (s := s) (f := fun i => b i ^ 2) (fun i _ => by positivity)
  simpa [← pow_mul] using this

open Classical in
omit [Fintype Λ] in
/-- Sign vector on `F`, extended by `0`. -/
def g1_sign (F : Finset (DyadicCube n × Λ)) (ε : {I // I ∈ F} → Bool) (I : DyadicCube n × Λ) : ℝ :=
  if h : I ∈ F then (if ε ⟨I, h⟩ then 1 else -1) else 0

omit [Fintype Λ] in
theorem g1_sign_abs_le (F : Finset (DyadicCube n × Λ)) (ε : {I // I ∈ F} → Bool)
    (I : DyadicCube n × Λ) : |g1_sign F ε I| ≤ 1 := by
  unfold g1_sign
  split_ifs <;> simp

open Classical in
omit [Fintype Λ] in
theorem g1_pointwise (F : Finset (DyadicCube n × Λ)) (c : DyadicCube n × Λ → ℝ) :
    2 ^ F.card * (∑ I ∈ F, c I ^ 2) ^ 2 ≤
      ∑ ε : ({I // I ∈ F} → Bool), |∑ I ∈ F, g1_sign F ε I * c I| ^ 4 := by
  classical
  have key := rademacher_fourth (ι := {I // I ∈ F}) (fun i => c i.1)
  have e1 : ∀ ε : {I // I ∈ F} → Bool, ∑ I ∈ F, g1_sign F ε I * c I =
      ∑ i : {I // I ∈ F}, (if ε i then (1:ℝ) else -1) * c i.1 := by
    intro ε
    rw [← Finset.sum_coe_sort F]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [g1_sign, i.2]
  have e2 : ∑ i : {I // I ∈ F}, c i.1 ^ 2 = ∑ I ∈ F, c I ^ 2 :=
    Finset.sum_coe_sort F (fun I => c I ^ 2)
  have e4 : ∑ i : {I // I ∈ F}, c i.1 ^ 4 = ∑ I ∈ F, c I ^ 4 :=
    Finset.sum_coe_sort F (fun I => c I ^ 4)
  simp_rw [e1, Even.pow_abs (by decide : Even 4)]
  rw [key, e2, e4, Fintype.card_coe]
  have := g1_sum_four_le F c
  have h2 : (0:ℝ) < 2 ^ F.card := by positivity
  apply mul_le_mul_of_nonneg_left _ h2.le
  linarith

open Classical in
theorem g1_second {U : ℝ} (hU : W.UniformL4Bound U) (F : Finset (DyadicCube n × Λ))
    {f : (Fin n → ℝ) → ℝ} (hf4 : MemLp f 4) :
    ∫⁻ x, ENNReal.ofReal (∑ I ∈ F, W.coeff f I ^ 2 * W.w I x ^ 2) ^ 2 ≤
      ENNReal.ofReal (U ^ 4) * ∫⁻ x, ENNReal.ofReal (|f x| ^ 4) := by
  classical
  set T : ({I // I ∈ F} → Bool) → (Fin n → ℝ) → ℝ :=
    fun ε x => ∑ I ∈ F, g1_sign F ε I * W.coeff f I * W.w I x with hT
  have hTm : ∀ ε, Measurable (T ε) := fun ε =>
    Finset.measurable_sum _ fun I _ => (W.measurable_w I).const_mul _
  have hpt : ∀ x, (2:ℝ≥0∞) ^ F.card * ENNReal.ofReal (∑ I ∈ F, W.coeff f I ^ 2 * W.w I x ^ 2) ^ 2
      ≤ ∑ ε, ENNReal.ofReal (|T ε x| ^ 4) := by
    intro x
    have h := g1_pointwise F (fun I => W.coeff f I * W.w I x)
    rw [← ENNReal.ofReal_sum_of_nonneg (fun ε _ => by positivity),
      ← ENNReal.ofReal_pow (Finset.sum_nonneg fun I _ => by positivity),
      show (2:ℝ≥0∞) ^ F.card = ENNReal.ofReal (2 ^ F.card) by
        rw [ENNReal.ofReal_pow (by norm_num)]; simp,
      ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    convert h using 4 with ε
    · simp [mul_pow]
    · simp [T, mul_assoc]
  have hbound : ∀ ε, ∫⁻ x, ENNReal.ofReal (|T ε x| ^ 4) ≤
      ENNReal.ofReal (U ^ 4) * ∫⁻ x, ENNReal.ofReal (|f x| ^ 4) := by
    intro ε
    rw [g1_lintegral_abs_pow_four _ (hTm ε).aestronglyMeasurable,
      g1_lintegral_abs_pow_four _ hf4.aestronglyMeasurable]
    exact g1_pow4_le (hU F (g1_sign F ε) (g1_sign_abs_le F ε) f hf4)
  have h2 : (2:ℝ≥0∞) ^ F.card * ∫⁻ x, ENNReal.ofReal (∑ I ∈ F, W.coeff f I ^ 2 * W.w I x ^ 2) ^ 2
      ≤ (2:ℝ≥0∞) ^ F.card * (ENNReal.ofReal (U ^ 4) * ∫⁻ x, ENNReal.ofReal (|f x| ^ 4)) := by
    rw [← lintegral_const_mul' _ _ (by simp)]
    calc _ ≤ ∫⁻ x, ∑ ε, ENNReal.ofReal (|T ε x| ^ 4) := lintegral_mono hpt
      _ = ∑ ε, ∫⁻ x, ENNReal.ofReal (|T ε x| ^ 4) :=
          lintegral_finsetSum _ fun ε _ =>
            ENNReal.measurable_ofReal.comp ((continuous_abs.measurable.comp (hTm ε)).pow_const 4)
      _ ≤ ∑ ε : ({I // I ∈ F} → Bool), ENNReal.ofReal (U ^ 4) * ∫⁻ x, ENNReal.ofReal (|f x| ^ 4) :=
          Finset.sum_le_sum fun ε _ => hbound ε
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          simp
  exact (ENNReal.mul_le_mul_iff_right (by simp) (by simp)).mp h2

/-- Lemma 4.5 for finite sets of indices. -/
theorem finite_projection_bounds {U : ℝ} (hU : W.UniformL4Bound U) (F : Finset (DyadicCube n × Λ))
    {f : (Fin n → ℝ) → ℝ} (_hf2 : MemLp f 2) (hf4 : MemLp f 4) :
    eLpNorm (fun x => ∑ I ∈ F, W.coeff f I * W.w I x) 4 volume ≤ ENNReal.ofReal U * eLpNorm f 4 volume ∧
    ∫⁻ x, ENNReal.ofReal (∑ I ∈ F, W.coeff f I ^ 2 * W.w I x ^ 2) ^ 2 ≤
      ENNReal.ofReal (U ^ 4) * ∫⁻ x, ENNReal.ofReal (|f x| ^ 4) :=
  ⟨W.g1_first hU F hf4, W.g1_second hU F hf4⟩

theorem g1_second_tsum {U : ℝ} (hU : W.UniformL4Bound U) (E : Set (DyadicCube n × Λ))
    {f : (Fin n → ℝ) → ℝ} (hf4 : MemLp f 4) :
    ∫⁻ x, (∑' I : E, ENNReal.ofReal (W.coeff f I ^ 2 * W.w I x ^ 2)) ^ 2 ≤
      ENNReal.ofReal (U ^ 4) * ∫⁻ x, ENNReal.ofReal (|f x| ^ 4) := by
  have hsq : ∀ x, (∑' I : E, ENNReal.ofReal (W.coeff f I ^ 2 * W.w I x ^ 2)) ^ 2 =
      ⨆ s : Finset E, (∑ I ∈ s, ENNReal.ofReal (W.coeff f I ^ 2 * W.w I x ^ 2)) ^ 2 := by
    intro x
    rw [ENNReal.tsum_eq_iSup_sum]
    exact Monotone.map_iSup_of_continuousAt (f := fun y : ℝ≥0∞ => y ^ 2)
      (ENNReal.continuous_pow 2).continuousAt (fun a b h => pow_le_pow_left₀ zero_le h 2) (by simp)
  rw [lintegral_congr hsq, lintegral_iSup_directed]
  · refine iSup_le fun s => ?_
    have := W.g1_second hU (s.map (Function.Embedding.subtype _)) hf4
    calc ∫⁻ x, (∑ I ∈ s, ENNReal.ofReal (W.coeff f I ^ 2 * W.w I x ^ 2)) ^ 2
        = ∫⁻ x, ENNReal.ofReal (∑ I ∈ s.map (Function.Embedding.subtype _),
            W.coeff f I ^ 2 * W.w I x ^ 2) ^ 2 := by
          refine lintegral_congr fun x => ?_
          rw [Finset.sum_map, ENNReal.ofReal_sum_of_nonneg (fun I _ => by positivity)]
          rfl
      _ ≤ _ := this
  · intro s
    have hm : ∀ I : E, Measurable fun x => ENNReal.ofReal (W.coeff f I ^ 2 * W.w I x ^ 2) :=
      fun I => (((W.measurable_w I).pow_const 2).const_mul _).ennreal_ofReal
    exact ((Finset.measurable_sum s fun I _ => hm I).pow_const 2).aemeasurable
  · classical
    intro s t
    refine ⟨s ∪ t, fun x => ?_, fun x => ?_⟩
    · exact pow_le_pow_left₀ zero_le (Finset.sum_le_sum_of_subset Finset.subset_union_left) 2
    · exact pow_le_pow_left₀ zero_le (Finset.sum_le_sum_of_subset Finset.subset_union_right) 2

theorem g1_first_tsum {U : ℝ} (hU : W.UniformL4Bound U) (E : Set (DyadicCube n × Λ))
    {f : (Fin n → ℝ) → ℝ} (hf2 : MemLp f 2) (hf4 : MemLp f 4) :
    eLpNorm ((∑' I : E, inner ℝ (W.basis I) (hf2.toLp f) • W.basis I : Lp ℝ 2 volume) :
        (Fin n → ℝ) → ℝ) 4 volume ≤ ENNReal.ofReal U * eLpNorm f 4 volume := by
  set v := hf2.toLp f with hv
  set h : E → Lp ℝ 2 (volume : Measure (Fin n → ℝ)) :=
    fun I => inner ℝ (W.basis I) v • W.basis I with hh
  have hsum : Summable h := by
    have h1 := (W.basis.hasSum_repr v).summable
    simp_rw [W.basis.repr_apply_apply] at h1
    exact h1.subtype (· ∈ E)
  set g := ∑' I : E, h I with hg
  set G : Finset E → Lp ℝ 2 (volume : Measure (Fin n → ℝ)) := fun s => ∑ I ∈ s, h I with hGdef
  have hGae : ∀ s : Finset E, (⇑(G s) : (Fin n → ℝ) → ℝ) =ᵐ[volume]
      fun x => ∑ I ∈ s.map (Function.Embedding.subtype _), W.coeff f I * W.w I x := by
    intro s
    filter_upwards [Lp.coeFn_fun_finsetSum s h,
      ae_all_iff.mpr fun I : E => Lp.coeFn_smul (inner ℝ (W.basis I) v) (W.basis I),
      ae_all_iff.mpr fun I : E => W.basis_ae_eq_w I] with x h1 h2 h3
    rw [h1, Finset.sum_map]
    refine Finset.sum_congr rfl fun I _ => ?_
    simp only [hh]
    rw [h2 I, Pi.smul_apply, h3 I, smul_eq_mul, hv, W.inner_basis_toLp hf2]
    rfl
  have hG : Tendsto G atTop (𝓝 g) := hsum.hasSum
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'] at hG
  have hmeas := tendstoInMeasure_of_tendsto_eLpNorm (f := fun s => ⇑(G s)) (g := ⇑g)
    (by norm_num : (2:ℝ≥0∞) ≠ 0) hG
  obtain ⟨ns, -, hae⟩ := hmeas.exists_seq_tendsto_ae'
  calc eLpNorm (⇑g) 4 volume ≤ atTop.liminf fun k => eLpNorm (⇑(G (ns k))) 4 volume :=
        Lp.eLpNorm_lim_le_liminf_eLpNorm (fun k => Lp.aestronglyMeasurable _) _
          (Lp.aestronglyMeasurable _) hae
    _ ≤ ENNReal.ofReal U * eLpNorm f 4 volume := by
        refine liminf_le_of_frequently_le' (Frequently.of_forall fun k => ?_)
        rw [eLpNorm_congr_ae (hGae (ns k))]
        exact W.g1_first hU _ hf4

/-- Lemma 4.5 for an arbitrary set of indices `E`. -/
theorem projection_bounds {U : ℝ} (hU : W.UniformL4Bound U) (E : Set (DyadicCube n × Λ))
    {f : (Fin n → ℝ) → ℝ} (hf2 : MemLp f 2) (hf4 : MemLp f 4) :
    eLpNorm ((∑' I : E, inner ℝ (W.basis I) (hf2.toLp f) • W.basis I : Lp ℝ 2 volume) :
        (Fin n → ℝ) → ℝ) 4 volume ≤ ENNReal.ofReal U * eLpNorm f 4 volume ∧
    ∫⁻ x, (∑' I : E, ENNReal.ofReal (W.coeff f I ^ 2 * W.w I x ^ 2)) ^ 2 ≤
      ENNReal.ofReal (U ^ 4) * ∫⁻ x, ENNReal.ofReal (|f x| ^ 4) :=
  ⟨W.g1_first_tsum hU E hf2 hf4, W.g1_second_tsum hU E hf4⟩

/-- `‖S_w f‖₄⁴ ≤ U⁴ ‖f‖₄⁴`. -/
theorem lintegral_sqFunSq_sq_le {U : ℝ} (hU : W.UniformL4Bound U) {f : (Fin n → ℝ) → ℝ}
    (_hf2 : MemLp f 2) (hf4 : MemLp f 4) :
    ∫⁻ x, W.sqFunSq f x ^ 2 ≤ ENNReal.ofReal (U ^ 4) * ∫⁻ x, ENNReal.ofReal (|f x| ^ 4) := by
  have e : ∀ x, W.sqFunSq f x ^ 2 = (∑' I : (Set.univ : Set (DyadicCube n × Λ)),
      ENNReal.ofReal (W.coeff f I ^ 2 * W.w I x ^ 2)) ^ 2 := fun x => by
    rw [sqFunSq, tsum_univ (fun I => ENNReal.ofReal (W.coeff f I ^ 2 * W.w I x ^ 2))]
  rw [lintegral_congr e]
  exact W.g1_second_tsum hU Set.univ hf4

end WaveletSystem
end SFBelow
