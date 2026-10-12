import SFBelow.Wavelet

/-!
# Calderón–Zygmund estimates and the uniform `L⁴` bound (paper, Lemma 4.5)

Size and Hölder bounds for the kernels of the sign-modulated projections `T_ε`, and the
uniform `L⁴` bound `exists_uniformL4Bound`, deduced from the Calderón–Zygmund theorem
`calderonZygmund_L4` (proved in `SFBelow.CalderonZygmund`).
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

noncomputable section

namespace SFBelow
namespace WaveletSystem

theorem g3_geom_low {α r : ℝ} (hα : 0 < α) (hr : 0 < r) (M : Finset ℤ) (p : ℤ → Prop)
    [DecidablePred p] (hp : ∀ m, p m → (2:ℝ) ^ m * r ≤ 1) :
    ∑ m ∈ M with p m, ((2:ℝ) ^ m * r) ^ α ≤ (1 - (1/2 : ℝ) ^ α)⁻¹ := by
  set q : ℝ := (1/2 : ℝ) ^ α with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hα
  rcases (M.filter p).eq_empty_or_nonempty with he | hne
  · rw [he, Finset.sum_empty]; exact (inv_pos.mpr (by linarith)).le
  set K := (M.filter p).max' hne
  have hK : ∀ m ∈ M.filter p, m ≤ K := fun m hm => Finset.le_max' _ m hm
  have hKp : p K := (Finset.mem_filter.mp (Finset.max'_mem _ hne)).2
  have hpt : ∀ m ∈ M.filter p, ((2:ℝ) ^ m * r) ^ α ≤ q ^ (K - m).toNat := by
    intro m hm
    have hmK := hK m hm
    have h1 : (2:ℝ) ^ m * r ≤ (1/2 : ℝ) ^ (K - m).toNat := by
      have e : (2:ℝ) ^ m = (1/2 : ℝ) ^ (K - m).toNat * (2:ℝ) ^ K := by
        rw [one_div, inv_pow, ← zpow_natCast, Int.toNat_of_nonneg (by omega), ← zpow_neg,
          ← zpow_add₀ (by norm_num)]
        congr 1; ring
      rw [e, mul_assoc]
      have := hp K hKp
      have h0 : 0 ≤ (1/2:ℝ) ^ (K - m).toNat := by positivity
      calc _ ≤ (1/2 : ℝ) ^ (K - m).toNat * 1 := mul_le_mul_of_nonneg_left this h0
        _ = _ := mul_one _
    calc ((2:ℝ) ^ m * r) ^ α ≤ ((1/2 : ℝ) ^ (K - m).toNat) ^ α :=
          Real.rpow_le_rpow (by positivity) h1 hα.le
      _ = q ^ (K - m).toNat := by rw [hq, ← Real.rpow_pow_comm (by norm_num)]
  calc ∑ m ∈ M with p m, ((2:ℝ) ^ m * r) ^ α ≤ ∑ m ∈ M with p m, q ^ (K - m).toNat :=
        Finset.sum_le_sum hpt
    _ = ∑ m ∈ M, (if p m then q ^ (K - m).toNat else 0) := Finset.sum_filter _ _
    _ ≤ (1 - q)⁻¹ := by
        refine elem_aux_geom_bound hq0 hq1 M p (fun m => (K - m).toNat) ?_
        intro a ha b hb hpa hpb hab
        have h1 := hK a (Finset.mem_filter.mpr ⟨ha, hpa⟩)
        have h2 := hK b (Finset.mem_filter.mpr ⟨hb, hpb⟩)
        omega

theorem g3_geom_high {α r : ℝ} (hα : 0 < α) (hr : 0 < r) (M : Finset ℤ) (p : ℤ → Prop)
    [DecidablePred p] (hp : ∀ m, p m → 1 ≤ (2:ℝ) ^ m * r) :
    ∑ m ∈ M with p m, ((2:ℝ) ^ m * r) ^ (-α) ≤ (1 - (1/2 : ℝ) ^ α)⁻¹ := by
  set q : ℝ := (1/2 : ℝ) ^ α with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hα
  rcases (M.filter p).eq_empty_or_nonempty with he | hne
  · rw [he, Finset.sum_empty]; exact (inv_pos.mpr (by linarith)).le
  set K := (M.filter p).min' hne
  have hK : ∀ m ∈ M.filter p, K ≤ m := fun m hm => Finset.min'_le _ m hm
  have hKp : p K := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
  have hpt : ∀ m ∈ M.filter p, ((2:ℝ) ^ m * r) ^ (-α) ≤ q ^ (m - K).toNat := by
    intro m hm
    have hmK := hK m hm
    have h1 : (2:ℝ) ^ (m - K).toNat ≤ (2:ℝ) ^ m * r := by
      have e : (2:ℝ) ^ m = (2 : ℝ) ^ (m - K).toNat * (2:ℝ) ^ K := by
        rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), ← zpow_add₀ (by norm_num)]
        congr 1; ring
      rw [e, mul_assoc]
      have := hp K hKp
      have h0 : 0 ≤ (2:ℝ) ^ (m - K).toNat := by positivity
      calc _ = (2 : ℝ) ^ (m - K).toNat * 1 := (mul_one _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left this h0
    have h2 : ((2:ℝ) ^ m * r)⁻¹ ≤ (1/2 : ℝ) ^ (m - K).toNat := by
      rw [one_div, inv_pow]
      exact inv_anti₀ (by positivity) h1
    calc ((2:ℝ) ^ m * r) ^ (-α) = (((2:ℝ) ^ m * r)⁻¹) ^ α := by
          rw [Real.rpow_neg (by positivity), Real.inv_rpow (by positivity)]
      _ ≤ ((1/2 : ℝ) ^ (m - K).toNat) ^ α :=
          Real.rpow_le_rpow (by positivity) h2 hα.le
      _ = q ^ (m - K).toNat := by rw [hq, ← Real.rpow_pow_comm (by norm_num)]
  calc ∑ m ∈ M with p m, ((2:ℝ) ^ m * r) ^ (-α) ≤ ∑ m ∈ M with p m, q ^ (m - K).toNat :=
        Finset.sum_le_sum hpt
    _ = ∑ m ∈ M, (if p m then q ^ (m - K).toNat else 0) := Finset.sum_filter _ _
    _ ≤ (1 - q)⁻¹ := by
        refine elem_aux_geom_bound hq0 hq1 M p (fun m => (m - K).toNat) ?_
        intro a ha b hb hpa hpb hab
        have h1 := hK a (Finset.mem_filter.mpr ⟨ha, hpa⟩)
        have h2 := hK b (Finset.mem_filter.mpr ⟨hb, hpb⟩)
        omega

theorem g3_pt_low {t β N : ℝ} (ht : 0 < t) (hN : 0 ≤ N) :
    t ^ (-β) * (1 + t⁻¹) ^ (-N) ≤ t ^ (N - β) := by
  have h1 : (1 + t⁻¹) ^ (-N) ≤ (t⁻¹) ^ (-N) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
  have h2 : (t⁻¹) ^ (-N) = t ^ N := by rw [Real.inv_rpow ht.le, Real.rpow_neg ht.le, inv_inv]
  calc t ^ (-β) * (1 + t⁻¹) ^ (-N) ≤ t ^ (-β) * t ^ N := by
        rw [← h2]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = t ^ (N - β) := by rw [← Real.rpow_add ht]; ring_nf

theorem g3_pt_high {t β N : ℝ} (ht : 0 < t) (hN : 0 ≤ N) :
    t ^ (-β) * (1 + t⁻¹) ^ (-N) ≤ t ^ (-β) := by
  have : (1 + t⁻¹) ^ (-N) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [inv_pos.mpr ht]) (by linarith)
  calc _ ≤ t ^ (-β) * 1 := mul_le_mul_of_nonneg_left this (by positivity)
    _ = _ := mul_one _

theorem g3_series_norm {β N : ℝ} (hβ : 0 < β) (hβN : β < N) :
    ∃ C, ∀ r : ℝ, 0 < r → ∀ M : Finset ℤ,
      ∑ m ∈ M, ((2:ℝ) ^ m * r) ^ (-β) * (1 + ((2:ℝ) ^ m * r)⁻¹) ^ (-N) ≤ C := by
  refine ⟨(1 - (1/2:ℝ) ^ (N - β))⁻¹ + (1 - (1/2:ℝ) ^ β)⁻¹, fun r hr M => ?_⟩
  rw [← Finset.sum_filter_add_sum_filter_not M (fun m => (2:ℝ) ^ m * r ≤ 1)]
  have hN : 0 ≤ N := by linarith
  refine add_le_add ?_ ?_
  · calc _ ≤ ∑ m ∈ M with (2:ℝ) ^ m * r ≤ 1, ((2:ℝ) ^ m * r) ^ (N - β) :=
          Finset.sum_le_sum fun m _ => g3_pt_low (by positivity) hN
      _ ≤ _ := g3_geom_low (by linarith) hr M _ (fun m h => h)
  · calc _ ≤ ∑ m ∈ M with ¬ (2:ℝ) ^ m * r ≤ 1, ((2:ℝ) ^ m * r) ^ (-β) :=
          Finset.sum_le_sum fun m _ => g3_pt_high (by positivity) hN
      _ ≤ _ := g3_geom_high hβ hr M _ (fun m h => (not_le.mp h).le)

theorem g3_rescale {β N ρ : ℝ} (hρ : 0 < ρ) (m : ℤ) :
    ((2:ℝ) ^ m) ^ (-β) * (1 + ρ / (2:ℝ) ^ m) ^ (-N) =
      ρ ^ (-β) * (((2:ℝ) ^ m * ρ⁻¹) ^ (-β) * (1 + ((2:ℝ) ^ m * ρ⁻¹)⁻¹) ^ (-N)) := by
  have h2 : (0:ℝ) < 2 ^ m := zpow_pos (by norm_num) m
  have e2 : ((2:ℝ) ^ m * ρ⁻¹)⁻¹ = ρ / (2:ℝ) ^ m := by field_simp
  have e1 : ((2:ℝ) ^ m) ^ (-β) = ρ ^ (-β) * ((2:ℝ) ^ m * ρ⁻¹) ^ (-β) := by
    rw [← Real.mul_rpow hρ.le (by positivity)]
    congr 1
    field_simp
  rw [e2, e1]
  ring

theorem g3_series {β N : ℝ} (hβ : 0 < β) (hβN : β < N) :
    ∃ C, ∀ ρ : ℝ, 0 < ρ → ∀ M : Finset ℤ,
      ∑ m ∈ M, ((2:ℝ) ^ m) ^ (-β) * (1 + ρ / (2:ℝ) ^ m) ^ (-N) ≤ C * ρ ^ (-β) := by
  obtain ⟨C, hC⟩ := g3_series_norm hβ hβN
  refine ⟨C, fun ρ hρ M => ?_⟩
  simp_rw [g3_rescale hρ]
  rw [← Finset.mul_sum, mul_comm C]
  exact mul_le_mul_of_nonneg_left (hC _ (inv_pos.mpr hρ) M) (by positivity)

theorem g3_series_small {β N : ℝ} (hβ : 0 ≤ β) (hβN : β + 1/2 ≤ N) :
    ∃ C, ∀ h ρ : ℝ, 0 < h → h ≤ ρ → ∀ M : Finset ℤ,
      ∑ m ∈ M with (2:ℝ) ^ m < h, ((2:ℝ) ^ m) ^ (-β) * (1 + ρ / (2:ℝ) ^ m) ^ (-N) ≤
        C * h ^ (1/2 : ℝ) * ρ ^ (-β - 1/2) := by
  refine ⟨(1 - (1/2:ℝ) ^ (1/2 : ℝ))⁻¹, fun h ρ hh hhρ M => ?_⟩
  have hρ : 0 < ρ := lt_of_lt_of_le hh hhρ
  have hN : 0 ≤ N := by linarith
  have hpt : ∀ m ∈ M.filter (fun m => (2:ℝ) ^ m < h),
      ((2:ℝ) ^ m) ^ (-β) * (1 + ρ / (2:ℝ) ^ m) ^ (-N) ≤
        h ^ (1/2 : ℝ) * ρ ^ (-β - 1/2) * ((2:ℝ) ^ m * h⁻¹) ^ (1/2 : ℝ) := by
    intro m hm
    have hmh : (2:ℝ) ^ m < h := (Finset.mem_filter.mp hm).2
    have h2 : (0:ℝ) < 2 ^ m := zpow_pos (by norm_num) m
    set t := (2:ℝ) ^ m * ρ⁻¹ with ht
    have ht0 : 0 < t := by positivity
    have ht1 : t ≤ 1 := by
      rw [ht, mul_inv_le_iff₀ hρ, one_mul]; linarith
    rw [g3_rescale hρ]
    calc ρ ^ (-β) * (t ^ (-β) * (1 + t⁻¹) ^ (-N)) ≤ ρ ^ (-β) * t ^ (N - β) :=
          mul_le_mul_of_nonneg_left (g3_pt_low ht0 hN) (by positivity)
      _ ≤ ρ ^ (-β) * t ^ (1/2 : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by linarith))
            (by positivity)
      _ = _ := by
          have e : t = ((2:ℝ) ^ m * h⁻¹) * (h * ρ⁻¹) := by
            rw [ht]; field_simp
          rw [e, Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow hh.le (by positivity), Real.inv_rpow hρ.le, ← Real.rpow_neg hρ.le,
            sub_eq_add_neg, Real.rpow_add hρ]
          ring
  calc _ ≤ ∑ m ∈ M with (2:ℝ) ^ m < h,
        h ^ (1/2 : ℝ) * ρ ^ (-β - 1/2) * ((2:ℝ) ^ m * h⁻¹) ^ (1/2 : ℝ) := Finset.sum_le_sum hpt
    _ = h ^ (1/2 : ℝ) * ρ ^ (-β - 1/2) * ∑ m ∈ M with (2:ℝ) ^ m < h,
        ((2:ℝ) ^ m * h⁻¹) ^ (1/2 : ℝ) := by rw [Finset.mul_sum]
    _ ≤ h ^ (1/2 : ℝ) * ρ ^ (-β - 1/2) * (1 - (1/2:ℝ) ^ (1/2 : ℝ))⁻¹ := by
        refine mul_le_mul_of_nonneg_left (g3_geom_low (by norm_num) (inv_pos.mpr hh) M _ ?_)
          (by positivity)
        intro m hm
        rw [mul_inv_le_iff₀ hh, one_mul]; exact hm.le
    _ = _ := by ring

theorem g3_cmp {N a b s : ℝ} (hN : 0 ≤ N) (hs : 0 < s) (ha : 0 ≤ a) (hab : a / 2 ≤ b) :
    (1 + b / s) ^ (-N) ≤ 2 ^ N * (1 + a / s) ^ (-N) := by
  have h1 : (1 + a / s) / 2 ≤ 1 + b / s := by
    have : a / 2 / s ≤ b / s := div_le_div_of_nonneg_right hab hs.le
    have h2 : 0 ≤ a / s := by positivity
    have : (1 + a / s) / 2 = 1 / 2 + a / 2 / s := by ring
    linarith
  calc (1 + b / s) ^ (-N) ≤ ((1 + a / s) / 2) ^ (-N) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by linarith)
    _ = 2 ^ N * (1 + a / s) ^ (-N) := by
        rw [Real.div_rpow (by positivity) (by norm_num),
          Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), div_inv_eq_mul, mul_comm]

variable {n : ℕ} {Λ : Type*} [Fintype Λ] (W : WaveletSystem n Λ)

omit [Fintype Λ] in
theorem g3_smul_sub_center (I : DyadicCube n × Λ) (x : Fin n → ℝ) :
    I.1.side⁻¹ • (x - I.1.center) =
      (I.1.side⁻¹ • x - fun _ => (1/2 : ℝ)) - fun i => (I.1.pos i : ℝ) := by
  ext i
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, DyadicCube.center]
  have := I.1.side_pos
  field_simp
  ring

theorem g3_sum_scale_le {m : ℤ} (G : Finset (DyadicCube n × Λ)) (hG : ∀ I ∈ G, I.1.scale = m)
    (g : (Fin n → ℤ) → ℝ) (hg0 : ∀ k, 0 ≤ g k) (hg : Summable g) :
    ∑ I ∈ G, g I.1.pos ≤ Fintype.card Λ * ∑' k, g k := by
  classical
  rw [← Finset.sum_fiberwise G (fun I => I.2)]
  calc ∑ j : Λ, ∑ I ∈ G with I.2 = j, g I.1.pos ≤ ∑ _j : Λ, ∑' k, g k := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [← Finset.sum_image (f := g) (g := fun I : DyadicCube n × Λ => I.1.pos) ?_]
        · exact hg.sum_le_tsum _ (fun k _ => hg0 k)
        · intro I hI J hJ hIJ
          have hI' := Finset.mem_filter.mp hI
          have hJ' := Finset.mem_filter.mp hJ
          exact Prod.ext (DyadicCube.ext (by rw [hG I hI'.1, hG J hJ'.1]) hIJ)
            (by rw [hI'.2, hJ'.2])
    _ = Fintype.card Λ * ∑' k, g k := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

omit [Fintype Λ] in
theorem g3_side_eq {m : ℤ} {I : DyadicCube n × Λ} (h : I.1.scale = m) :
    I.1.side = (2:ℝ) ^ m := by
  rw [DyadicCube.side, h]

theorem g3_lattice {N : ℝ} (hN : (n : ℝ) < N) : ∃ C, 0 ≤ C ∧ ∀ (m : ℤ)
    (G : Finset (DyadicCube n × Λ)), (∀ I ∈ G, I.1.scale = m) → ∀ x y : Fin n → ℝ,
      ∑ I ∈ G, (1 + ‖x - I.1.center‖ / I.1.side) ^ (-N) * (1 + ‖y - I.1.center‖ / I.1.side) ^ (-N)
        ≤ C * (1 + ‖x - y‖ / (2:ℝ) ^ m) ^ (-N) := by
  obtain ⟨C₀, hC₀⟩ := lattice_conv_le hN
  obtain ⟨C₁, hC₁⟩ := lattice_sum_le hN
  have hN0 : 0 ≤ N := le_trans (Nat.cast_nonneg n) hN.le
  refine ⟨Fintype.card Λ * max C₀ 0, by positivity, fun m G hG x y => ?_⟩
  set s : ℝ := (2:ℝ) ^ m with hs_def
  have hs : 0 < s := zpow_pos (by norm_num) m
  set a : Fin n → ℝ := s⁻¹ • x - fun _ => (1/2 : ℝ) with ha
  set b : Fin n → ℝ := s⁻¹ • y - fun _ => (1/2 : ℝ) with hb
  have key : ∀ I ∈ G, ∀ z : Fin n → ℝ, ‖z - I.1.center‖ / I.1.side =
      ‖(s⁻¹ • z - fun _ => (1/2:ℝ)) - fun i => (I.1.pos i : ℝ)‖ := by
    intro I hI z
    rw [← norm_smul_sub, g3_smul_sub_center, g3_side_eq (hG I hI)]
  have hab : ‖a - b‖ = ‖x - y‖ / s := by
    have : a - b = s⁻¹ • (x - y) := by
      rw [ha, hb, smul_sub]; abel
    rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs), inv_mul_eq_div]
  set g : (Fin n → ℤ) → ℝ := fun k => (1 + ‖a - fun i => (k i : ℝ)‖) ^ (-N) *
    (1 + ‖b - fun i => (k i : ℝ)‖) ^ (-N) with hg_def
  have hg0 : ∀ k, 0 ≤ g k := fun k => by positivity
  have hgs : Summable g := by
    refine (hC₁ a).1.of_nonneg_of_le hg0 (fun k => ?_)
    have h1 : (1 + ‖b - fun i => (k i : ℝ)‖) ^ (-N) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg (b - fun i => (k i : ℝ))])
        (by linarith)
    calc g k ≤ (1 + ‖a - fun i => (k i : ℝ)‖) ^ (-N) * 1 :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := mul_one _
  calc ∑ I ∈ G, (1 + ‖x - I.1.center‖ / I.1.side) ^ (-N) *
        (1 + ‖y - I.1.center‖ / I.1.side) ^ (-N) = ∑ I ∈ G, g I.1.pos :=
        Finset.sum_congr rfl fun I hI => by rw [key I hI x, key I hI y]
    _ ≤ Fintype.card Λ * ∑' k, g k := g3_sum_scale_le G hG g hg0 hgs
    _ ≤ Fintype.card Λ * (max C₀ 0 * (1 + ‖a - b‖) ^ (-N)) := by
        refine mul_le_mul_of_nonneg_left ((hC₀ a b).trans ?_) (by positivity)
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    _ = _ := by rw [hab]; ring

theorem g3_diff_w (N : ℝ) : ∃ C, ∀ (I : DyadicCube n × Λ) (x x' : Fin n → ℝ),
    ‖x - x'‖ ≤ I.1.side →
    |W.w I x - W.w I x'| ≤ C * (Real.sqrt (I.1.side ^ n))⁻¹ * (‖x - x'‖ / I.1.side) ^ (1/2 : ℝ) *
      (1 + ‖x - I.1.center‖ / I.1.side) ^ (-N) := by
  obtain ⟨C, hC⟩ := W.weighted_holder N
  refine ⟨C, fun I x x' hxx' => ?_⟩
  have hs := I.1.side_pos
  set z := I.1.side⁻¹ • (x - I.1.center) with hz_def
  set v := I.1.side⁻¹ • (x' - x) with hv_def
  have hv : ‖v‖ = ‖x - x'‖ / I.1.side := by
    rw [hv_def, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs), inv_mul_eq_div,
      norm_sub_rev]
  have hv1 : ‖v‖ ≤ 1 := by rw [hv, div_le_one hs]; exact hxx'
  have hzv : z + v = I.1.side⁻¹ • (x' - I.1.center) := by
    rw [hz_def, hv_def, ← smul_add]; congr 1; abel
  have hz : ‖z‖ = ‖x - I.1.center‖ / I.1.side := norm_smul_sub I x
  have := hC I.2 z v hv1
  rw [hzv, hv, hz] at this
  unfold w
  rw [← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), abs_sub_comm]
  calc _ ≤ (Real.sqrt (I.1.side ^ n))⁻¹ * (C * (‖x - x'‖ / I.1.side) ^ (1/2:ℝ) *
        (1 + ‖x - I.1.center‖ / I.1.side) ^ (-N)) :=
        mul_le_mul_of_nonneg_left this (by positivity)
    _ = _ := by ring

theorem g3_sqrt_inv_sq {s : ℝ} (hs : 0 < s) :
    (Real.sqrt (s ^ n))⁻¹ * (Real.sqrt (s ^ n))⁻¹ = s ^ (-(n : ℝ)) := by
  rw [← mul_inv, Real.mul_self_sqrt (by positivity), Real.rpow_neg hs.le, Real.rpow_natCast]

theorem g3_scale_size : ∃ A, 0 ≤ A ∧ ∀ (m : ℤ) (G : Finset (DyadicCube n × Λ)),
    (∀ I ∈ G, I.1.scale = m) → ∀ x y : Fin n → ℝ,
      ∑ I ∈ G, |W.w I x| * |W.w I y| ≤
        A * ((2:ℝ) ^ m) ^ (-(n:ℝ)) * (1 + ‖x - y‖ / (2:ℝ) ^ m) ^ (-((n:ℝ) + 1)) := by
  obtain ⟨C₁, hC₁⟩ := W.decay_w ((n:ℝ) + 1)
  obtain ⟨C₃, hC₃0, hC₃⟩ := g3_lattice (Λ := Λ) (n := n) (N := (n:ℝ) + 1) (by linarith)
  refine ⟨C₁ ^ 2 * C₃, by positivity, fun m G hG x y => ?_⟩
  set s : ℝ := (2:ℝ) ^ m with hs_def
  have hs : 0 < s := zpow_pos (by norm_num) m
  have hpt : ∀ I ∈ G, |W.w I x| * |W.w I y| ≤ C₁ ^ 2 * s ^ (-(n:ℝ)) *
      ((1 + ‖x - I.1.center‖ / I.1.side) ^ (-((n:ℝ) + 1)) *
        (1 + ‖y - I.1.center‖ / I.1.side) ^ (-((n:ℝ) + 1))) := by
    intro I hI
    have h1 := hC₁ I x
    have h2 := hC₁ I y
    calc |W.w I x| * |W.w I y| ≤
          (C₁ * (Real.sqrt (I.1.side ^ n))⁻¹ * (1 + ‖x - I.1.center‖ / I.1.side) ^ (-((n:ℝ) + 1))) *
          (C₁ * (Real.sqrt (I.1.side ^ n))⁻¹ * (1 + ‖y - I.1.center‖ / I.1.side) ^ (-((n:ℝ) + 1))) :=
          mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)
      _ = C₁ ^ 2 * ((Real.sqrt (I.1.side ^ n))⁻¹ * (Real.sqrt (I.1.side ^ n))⁻¹) *
          ((1 + ‖x - I.1.center‖ / I.1.side) ^ (-((n:ℝ) + 1)) *
            (1 + ‖y - I.1.center‖ / I.1.side) ^ (-((n:ℝ) + 1))) := by ring
      _ = _ := by rw [g3_sqrt_inv_sq I.1.side_pos, g3_side_eq (hG I hI)]
  calc ∑ I ∈ G, |W.w I x| * |W.w I y| ≤ ∑ I ∈ G, C₁ ^ 2 * s ^ (-(n:ℝ)) *
        ((1 + ‖x - I.1.center‖ / I.1.side) ^ (-((n:ℝ) + 1)) *
          (1 + ‖y - I.1.center‖ / I.1.side) ^ (-((n:ℝ) + 1))) := Finset.sum_le_sum hpt
    _ = C₁ ^ 2 * s ^ (-(n:ℝ)) * ∑ I ∈ G,
        ((1 + ‖x - I.1.center‖ / I.1.side) ^ (-((n:ℝ) + 1)) *
          (1 + ‖y - I.1.center‖ / I.1.side) ^ (-((n:ℝ) + 1))) := by rw [Finset.mul_sum]
    _ ≤ C₁ ^ 2 * s ^ (-(n:ℝ)) * (C₃ * (1 + ‖x - y‖ / s) ^ (-((n:ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left (hC₃ m G hG x y) (by positivity)
    _ = _ := by ring

theorem g3_scale_diff : ∃ A, 0 ≤ A ∧ ∀ (m : ℤ) (G : Finset (DyadicCube n × Λ)),
    (∀ I ∈ G, I.1.scale = m) → ∀ x x' y : Fin n → ℝ, ‖x - x'‖ ≤ (2:ℝ) ^ m →
      ∑ I ∈ G, |W.w I x - W.w I x'| * |W.w I y| ≤
        A * ‖x - x'‖ ^ (1/2 : ℝ) * ((2:ℝ) ^ m) ^ (-((n:ℝ) + 1/2)) *
          (1 + ‖x - y‖ / (2:ℝ) ^ m) ^ (-((n:ℝ) + 1)) := by
  obtain ⟨C₁, hC₁⟩ := W.decay_w ((n:ℝ) + 1)
  obtain ⟨C₂, hC₂⟩ := W.g3_diff_w ((n:ℝ) + 1)
  obtain ⟨C₃, hC₃0, hC₃⟩ := g3_lattice (Λ := Λ) (n := n) (N := (n:ℝ) + 1) (by linarith)
  refine ⟨|C₂ * C₁| * C₃, by positivity, fun m G hG x x' y hxx' => ?_⟩
  set s : ℝ := (2:ℝ) ^ m with hs_def
  have hs : 0 < s := zpow_pos (by norm_num) m
  set h := ‖x - x'‖ with hh
  have h0 : 0 ≤ h := norm_nonneg _
  have hpt : ∀ I ∈ G, |W.w I x - W.w I x'| * |W.w I y| ≤
      |C₂ * C₁| * (h ^ (1/2 : ℝ) * s ^ (-((n:ℝ) + 1/2))) *
      ((1 + ‖x - I.1.center‖ / I.1.side) ^ (-((n:ℝ) + 1)) *
        (1 + ‖y - I.1.center‖ / I.1.side) ^ (-((n:ℝ) + 1))) := by
    intro I hI
    have hside := g3_side_eq (hG I hI)
    have hsd : 0 < I.1.side := I.1.side_pos
    have h1 := hC₂ I x x' (by rw [hside]; exact hxx')
    have h2 := hC₁ I y
    calc |W.w I x - W.w I x'| * |W.w I y| ≤
          (C₂ * (Real.sqrt (I.1.side ^ n))⁻¹ * (h / I.1.side) ^ (1/2 : ℝ) *
            (1 + ‖x - I.1.center‖ / I.1.side) ^ (-((n:ℝ) + 1))) *
          (C₁ * (Real.sqrt (I.1.side ^ n))⁻¹ * (1 + ‖y - I.1.center‖ / I.1.side) ^ (-((n:ℝ) + 1))) :=
          mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)
      _ = (C₂ * C₁) * ((Real.sqrt (I.1.side ^ n))⁻¹ * (Real.sqrt (I.1.side ^ n))⁻¹ *
            (h / I.1.side) ^ (1/2 : ℝ)) *
          ((1 + ‖x - I.1.center‖ / I.1.side) ^ (-((n:ℝ) + 1)) *
            (1 + ‖y - I.1.center‖ / I.1.side) ^ (-((n:ℝ) + 1))) := by ring
      _ ≤ |C₂ * C₁| * ((Real.sqrt (I.1.side ^ n))⁻¹ * (Real.sqrt (I.1.side ^ n))⁻¹ *
            (h / I.1.side) ^ (1/2 : ℝ)) *
          ((1 + ‖x - I.1.center‖ / I.1.side) ^ (-((n:ℝ) + 1)) *
            (1 + ‖y - I.1.center‖ / I.1.side) ^ (-((n:ℝ) + 1))) := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self (C₂ * C₁))
            (by positivity)) (by positivity)
      _ = _ := by
          rw [g3_sqrt_inv_sq I.1.side_pos, hside, Real.div_rpow h0 hs.le]
          congr 2
          rw [show -((n:ℝ) + 1/2) = -(n:ℝ) - 1/2 by ring, Real.rpow_sub hs]
          ring
  calc ∑ I ∈ G, |W.w I x - W.w I x'| * |W.w I y| ≤ ∑ I ∈ G,
        |C₂ * C₁| * (h ^ (1/2 : ℝ) * s ^ (-((n:ℝ) + 1/2))) *
        ((1 + ‖x - I.1.center‖ / I.1.side) ^ (-((n:ℝ) + 1)) *
          (1 + ‖y - I.1.center‖ / I.1.side) ^ (-((n:ℝ) + 1))) := Finset.sum_le_sum hpt
    _ = |C₂ * C₁| * (h ^ (1/2 : ℝ) * s ^ (-((n:ℝ) + 1/2))) * ∑ I ∈ G,
        ((1 + ‖x - I.1.center‖ / I.1.side) ^ (-((n:ℝ) + 1)) *
          (1 + ‖y - I.1.center‖ / I.1.side) ^ (-((n:ℝ) + 1))) := by rw [Finset.mul_sum]
    _ ≤ |C₂ * C₁| * (h ^ (1/2 : ℝ) * s ^ (-((n:ℝ) + 1/2))) *
        (C₃ * (1 + ‖x - y‖ / s) ^ (-((n:ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left (hC₃ m G hG x y) (by positivity)
    _ = _ := by ring


theorem g3_abs_kernel_le (F : Finset (DyadicCube n × Λ)) (ε : DyadicCube n × Λ → ℝ)
    (hε : ∀ I, |ε I| ≤ 1) (x y : Fin n → ℝ) :
    |W.kernel F ε x y| ≤ ∑ I ∈ F, |W.w I x| * |W.w I y| := by
  unfold kernel
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun I _ => ?_)
  rw [abs_mul, abs_mul]
  calc |ε I| * |W.w I x| * |W.w I y| ≤ 1 * |W.w I x| * |W.w I y| := by gcongr; exact hε I
    _ = _ := by ring

theorem g3_abs_kernel_sub_le (F : Finset (DyadicCube n × Λ)) (ε : DyadicCube n × Λ → ℝ)
    (hε : ∀ I, |ε I| ≤ 1) (x x' y : Fin n → ℝ) :
    |W.kernel F ε x y - W.kernel F ε x' y| ≤ ∑ I ∈ F, |W.w I x - W.w I x'| * |W.w I y| := by
  unfold kernel
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun I _ => ?_)
  rw [show ε I * W.w I x * W.w I y - ε I * W.w I x' * W.w I y =
    ε I * ((W.w I x - W.w I x') * W.w I y) by ring, abs_mul, abs_mul]
  calc |ε I| * (|W.w I x - W.w I x'| * |W.w I y|) ≤ 1 * (|W.w I x - W.w I x'| * |W.w I y|) := by
        gcongr; exact hε I
    _ = _ := one_mul _

/-- Size condition for the kernel of `T_ε` (Lemma 4.5, Calderón–Zygmund estimates). -/
theorem kernel_size : ∃ C, ∀ (F : Finset (DyadicCube n × Λ)) (ε : DyadicCube n × Λ → ℝ),
    (∀ I, |ε I| ≤ 1) → ∀ x y, x ≠ y → |W.kernel F ε x y| ≤ C * ‖x - y‖ ^ (-(n : ℝ)) := by
  classical
  obtain ⟨A, hA0, hA⟩ := W.g3_scale_size
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr W.n_pos
  obtain ⟨C, hC⟩ := g3_series (β := (n:ℝ)) (N := (n:ℝ) + 1) hn (by linarith)
  refine ⟨A * C, fun F ε hε x y hxy => ?_⟩
  have hρ : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  set M := F.image (fun I : DyadicCube n × Λ => I.1.scale) with hM
  calc |W.kernel F ε x y| ≤ ∑ I ∈ F, |W.w I x| * |W.w I y| := W.g3_abs_kernel_le F ε hε x y
    _ = ∑ m ∈ M, ∑ I ∈ F with I.1.scale = m, |W.w I x| * |W.w I y| :=
        (Finset.sum_fiberwise_of_maps_to (fun I hI => Finset.mem_image_of_mem _ hI) _).symm
    _ ≤ ∑ m ∈ M, A * ((2:ℝ) ^ m) ^ (-(n:ℝ)) * (1 + ‖x - y‖ / (2:ℝ) ^ m) ^ (-((n:ℝ) + 1)) :=
        Finset.sum_le_sum fun m _ => hA m _ (fun I hI => (Finset.mem_filter.mp hI).2) x y
    _ = A * ∑ m ∈ M, ((2:ℝ) ^ m) ^ (-(n:ℝ)) * (1 + ‖x - y‖ / (2:ℝ) ^ m) ^ (-((n:ℝ) + 1)) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => by ring
    _ ≤ A * (C * ‖x - y‖ ^ (-(n:ℝ))) := mul_le_mul_of_nonneg_left (hC _ hρ M) hA0
    _ = A * C * ‖x - y‖ ^ (-(n : ℝ)) := by ring

/-- Hölder condition for the kernel of `T_ε` (Lemma 4.5, Calderón–Zygmund estimates). -/
theorem kernel_holder : ∃ C, ∀ (F : Finset (DyadicCube n × Λ)) (ε : DyadicCube n × Λ → ℝ),
    (∀ I, |ε I| ≤ 1) → ∀ x x' y, x ≠ y → 2 * ‖x - x'‖ ≤ ‖x - y‖ →
      |W.kernel F ε x y - W.kernel F ε x' y| ≤ C * ‖x - x'‖ ^ (1 / 2 : ℝ) * ‖x - y‖ ^ (-(n : ℝ) - 1 / 2) := by
  classical
  obtain ⟨A, hA0, hA⟩ := W.g3_scale_size
  obtain ⟨B, hB0, hB⟩ := W.g3_scale_diff
  obtain ⟨C₁, hC₁⟩ := g3_series (β := (n:ℝ) + 1/2) (N := (n:ℝ) + 1) (by positivity) (by linarith)
  obtain ⟨C₂, hC₂⟩ := g3_series_small (β := (n:ℝ)) (N := (n:ℝ) + 1) (by positivity) (by linarith)
  refine ⟨A * (1 + 2 ^ ((n:ℝ) + 1)) * C₂ + B * C₁, fun F ε hε x x' y hxy hx' => ?_⟩
  have hρ : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  rcases eq_or_lt_of_le (norm_nonneg (x - x')) with h0 | hpos
  · have hxx : x = x' := sub_eq_zero.mp (norm_eq_zero.mp h0.symm)
    subst hxx
    rw [sub_self, abs_zero, sub_self, norm_zero, Real.zero_rpow (by norm_num), mul_zero, zero_mul]
  set h := ‖x - x'‖ with hh
  set ρ := ‖x - y‖ with hρ_def
  have hhρ : h ≤ ρ := by linarith
  have hρ' : ρ / 2 ≤ ‖x' - y‖ := by
    have := norm_sub_norm_le (x - y) (x - x')
    rw [sub_sub_sub_cancel_left] at this
    linarith
  set M := F.image (fun I : DyadicCube n × Λ => I.1.scale) with hM
  set T : ℤ → ℝ := fun m => ∑ I ∈ F with I.1.scale = m, |W.w I x - W.w I x'| * |W.w I y|
    with hT
  have h2 : ∑ I ∈ F, |W.w I x - W.w I x'| * |W.w I y| = ∑ m ∈ M, T m :=
    (Finset.sum_fiberwise_of_maps_to (fun I hI => Finset.mem_image_of_mem _ hI) _).symm
  rw [← Finset.sum_filter_add_sum_filter_not M (fun m => (2:ℝ) ^ m < h)] at h2
  have hN0 : (0:ℝ) ≤ (n:ℝ) + 1 := by positivity
  have hsmall : ∀ m, T m ≤ A * (1 + 2 ^ ((n:ℝ) + 1)) *
      (((2:ℝ) ^ m) ^ (-(n:ℝ)) * (1 + ρ / (2:ℝ) ^ m) ^ (-((n:ℝ) + 1))) := by
    intro m
    have hs : (0:ℝ) < 2 ^ m := zpow_pos (by norm_num) m
    have hG : ∀ I ∈ F.filter (fun I => I.1.scale = m), I.1.scale = m :=
      fun I hI => (Finset.mem_filter.mp hI).2
    calc T m ≤ ∑ I ∈ F with I.1.scale = m,
          (|W.w I x| * |W.w I y| + |W.w I x'| * |W.w I y|) :=
          Finset.sum_le_sum fun I _ => by
            rw [← add_mul]; exact mul_le_mul_of_nonneg_right (abs_sub _ _) (abs_nonneg _)
      _ = ∑ I ∈ F with I.1.scale = m, |W.w I x| * |W.w I y| +
          ∑ I ∈ F with I.1.scale = m, |W.w I x'| * |W.w I y| := Finset.sum_add_distrib
      _ ≤ A * ((2:ℝ) ^ m) ^ (-(n:ℝ)) * (1 + ρ / (2:ℝ) ^ m) ^ (-((n:ℝ) + 1)) +
          A * ((2:ℝ) ^ m) ^ (-(n:ℝ)) * (1 + ‖x' - y‖ / (2:ℝ) ^ m) ^ (-((n:ℝ) + 1)) :=
          add_le_add (hA m _ hG x y) (hA m _ hG x' y)
      _ ≤ A * ((2:ℝ) ^ m) ^ (-(n:ℝ)) * (1 + ρ / (2:ℝ) ^ m) ^ (-((n:ℝ) + 1)) +
          A * ((2:ℝ) ^ m) ^ (-(n:ℝ)) *
            (2 ^ ((n:ℝ) + 1) * (1 + ρ / (2:ℝ) ^ m) ^ (-((n:ℝ) + 1))) := by
          gcongr
          exact g3_cmp hN0 hs hρ.le hρ'
      _ = _ := by ring
  have hlarge : ∀ m, ¬ ((2:ℝ) ^ m < h) → T m ≤ B * h ^ (1/2 : ℝ) *
      (((2:ℝ) ^ m) ^ (-((n:ℝ) + 1/2)) * (1 + ρ / (2:ℝ) ^ m) ^ (-((n:ℝ) + 1))) := by
    intro m hm
    exact (hB m _ (fun I hI => (Finset.mem_filter.mp hI).2) x x' y (not_lt.mp hm)).trans_eq
      (by ring)
  calc |W.kernel F ε x y - W.kernel F ε x' y|
      ≤ ∑ I ∈ F, |W.w I x - W.w I x'| * |W.w I y| := W.g3_abs_kernel_sub_le F ε hε x x' y
    _ = ∑ m ∈ M with (2:ℝ) ^ m < h, T m + ∑ m ∈ M with ¬ (2:ℝ) ^ m < h, T m := h2
    _ ≤ ∑ m ∈ M with (2:ℝ) ^ m < h, A * (1 + 2 ^ ((n:ℝ) + 1)) *
          (((2:ℝ) ^ m) ^ (-(n:ℝ)) * (1 + ρ / (2:ℝ) ^ m) ^ (-((n:ℝ) + 1))) +
        ∑ m ∈ M with ¬ (2:ℝ) ^ m < h, B * h ^ (1/2 : ℝ) *
          (((2:ℝ) ^ m) ^ (-((n:ℝ) + 1/2)) * (1 + ρ / (2:ℝ) ^ m) ^ (-((n:ℝ) + 1))) :=
        add_le_add (Finset.sum_le_sum fun m _ => hsmall m)
          (Finset.sum_le_sum fun m hm => hlarge m (Finset.mem_filter.mp hm).2)
    _ = A * (1 + 2 ^ ((n:ℝ) + 1)) * ∑ m ∈ M with (2:ℝ) ^ m < h,
          ((2:ℝ) ^ m) ^ (-(n:ℝ)) * (1 + ρ / (2:ℝ) ^ m) ^ (-((n:ℝ) + 1)) +
        B * h ^ (1/2 : ℝ) * ∑ m ∈ M with ¬ (2:ℝ) ^ m < h,
          ((2:ℝ) ^ m) ^ (-((n:ℝ) + 1/2)) * (1 + ρ / (2:ℝ) ^ m) ^ (-((n:ℝ) + 1)) := by
        rw [Finset.mul_sum, Finset.mul_sum]
    _ ≤ A * (1 + 2 ^ ((n:ℝ) + 1)) * (C₂ * h ^ (1/2 : ℝ) * ρ ^ (-(n:ℝ) - 1/2)) +
        B * h ^ (1/2 : ℝ) * (C₁ * ρ ^ (-((n:ℝ) + 1/2))) := by
        refine add_le_add (mul_le_mul_of_nonneg_left (hC₂ h ρ hpos hhρ M) (by positivity))
          (mul_le_mul_of_nonneg_left ?_ (by positivity))
        refine le_trans ?_ (hC₁ ρ hρ M)
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun m _ _ => by positivity)
    _ = (A * (1 + 2 ^ ((n:ℝ) + 1)) * C₂ + B * C₁) * h ^ (1 / 2 : ℝ) * ρ ^ (-(n : ℝ) - 1 / 2) := by
        rw [show -((n:ℝ) + 1/2) = -(n:ℝ) - 1/2 by ring]; ring


theorem g3_memLp_trunc {f : (Fin n → ℝ) → ℝ} (hf : MemLp f 4) (R : ℝ) :
    MemLp ((Metric.closedBall (0 : Fin n → ℝ) R).indicator f) 2 ∧
      MemLp ((Metric.closedBall (0 : Fin n → ℝ) R).indicator f) 4 := by
  have h4 : MemLp ((Metric.closedBall (0 : Fin n → ℝ) R).indicator f) 4 :=
    hf.indicator measurableSet_closedBall
  refine ⟨h4.mono_exponent_of_measure_support_ne_top (s := Metric.closedBall 0 R)
    (fun x hx => Set.indicator_of_notMem hx f) measure_closedBall_lt_top.ne (by norm_num), h4⟩

theorem g3_integrable_mul_w {f : (Fin n → ℝ) → ℝ} (hf : MemLp f 4) (I : DyadicCube n × Λ) :
    Integrable fun x => f x * W.w I x := by
  have : ENNReal.HolderTriple 4 (4/3) 1 := by
    constructor
    rw [ENNReal.inv_div (by norm_num) (by norm_num), inv_one]
    rw [show (4:ℝ≥0∞)⁻¹ = 1/4 by simp]
    rw [ENNReal.div_add_div_same]
    norm_num
    exact ENNReal.div_self (by norm_num) (by norm_num)
  exact hf.integrable_mul (W.memLp_w I (4/3))

theorem g3_tendsto_coeff {f : (Fin n → ℝ) → ℝ} (hf : MemLp f 4) (I : DyadicCube n × Λ) :
    Tendsto (fun k : ℕ => W.coeff ((Metric.closedBall (0 : Fin n → ℝ) k).indicator f) I) atTop
      (𝓝 (W.coeff f I)) := by
  unfold coeff
  have hint := W.g3_integrable_mul_w hf I
  refine tendsto_integral_of_dominated_convergence (fun x => |f x * W.w I x|) ?_ hint.abs ?_ ?_
  · intro k
    exact (hf.indicator measurableSet_closedBall).aestronglyMeasurable.mul
      (W.measurable_w I).aestronglyMeasurable
  · intro k
    refine Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ Metric.closedBall (0 : Fin n → ℝ) k
    · simp [Set.indicator_of_mem hx, Real.norm_eq_abs]
    · simp only [Set.indicator_of_notMem hx, zero_mul, norm_zero]
      positivity
  · refine Eventually.of_forall fun x => ?_
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop ⌈‖x‖⌉₊] with k hk
    have : x ∈ Metric.closedBall (0 : Fin n → ℝ) k := by
      rw [mem_closedBall_zero_iff]; exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hk)
    simp [Set.indicator_of_mem this]

theorem g3_continuous_uncurry_kernel (F : Finset (DyadicCube n × Λ)) (ε : DyadicCube n × Λ → ℝ) :
    Continuous (Function.uncurry (W.kernel F ε)) := by
  have : Function.uncurry (W.kernel F ε) = fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
      ∑ I ∈ F, ε I * W.w I p.1 * W.w I p.2 := by
    funext p; rfl
  rw [this]
  exact continuous_finsetSum _ fun I _ =>
    (continuous_const.mul ((W.continuous_w I).comp continuous_fst)).mul
      ((W.continuous_w I).comp continuous_snd)

/-- The kernel of `T_ε` is absolutely integrable against `h ⊗ g` for `g, h ∈ L²`. -/
theorem integrable_kernel_prod (F : Finset (DyadicCube n × Λ)) (ε : DyadicCube n × Λ → ℝ)
    {g h : (Fin n → ℝ) → ℝ} (hg : MemLp g 2) (hh : MemLp h 2) :
    Integrable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => h p.1 * W.kernel F ε p.1 p.2 * g p.2)
      (volume.prod volume) := by
  have hI : ∀ I ∈ F, Integrable (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
      ε I * ((h p.1 * W.w I p.1) * (W.w I p.2 * g p.2))) (volume.prod volume) := by
    intro I _
    have h1 : Integrable (fun x => h x * W.w I x) := hh.integrable_mul (W.memLp_w I 2)
    have h2 : Integrable (fun y => W.w I y * g y) := (W.memLp_w I 2).integrable_mul hg
    exact (h1.mul_prod h2).const_mul (ε I)
  refine (integrable_finsetSum F hI).congr (Eventually.of_forall fun p => ?_)
  simp only [kernel, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun I _ => ?_
  ring

/-- Lemma 4.5, first part (uses `calderonZygmund_L4`). -/
theorem exists_uniformL4Bound : ∃ U ≥ 1, W.UniformL4Bound U := by
  obtain ⟨A, hCh⟩ := W.kernel_holder
  obtain ⟨U₀, hU₀⟩ := calderonZygmund_L4 (n := n) A 1
  refine ⟨max U₀ 1, le_max_right _ _, ?_⟩
  intro F ε hε f hf
  -- the bound on `L² ∩ L⁴`
  have key : ∀ g : (Fin n → ℝ) → ℝ, MemLp g 2 → MemLp g 4 →
      eLpNorm (fun x => ∑ I ∈ F, ε I * W.coeff g I * W.w I x) 4 volume ≤
        ENNReal.ofReal U₀ * eLpNorm g 4 volume := by
    intro g hg2 hg4
    have hholy : ∀ x y y', x ≠ y → 2 * ‖y - y'‖ ≤ ‖x - y‖ →
        |W.kernel F ε x y - W.kernel F ε x y'| ≤
          A * ‖y - y'‖ ^ (1 / 2 : ℝ) * ‖x - y‖ ^ (-(n : ℝ) - 1 / 2) := by
      intro x y y' hxy h
      rw [W.kernel_symm F ε x y, W.kernel_symm F ε x y']
      have h' : 2 * ‖y - y'‖ ≤ ‖y - x‖ := by rwa [norm_sub_rev y x]
      have := hCh F ε hε y y' x (Ne.symm hxy) h'
      rwa [norm_sub_rev y x] at this
    have hmem : ∀ x, MemLp (W.kernel F ε x) 2 := by
      intro x
      exact memLp_finsetSum F fun I _ => (W.memLp_w I 2).const_mul (ε I * W.w I x)
    have hL2 : ∀ g : (Fin n → ℝ) → ℝ, MemLp g 2 →
        eLpNorm (fun x => ∫ y, W.kernel F ε x y * g y) 2 volume ≤
          ENNReal.ofReal 1 * eLpNorm g 2 volume := by
      intro g hg
      have e := funext fun x => W.kernel_rep F ε hg x
      rw [ENNReal.ofReal_one, one_mul, ← e]
      exact W.L2_bound F ε hε hg
    have hCZ := hU₀ (W.kernel F ε) (W.g3_continuous_uncurry_kernel F ε).measurable
      (W.kernel_symm F ε) hholy hmem (fun g' h' hg' hh' => W.integrable_kernel_prod F ε hg' hh')
      hL2 g hg2 hg4
    have e := funext fun x => W.kernel_rep F ε hg2 x
    rw [e]
    exact hCZ
  -- remove the `L²` assumption by truncation
  set fk : ℕ → (Fin n → ℝ) → ℝ := fun k => (Metric.closedBall (0 : Fin n → ℝ) k).indicator f
    with hfk
  have hTcont : ∀ g : (Fin n → ℝ) → ℝ,
      Continuous (fun x => ∑ I ∈ F, ε I * W.coeff g I * W.w I x) :=
    fun g => continuous_finsetSum _ fun I _ => continuous_const.mul (W.continuous_w I)
  have hbound : ∀ k, eLpNorm (fun x => ∑ I ∈ F, ε I * W.coeff (fk k) I * W.w I x) 4 volume ≤
      ENNReal.ofReal U₀ * eLpNorm f 4 volume := by
    intro k
    obtain ⟨h2, h4⟩ := g3_memLp_trunc hf k
    calc _ ≤ ENNReal.ofReal U₀ * eLpNorm (fk k) 4 volume := key _ h2 h4
      _ ≤ _ := by gcongr; exact eLpNorm_indicator_le _ measurableSet_closedBall
  have hlim : ∀ x, Tendsto (fun k => ∑ I ∈ F, ε I * W.coeff (fk k) I * W.w I x) atTop
      (𝓝 (∑ I ∈ F, ε I * W.coeff f I * W.w I x)) := by
    intro x
    exact tendsto_finsetSum _ fun I _ =>
      ((tendsto_const_nhds.mul (W.g3_tendsto_coeff hf I)).mul tendsto_const_nhds)
  have hlimb := Lp.eLpNorm_le_of_ae_tendsto (Eventually.of_forall hbound)
    (fun k => (hTcont _).aestronglyMeasurable) (hTcont f).aestronglyMeasurable
    (Eventually.of_forall hlim)
  calc _ ≤ ENNReal.ofReal U₀ * eLpNorm f 4 volume := hlimb
    _ ≤ ENNReal.ofReal (max U₀ 1) * eLpNorm f 4 volume := by
        gcongr; exact le_max_left _ _

end WaveletSystem
end SFBelow
