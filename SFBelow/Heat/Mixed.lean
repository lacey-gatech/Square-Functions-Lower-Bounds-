import SFBelow.Heat.Semigroup

/-!
# The mixed derivative identity (Lemma 6.7)

`∂_t Φ = -∫ Ψ''(u) (∂₂u)²` and `∂_s ∂_t Φ = ∫ Ψ''''(u) P² + 4 Ψ'''(u) P Q + 2 Ψ''(u) Q²`, with the
fundamental theorem of calculus in the two heat times.  `Ψ(0) = 0` is needed for `Ψ ∘ u` to be
integrable.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal Real

noncomputable section

namespace SFBelow
namespace Heat

/-- Integration by parts on `ℝ × ℝ` in the direction `v`, scalar form. -/
theorem h4_ibp {f g : ℝ × ℝ → ℝ} {f' g' : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ)} {fv gv : ℝ × ℝ → ℝ}
    (v : ℝ × ℝ)
    (hf : ∀ x, HasFDerivAt f (f' x) x) (hg : ∀ x, HasFDerivAt g (g' x) x)
    (hfv : ∀ x, f' x v = fv x) (hgv : ∀ x, g' x v = gv x)
    (h1 : Integrable (fun x => fv x * g x)) (h2 : Integrable (fun x => f x * gv x))
    (h3 : Integrable (fun x => f x * g x)) :
    ∫ x, f x * gv x = -∫ x, fv x * g x := by
  have := integral_bilinear_hasFDerivAt_right_eq_neg_left_of_integrable (μ := volume)
    (B := ContinuousLinearMap.mul ℝ ℝ) (v := v) (f' := f') (g' := g') (f := f) (g := g)
    (by simpa [ContinuousLinearMap.mul_apply', hfv] using h1)
    (by simpa [ContinuousLinearMap.mul_apply', hgv] using h2)
    (by simpa [ContinuousLinearMap.mul_apply'] using h3)
    (fun x _ => hf x) (fun x _ => hg x)
  simpa [ContinuousLinearMap.mul_apply', hfv, hgv] using this

theorem h4_mul_le {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a * b| ≤ A * B := by
  rw [abs_mul]
  exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

theorem h4_D_swap (V : Set (ℝ × ℝ)) (a b : ℕ) (s t : ℝ) (x : ℝ × ℝ) :
    D V a b s t x = D (Prod.swap ⁻¹' V) b a t s x.swap := by
  unfold D
  rw [Measure.volume_eq_prod, ← integral_prod_swap]
  congr 1
  ext y
  simp only [Set.indicator, Prod.fst_swap, Prod.snd_swap, Pi.one_apply]
  rw [mul_comm (heatD b t _)]
  rfl

theorem h4_Phi_swap (Ψ : ℝ → ℝ) (V : Set (ℝ × ℝ)) (s t : ℝ) :
    Phi Ψ V s t = Phi Ψ (Prod.swap ⁻¹' V) t s := by
  unfold Phi
  rw [Measure.volume_eq_prod, ← integral_prod_swap]
  congr 1
  ext y
  rw [h4_D_swap, Prod.swap_swap]

theorem h4_PhiST_swap (Ψ2 Ψ3 Ψ4 : ℝ → ℝ) (V : Set (ℝ × ℝ)) (s t : ℝ) :
    PhiST Ψ2 Ψ3 Ψ4 V s t = PhiST Ψ2 Ψ3 Ψ4 (Prod.swap ⁻¹' V) t s := by
  unfold PhiST
  rw [Measure.volume_eq_prod, ← integral_prod_swap]
  congr 1
  ext y
  unfold mixedIntegrand
  rw [h4_D_swap V 0 0, h4_D_swap V 1 0, h4_D_swap V 0 1, h4_D_swap V 1 1, Prod.swap_swap]
  ring

variable {V : Set (ℝ × ℝ)} (hV : MeasurableSet V) (hfin : volume V ≠ ∞)
include hV hfin

theorem h4_bound_comp {Ψk : ℝ → ℝ} (hk : ContinuousOn Ψk (Icc 0 1)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s t : ℝ, 0 < s → 0 < t → ∀ x, |Ψk (D V 0 0 s t x)| ≤ M := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hk
  refine ⟨max C 0, le_max_right _ _, fun s t hs ht x => ?_⟩
  have := hC _ ⟨D_zero_nonneg hV hfin hs ht x, D_zero_le_one hV hfin hs ht x⟩
  rw [Real.norm_eq_abs] at this
  exact this.trans (le_max_left _ _)

theorem h4_cont_comp {Ψk : ℝ → ℝ} (hk : ContinuousOn Ψk (Icc 0 1)) {s t : ℝ} (hs : 0 < s)
    (ht : 0 < t) : Continuous (fun x => Ψk (D V 0 0 s t x)) :=
  hk.comp_continuous (continuous_D hV hfin 0 0 hs ht)
    (fun x => ⟨D_zero_nonneg hV hfin hs ht x, D_zero_le_one hV hfin hs ht x⟩)

/-- Uniform bound of `D a b` on a compact box. -/
theorem h4_D_box (a b : ℕ) {s₀ s₁ t₀ t₁ : ℝ} (hs₀ : 0 < s₀) (hs : s₀ ≤ s₁) (ht₀ : 0 < t₀)
    (ht : t₀ ≤ t₁) : ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Icc s₀ s₁, ∀ t ∈ Icc t₀ t₁, ∀ x,
      |D V a b s t x| ≤ C ∧ |D V a b s t x| ≤ C * D V 0 0 (2 * s₁) (2 * t₁) x := by
  obtain ⟨C, hC⟩ := D_dominated hV hfin a b hs₀ hs ht₀ ht
  refine ⟨max C 0, le_max_right _ _, fun s hs' t ht' x => ?_⟩
  have h0 := D_zero_nonneg hV hfin (by linarith : 0 < 2 * s₁) (by linarith : 0 < 2 * t₁) x
  have h1 := D_zero_le_one hV hfin (by linarith : 0 < 2 * s₁) (by linarith : 0 < 2 * t₁) x
  have h2 := hC s hs' t ht' x
  have h3 : C * D V 0 0 (2 * s₁) (2 * t₁) x ≤ max C 0 * D V 0 0 (2 * s₁) (2 * t₁) x :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) h0
  refine ⟨h2.trans (h3.trans ?_), h2.trans h3⟩
  calc max C 0 * D V 0 0 (2 * s₁) (2 * t₁) x ≤ max C 0 * 1 :=
        mul_le_mul_of_nonneg_left h1 (le_max_right _ _)
    _ = max C 0 := mul_one _

omit hV hfin in
theorem h4_integrable_bdd_mul_unused {g f : ℝ × ℝ → ℝ} {C : ℝ} (hg : Continuous g)
    (hgb : ∀ x, |g x| ≤ C) (hf : Integrable f) : Integrable (fun x => g x * f x) :=
  hf.bdd_mul hg.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hgb x)

end Heat
end SFBelow

namespace SFBelow
namespace Heat

/-! ### A small calculus of bounded / dominated parametrised families -/

/-- `f p` is continuous and `|f p x| ≤ C` uniformly for `p ∈ S`. -/
structure h4_Bdd (S : Set ℝ) (f : ℝ → ℝ × ℝ → ℝ) : Prop where
  cont : ∀ p ∈ S, Continuous (f p)
  bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ S, ∀ x, |f p x| ≤ C

/-- `f p` is continuous and `|f p x| ≤ C g x` uniformly for `p ∈ S`. -/
structure h4_Dom (g : ℝ × ℝ → ℝ) (S : Set ℝ) (f : ℝ → ℝ × ℝ → ℝ) : Prop where
  cont : ∀ p ∈ S, Continuous (f p)
  bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ S, ∀ x, |f p x| ≤ C * g x

variable {g : ℝ × ℝ → ℝ} {S : Set ℝ} {f h : ℝ → ℝ × ℝ → ℝ}

theorem h4_Bdd.const (S : Set ℝ) (c : ℝ) : h4_Bdd S (fun _ _ => c) :=
  ⟨fun _ _ => continuous_const, ⟨|c|, abs_nonneg _, fun _ _ _ => le_rfl⟩⟩

theorem h4_Bdd.mul (hf : h4_Bdd S f) (hh : h4_Bdd S h) :
    h4_Bdd S (fun p x => f p x * h p x) := by
  obtain ⟨A, hA, hfA⟩ := hf.bound
  obtain ⟨B, hB, hhB⟩ := hh.bound
  exact ⟨fun p hp => (hf.cont p hp).mul (hh.cont p hp),
    ⟨A * B, mul_nonneg hA hB, fun p hp x => h4_mul_le (hfA p hp x) (hhB p hp x)⟩⟩

theorem h4_Bdd.add (hf : h4_Bdd S f) (hh : h4_Bdd S h) :
    h4_Bdd S (fun p x => f p x + h p x) := by
  obtain ⟨A, hA, hfA⟩ := hf.bound
  obtain ⟨B, hB, hhB⟩ := hh.bound
  exact ⟨fun p hp => (hf.cont p hp).add (hh.cont p hp),
    ⟨A + B, add_nonneg hA hB, fun p hp x =>
      (abs_add_le _ _).trans (add_le_add (hfA p hp x) (hhB p hp x))⟩⟩

theorem h4_Bdd.sq (hf : h4_Bdd S f) : h4_Bdd S (fun p x => f p x ^ 2) := by
  have e : (fun p x => f p x ^ 2) = fun p x => f p x * f p x := by funext p x; exact _root_.sq _
  rw [e]; exact hf.mul hf

theorem h4_Bdd.mul_dom (hf : h4_Bdd S f) (hh : h4_Dom g S h) :
    h4_Dom g S (fun p x => f p x * h p x) := by
  obtain ⟨A, hA, hfA⟩ := hf.bound
  obtain ⟨B, hB, hhB⟩ := hh.bound
  exact ⟨fun p hp => (hf.cont p hp).mul (hh.cont p hp),
    ⟨A * B, mul_nonneg hA hB, fun p hp x => by
      rw [mul_assoc]; exact h4_mul_le (hfA p hp x) (hhB p hp x)⟩⟩

theorem h4_Dom.mul_bdd (hf : h4_Dom g S f) (hh : h4_Bdd S h) :
    h4_Dom g S (fun p x => f p x * h p x) := by
  have := hh.mul_dom hf
  refine ⟨fun p hp => (hf.cont p hp).mul (hh.cont p hp), ?_⟩
  obtain ⟨C, hC, hC'⟩ := this.bound
  exact ⟨C, hC, fun p hp x => by rw [mul_comm]; exact hC' p hp x⟩

theorem h4_Dom.add (hf : h4_Dom g S f) (hh : h4_Dom g S h) :
    h4_Dom g S (fun p x => f p x + h p x) := by
  obtain ⟨A, hA, hfA⟩ := hf.bound
  obtain ⟨B, hB, hhB⟩ := hh.bound
  exact ⟨fun p hp => (hf.cont p hp).add (hh.cont p hp),
    ⟨A + B, add_nonneg hA hB, fun p hp x => by
      rw [add_mul]; exact (abs_add_le _ _).trans (add_le_add (hfA p hp x) (hhB p hp x))⟩⟩

theorem h4_Dom.neg (hf : h4_Dom g S f) : h4_Dom g S (fun p x => -f p x) := by
  obtain ⟨A, hA, hfA⟩ := hf.bound
  exact ⟨fun p hp => (hf.cont p hp).neg, ⟨A, hA, fun p hp x => by rw [abs_neg]; exact hfA p hp x⟩⟩

theorem h4_Dom.bdd (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1) (hf : h4_Dom g S f) : h4_Bdd S f := by
  obtain ⟨A, hA, hfA⟩ := hf.bound
  exact ⟨hf.cont, ⟨A, hA, fun p hp x => (hfA p hp x).trans (by
    calc A * g x ≤ A * 1 := mul_le_mul_of_nonneg_left (hg x).2 hA
      _ = A := mul_one _)⟩⟩

theorem h4_Dom.mul (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1) (hf : h4_Dom g S f) (hh : h4_Dom g S h) :
    h4_Dom g S (fun p x => f p x * h p x) :=
  (hf.bdd hg).mul_dom hh

theorem h4_Dom.sq (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1) (hf : h4_Dom g S f) :
    h4_Dom g S (fun p x => f p x ^ 2) := by
  have e : (fun p x => f p x ^ 2) = fun p x => f p x * f p x := by funext p x; exact _root_.sq _
  rw [e]; exact hf.mul hg hf

theorem h4_Dom.integrable (hf : h4_Dom g S f) (hg : Integrable g) {p : ℝ} (hp : p ∈ S) :
    Integrable (f p) := by
  obtain ⟨C, hC, hfC⟩ := hf.bound
  refine Integrable.mono' (hg.const_mul C) (hf.cont p hp).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs]; exact hfC p hp x

theorem h4_Dom.norm_le (hf : h4_Dom g S f) :
    ∃ C : ℝ, ∀ p ∈ S, ∀ x, ‖f p x‖ ≤ C * g x := by
  obtain ⟨C, -, hfC⟩ := hf.bound
  exact ⟨C, fun p hp x => by rw [Real.norm_eq_abs]; exact hfC p hp x⟩

variable {V : Set (ℝ × ℝ)} (hV : MeasurableSet V) (hfin : volume V ≠ ∞)
include hV hfin

theorem h4_g01 {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    ∀ x, 0 ≤ D V 0 0 s t x ∧ D V 0 0 s t x ≤ 1 :=
  fun x => ⟨D_zero_nonneg hV hfin hs ht x, D_zero_le_one hV hfin hs ht x⟩

/-- `D a b s' t`, `s' ∈ [s₀, s₁]`, is dominated by `D 0 0 (2 s₁) (2 t)`. -/
theorem h4_Dom_D_s (a b : ℕ) {s₀ s₁ t : ℝ} (hs₀ : 0 < s₀) (hs : s₀ ≤ s₁) (ht : 0 < t) :
    h4_Dom (D V 0 0 (2 * s₁) (2 * t)) (Icc s₀ s₁) (fun s' x => D V a b s' t x) := by
  obtain ⟨C, hC, hC'⟩ := h4_D_box hV hfin a b hs₀ hs ht le_rfl
  exact ⟨fun s' hs' => continuous_D hV hfin a b (hs₀.trans_le hs'.1) ht,
    ⟨C, hC, fun s' hs' x => (hC' s' hs' t ⟨le_rfl, le_rfl⟩ x).2⟩⟩

/-- `D a b s t'`, `t' ∈ [t₀, t₁]`, is dominated by `D 0 0 (2 s) (2 t₁)`. -/
theorem h4_Dom_D_t (a b : ℕ) {s t₀ t₁ : ℝ} (hs : 0 < s) (ht₀ : 0 < t₀) (ht : t₀ ≤ t₁) :
    h4_Dom (D V 0 0 (2 * s) (2 * t₁)) (Icc t₀ t₁) (fun t' x => D V a b s t' x) := by
  obtain ⟨C, hC, hC'⟩ := h4_D_box hV hfin a b hs le_rfl ht₀ ht
  exact ⟨fun t' ht' => continuous_D hV hfin a b hs (ht₀.trans_le ht'.1),
    ⟨C, hC, fun t' ht' x => (hC' s ⟨le_rfl, le_rfl⟩ t' ht' x).2⟩⟩

theorem h4_Bdd_comp {Ψk : ℝ → ℝ} (hk : ContinuousOn Ψk (Icc 0 1)) {S : Set ℝ} (σ τ : ℝ → ℝ)
    (hσ : ∀ p ∈ S, 0 < σ p) (hτ : ∀ p ∈ S, 0 < τ p) :
    h4_Bdd S (fun p x => Ψk (D V 0 0 (σ p) (τ p) x)) := by
  obtain ⟨M, hM, hM'⟩ := h4_bound_comp hV hfin hk
  exact ⟨fun p hp => h4_cont_comp hV hfin hk (hσ p hp) (hτ p hp),
    ⟨M, hM, fun p hp x => hM' _ _ (hσ p hp) (hτ p hp) x⟩⟩

variable {Ψ Ψ1 Ψ2 Ψ3 Ψ4 : ℝ → ℝ} {U : Set ℝ}

omit hV hfin in
theorem h4_contOn (h : IsC4On Ψ Ψ1 Ψ2 Ψ3 Ψ4 U) :
    ContinuousOn Ψ (Icc 0 1) ∧ ContinuousOn Ψ1 (Icc 0 1) ∧ ContinuousOn Ψ2 (Icc 0 1) ∧
      ContinuousOn Ψ3 (Icc 0 1) ∧ ContinuousOn Ψ4 (Icc 0 1) :=
  ⟨fun y hy => (h.d1 y (h.subset hy)).continuousAt.continuousWithinAt,
   fun y hy => (h.d2 y (h.subset hy)).continuousAt.continuousWithinAt,
   fun y hy => (h.d3 y (h.subset hy)).continuousAt.continuousWithinAt,
   fun y hy => (h.d4 y (h.subset hy)).continuousAt.continuousWithinAt,
   h.cont4.mono h.subset⟩

theorem h4_mem_U (h : IsC4On Ψ Ψ1 Ψ2 Ψ3 Ψ4 U) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x : ℝ × ℝ) :
    D V 0 0 s t x ∈ U :=
  h.subset ⟨D_zero_nonneg hV hfin hs ht x, D_zero_le_one hV hfin hs ht x⟩

theorem hasDerivAt_PhiT_s (h : IsC4On Ψ Ψ1 Ψ2 Ψ3 Ψ4 U) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    HasDerivAt (fun s => PhiT Ψ2 V s t) (PhiST Ψ2 Ψ3 Ψ4 V s t) s := by
  obtain ⟨-, -, hΨ2c, hΨ3c, hΨ4c⟩ := h4_contOn h
  set S := Icc (s / 2) (2 * s) with hS
  have hsS : s ∈ S := ⟨by linarith, by linarith⟩
  have hSpos : ∀ s' ∈ S, 0 < s' := fun s' hs' => by linarith [hs'.1]
  set g := D V 0 0 (2 * (2 * s)) (2 * t) with hg
  have hg01 := h4_g01 hV hfin (by linarith : 0 < 2 * (2 * s)) (by linarith : 0 < 2 * t)
  have hgi : Integrable g := integrable_D hV hfin 0 0 (by linarith) (by linarith)
  have hD : ∀ a b, h4_Dom g S (fun s' x => D V a b s' t x) := fun a b =>
    h4_Dom_D_s hV hfin a b (by linarith) (by linarith) ht
  have hΨ : ∀ {Ψk : ℝ → ℝ}, ContinuousOn Ψk (Icc 0 1) →
      h4_Bdd S (fun s' x => Ψk (D V 0 0 s' t x)) := fun hk =>
    h4_Bdd_comp hV hfin hk (fun p => p) (fun _ => t) hSpos (fun _ _ => ht)
  -- the integrand and its `s`-derivative
  have hF : h4_Dom g S (fun s' x => Ψ2 (D V 0 0 s' t x) * D V 0 1 s' t x ^ 2) :=
    (hΨ hΨ2c).mul_dom ((hD 0 1).sq hg01)
  have hF' : h4_Dom g S (fun s' x => Ψ3 (D V 0 0 s' t x) * D V 2 0 s' t x * D V 0 1 s' t x ^ 2 +
      Ψ2 (D V 0 0 s' t x) * (2 * D V 0 1 s' t x * D V 2 1 s' t x)) :=
    (((hΨ hΨ3c).mul_dom (hD 2 0)).mul hg01 ((hD 0 1).sq hg01)).add
      ((hΨ hΨ2c).mul_dom (((h4_Bdd.const S 2).mul_dom (hD 0 1)).mul hg01 (hD 2 1)))
  obtain ⟨K, hK⟩ := hF'.norm_le
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (x₀ := s)
    (F := fun s' x => Ψ2 (D V 0 0 s' t x) * D V 0 1 s' t x ^ 2)
    (F' := fun s' x => Ψ3 (D V 0 0 s' t x) * D V 2 0 s' t x * D V 0 1 s' t x ^ 2 +
      Ψ2 (D V 0 0 s' t x) * (2 * D V 0 1 s' t x * D V 2 1 s' t x))
    (bound := fun x => K * g x) (Icc_mem_nhds (by linarith) (by linarith))
    (by
      filter_upwards [Ioi_mem_nhds hs] with s' hs'
      exact ((h4_cont_comp hV hfin hΨ2c hs' ht).mul
        ((continuous_D hV hfin 0 1 hs' ht).pow 2)).aestronglyMeasurable)
    (hF.integrable hgi hsS)
    ((hF'.cont s hsS).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x s' hs' => hK s' hs' x)
    (hgi.const_mul K)
    (Filter.Eventually.of_forall fun x s' hs' => by
      have hs'0 := hSpos s' hs'
      have h1 : HasDerivAt (fun s' => Ψ2 (D V 0 0 s' t x))
          (Ψ3 (D V 0 0 s' t x) * D V 2 0 s' t x) s' :=
        (h.d3 _ (h4_mem_U hV hfin h hs'0 ht x)).comp s' (hasDerivAt_D_s hV hfin 0 0 hs'0 ht x)
      have h2 : HasDerivAt (fun s' => D V 0 1 s' t x ^ 2)
          (2 * D V 0 1 s' t x * D V 2 1 s' t x) s' :=
        ((hasDerivAt_D_s hV hfin 0 1 hs'0 ht x).pow 2).congr_deriv (by norm_num)
      exact h1.mul h2)
  refine key.2.neg.congr_deriv ?_
  -- integration by parts in `x₁`
  have hU := h4_mem_U hV hfin h hs ht
  have e1 := h4_ibp ((1 : ℝ), (0 : ℝ))
    (fun x => ((h.d4 _ (hU x)).comp_hasFDerivAt x (hasFDerivAt_D hV hfin 0 0 hs ht x)).mul
      ((hasFDerivAt_D hV hfin 0 1 hs ht x).mul (hasFDerivAt_D hV hfin 0 1 hs ht x)))
    (fun x => hasFDerivAt_D hV hfin 1 0 hs ht x)
    (fv := fun x => Ψ4 (D V 0 0 s t x) * D V 1 0 s t x * (D V 0 1 s t x * D V 0 1 s t x) +
      Ψ3 (D V 0 0 s t x) * (D V 0 1 s t x * D V 1 1 s t x + D V 0 1 s t x * D V 1 1 s t x))
    (gv := fun x => D V 2 0 s t x)
    (fun x => by simp; ring) (fun x => by simp)
    ((((((hΨ hΨ4c).mul_dom (hD 1 0)).mul hg01 ((hD 0 1).mul hg01 (hD 0 1))).add
      ((hΨ hΨ3c).mul_dom (((hD 0 1).mul hg01 (hD 1 1)).add
        ((hD 0 1).mul hg01 (hD 1 1))))).mul hg01 (hD 1 0)).integrable hgi hsS)
    ((((hΨ hΨ3c).mul_dom ((hD 0 1).mul hg01 (hD 0 1))).mul hg01 (hD 2 0)).integrable hgi hsS)
    ((((hΨ hΨ3c).mul_dom ((hD 0 1).mul hg01 (hD 0 1))).mul hg01 (hD 1 0)).integrable hgi hsS)
  have e2 := h4_ibp ((1 : ℝ), (0 : ℝ))
    (fun x => ((h.d3 _ (hU x)).comp_hasFDerivAt x (hasFDerivAt_D hV hfin 0 0 hs ht x)).mul
      (hasFDerivAt_D hV hfin 0 1 hs ht x))
    (fun x => hasFDerivAt_D hV hfin 1 1 hs ht x)
    (fv := fun x => Ψ3 (D V 0 0 s t x) * D V 1 0 s t x * D V 0 1 s t x +
      Ψ2 (D V 0 0 s t x) * D V 1 1 s t x)
    (gv := fun x => D V 2 1 s t x)
    (fun x => by simp; ring) (fun x => by simp)
    ((((((hΨ hΨ3c).mul_dom (hD 1 0)).mul hg01 (hD 0 1)).add
      ((hΨ hΨ2c).mul_dom (hD 1 1))).mul hg01 (hD 1 1)).integrable hgi hsS)
    ((((hΨ hΨ2c).mul_dom (hD 0 1)).mul hg01 (hD 2 1)).integrable hgi hsS)
    ((((hΨ hΨ2c).mul_dom (hD 0 1)).mul hg01 (hD 1 1)).integrable hgi hsS)
  simp only [Pi.mul_apply, Function.comp_apply] at e1 e2
  have hA : Integrable (fun x => Ψ3 (D V 0 0 s t x) * D V 2 0 s t x * D V 0 1 s t x ^ 2) :=
    (((hΨ hΨ3c).mul_dom (hD 2 0)).mul hg01 ((hD 0 1).sq hg01)).integrable hgi hsS
  have hB : Integrable (fun x => Ψ2 (D V 0 0 s t x) *
      (2 * D V 0 1 s t x * D V 2 1 s t x)) :=
    ((hΨ hΨ2c).mul_dom (((h4_Bdd.const S 2).mul_dom (hD 0 1)).mul hg01 (hD 2 1))).integrable
      hgi hsS
  have i1 : Integrable (fun x => (Ψ4 (D V 0 0 s t x) * D V 1 0 s t x *
      (D V 0 1 s t x * D V 0 1 s t x) + Ψ3 (D V 0 0 s t x) *
      (D V 0 1 s t x * D V 1 1 s t x + D V 0 1 s t x * D V 1 1 s t x)) * D V 1 0 s t x) :=
    (((((hΨ hΨ4c).mul_dom (hD 1 0)).mul hg01 ((hD 0 1).mul hg01 (hD 0 1))).add
      ((hΨ hΨ3c).mul_dom (((hD 0 1).mul hg01 (hD 1 1)).add
        ((hD 0 1).mul hg01 (hD 1 1))))).mul hg01 (hD 1 0)).integrable hgi hsS
  have i2 : Integrable (fun x => (Ψ3 (D V 0 0 s t x) * D V 1 0 s t x * D V 0 1 s t x +
      Ψ2 (D V 0 0 s t x) * D V 1 1 s t x) * D V 1 1 s t x) :=
    (((((hΨ hΨ3c).mul_dom (hD 1 0)).mul hg01 (hD 0 1)).add
      ((hΨ hΨ2c).mul_dom (hD 1 1))).mul hg01 (hD 1 1)).integrable hgi hsS
  have hA' : (∫ x, Ψ3 (D V 0 0 s t x) * D V 2 0 s t x * D V 0 1 s t x ^ 2) =
      -∫ x, (Ψ4 (D V 0 0 s t x) * D V 1 0 s t x * (D V 0 1 s t x * D V 0 1 s t x) +
        Ψ3 (D V 0 0 s t x) * (D V 0 1 s t x * D V 1 1 s t x + D V 0 1 s t x * D V 1 1 s t x)) *
        D V 1 0 s t x := by
    rw [← e1]; congr 1; funext x; ring
  have hB' : (∫ x, Ψ2 (D V 0 0 s t x) * (2 * D V 0 1 s t x * D V 2 1 s t x)) =
      -(2 * ∫ x, (Ψ3 (D V 0 0 s t x) * D V 1 0 s t x * D V 0 1 s t x +
        Ψ2 (D V 0 0 s t x) * D V 1 1 s t x) * D V 1 1 s t x) := by
    rw [← mul_neg, ← e2, ← integral_const_mul]; congr 1; funext x; ring
  rw [integral_add hA hB, hA', hB', ← integral_const_mul, neg_add, neg_neg, neg_neg,
    ← integral_add i1 (i2.const_mul 2)]
  unfold PhiST
  congr 1; funext x; unfold mixedIntegrand; ring

theorem continuousOn_PhiST (h : IsC4On Ψ Ψ1 Ψ2 Ψ3 Ψ4 U) {t : ℝ} (ht : 0 < t) :
    ContinuousOn (fun s => PhiST Ψ2 Ψ3 Ψ4 V s t) (Ioi 0) := by
  obtain ⟨-, -, hΨ2c, hΨ3c, hΨ4c⟩ := h4_contOn h
  intro s hs
  have hs : 0 < s := hs
  refine ContinuousAt.continuousWithinAt ?_
  set S := Icc (s / 2) (2 * s) with hS
  have hSn : S ∈ 𝓝 s := Icc_mem_nhds (by linarith) (by linarith)
  have hSpos : ∀ s' ∈ S, 0 < s' := fun s' hs' => by linarith [hs'.1]
  set g := D V 0 0 (2 * (2 * s)) (2 * t) with hg
  have hg01 := h4_g01 hV hfin (by linarith : 0 < 2 * (2 * s)) (by linarith : 0 < 2 * t)
  have hgi : Integrable g := integrable_D hV hfin 0 0 (by linarith) (by linarith)
  have hD : ∀ a b, h4_Dom g S (fun s' x => D V a b s' t x) := fun a b =>
    h4_Dom_D_s hV hfin a b (by linarith) (by linarith) ht
  have hΨ : ∀ {Ψk : ℝ → ℝ}, ContinuousOn Ψk (Icc 0 1) →
      h4_Bdd S (fun s' x => Ψk (D V 0 0 s' t x)) := fun hk =>
    h4_Bdd_comp hV hfin hk (fun p => p) (fun _ => t) hSpos (fun _ _ => ht)
  have hF : h4_Dom g S (fun s' x => mixedIntegrand Ψ2 Ψ3 Ψ4 V s' t x) :=
    (((hΨ hΨ4c).mul_dom (((hD 1 0).mul hg01 (hD 0 1)).sq hg01)).add
      ((((h4_Bdd.const S 4).mul (hΨ hΨ3c)).mul_dom ((hD 1 0).mul hg01 (hD 0 1))).mul hg01
        (hD 1 1))).add
      (((h4_Bdd.const S 2).mul (hΨ hΨ2c)).mul_dom ((hD 1 1).sq hg01))
  obtain ⟨K, hK⟩ := hF.norm_le
  unfold PhiST
  refine continuousAt_of_dominated (bound := fun x => K * g x) ?_ ?_ (hgi.const_mul K) ?_
  · filter_upwards [hSn] with s' hs' using (hF.cont s' hs').aestronglyMeasurable
  · filter_upwards [hSn] with s' hs' using Filter.Eventually.of_forall fun x => hK s' hs' x
  · refine Filter.Eventually.of_forall fun x => ?_
    have hU := h4_mem_U hV hfin h hs ht x
    have c00 : ContinuousAt (fun s' => D V 0 0 s' t x) s :=
      (hasDerivAt_D_s hV hfin 0 0 hs ht x).continuousAt
    have c10 : ContinuousAt (fun s' => D V 1 0 s' t x) s :=
      (hasDerivAt_D_s hV hfin 1 0 hs ht x).continuousAt
    have c01 : ContinuousAt (fun s' => D V 0 1 s' t x) s :=
      (hasDerivAt_D_s hV hfin 0 1 hs ht x).continuousAt
    have c11 : ContinuousAt (fun s' => D V 1 1 s' t x) s :=
      (hasDerivAt_D_s hV hfin 1 1 hs ht x).continuousAt
    have cΨ2 : ContinuousAt (fun s' => Ψ2 (D V 0 0 s' t x)) s :=
      ContinuousAt.comp (f := fun s' => D V 0 0 s' t x) (h.d3 _ hU).continuousAt c00
    have cΨ3 : ContinuousAt (fun s' => Ψ3 (D V 0 0 s' t x)) s :=
      ContinuousAt.comp (f := fun s' => D V 0 0 s' t x) (h.d4 _ hU).continuousAt c00
    have cΨ4 : ContinuousAt (fun s' => Ψ4 (D V 0 0 s' t x)) s :=
      ContinuousAt.comp (f := fun s' => D V 0 0 s' t x) (h.cont4.continuousAt (h.isOpen.mem_nhds hU)) c00
    unfold mixedIntegrand
    exact ((cΨ4.mul ((c10.mul c01).pow 2)).add
      (((continuousAt_const.mul cΨ3).mul (c10.mul c01)).mul c11)).add
      ((continuousAt_const.mul cΨ2).mul (c11.pow 2))

theorem continuousOn_PhiT (h : IsC4On Ψ Ψ1 Ψ2 Ψ3 Ψ4 U) {s : ℝ} (hs : 0 < s) :
    ContinuousOn (fun t => PhiT Ψ2 V s t) (Ioi 0) := by
  obtain ⟨-, -, hΨ2c, -, -⟩ := h4_contOn h
  intro t ht
  have ht : 0 < t := ht
  refine ContinuousAt.continuousWithinAt ?_
  set S := Icc (t / 2) (2 * t) with hS
  have hSn : S ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
  have hSpos : ∀ t' ∈ S, 0 < t' := fun t' ht' => by linarith [ht'.1]
  set g := D V 0 0 (2 * s) (2 * (2 * t)) with hg
  have hg01 := h4_g01 hV hfin (by linarith : 0 < 2 * s) (by linarith : 0 < 2 * (2 * t))
  have hgi : Integrable g := integrable_D hV hfin 0 0 (by linarith) (by linarith)
  have hD : ∀ a b, h4_Dom g S (fun t' x => D V a b s t' x) := fun a b =>
    h4_Dom_D_t hV hfin a b hs (by linarith) (by linarith)
  have hΨ : ∀ {Ψk : ℝ → ℝ}, ContinuousOn Ψk (Icc 0 1) →
      h4_Bdd S (fun t' x => Ψk (D V 0 0 s t' x)) := fun hk =>
    h4_Bdd_comp hV hfin hk (fun _ => s) (fun p => p) (fun _ _ => hs) hSpos
  have hF : h4_Dom g S (fun t' x => Ψ2 (D V 0 0 s t' x) * D V 0 1 s t' x ^ 2) :=
    (hΨ hΨ2c).mul_dom ((hD 0 1).sq hg01)
  obtain ⟨K, hK⟩ := hF.norm_le
  unfold PhiT
  refine ContinuousAt.neg ?_
  refine continuousAt_of_dominated (bound := fun x => K * g x) ?_ ?_ (hgi.const_mul K) ?_
  · filter_upwards [hSn] with t' ht' using (hF.cont t' ht').aestronglyMeasurable
  · filter_upwards [hSn] with t' ht' using Filter.Eventually.of_forall fun x => hK t' ht' x
  · refine Filter.Eventually.of_forall fun x => ?_
    have hU := h4_mem_U hV hfin h hs ht x
    have c00 : ContinuousAt (fun t' => D V 0 0 s t' x) t :=
      (hasDerivAt_D_t hV hfin 0 0 hs ht x).continuousAt
    have c01 : ContinuousAt (fun t' => D V 0 1 s t' x) t :=
      (hasDerivAt_D_t hV hfin 0 1 hs ht x).continuousAt
    have cΨ2 : ContinuousAt (fun t' => Ψ2 (D V 0 0 s t' x)) t :=
      ContinuousAt.comp (f := fun t' => D V 0 0 s t' x) (h.d3 _ hU).continuousAt c00
    exact cΨ2.mul (c01.pow 2)

omit hV hfin in
/-- `|Ψ y| ≤ L y` on `[0, 1]` when `Ψ 0 = 0`. -/
theorem h4_Psi_lin (h : IsC4On Ψ Ψ1 Ψ2 Ψ3 Ψ4 U) (h0 : Ψ 0 = 0) :
    ∃ L : ℝ, ∀ y ∈ Icc (0 : ℝ) 1, |Ψ y| ≤ L * y := by
  obtain ⟨-, hΨ1c, -, -, -⟩ := h4_contOn h
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hΨ1c
  refine ⟨M, fun y hy => ?_⟩
  have := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := Ψ) (f' := Ψ1) (fun z hz => (h.d1 z (h.subset hz)).hasDerivWithinAt) hM
    (left_mem_Icc.2 zero_le_one) hy
  simpa [h0, Real.norm_eq_abs, abs_of_nonneg hy.1] using this

/-- The `t`-derivative of `Φ`; this needs `Ψ 0 = 0` (otherwise `Ψ ∘ u` is not integrable). -/
theorem hasDerivAt_Phi_t (h : IsC4On Ψ Ψ1 Ψ2 Ψ3 Ψ4 U) (h0 : Ψ 0 = 0) {s t : ℝ} (hs : 0 < s)
    (ht : 0 < t) : HasDerivAt (fun t => Phi Ψ V s t) (PhiT Ψ2 V s t) t := by
  obtain ⟨hΨc, hΨ1c, hΨ2c, -, -⟩ := h4_contOn h
  set S := Icc (t / 2) (2 * t) with hS
  have htS : t ∈ S := ⟨by linarith, by linarith⟩
  have hSpos : ∀ t' ∈ S, 0 < t' := fun t' ht' => by linarith [ht'.1]
  set g := D V 0 0 (2 * s) (2 * (2 * t)) with hg
  have hg01 := h4_g01 hV hfin (by linarith : 0 < 2 * s) (by linarith : 0 < 2 * (2 * t))
  have hgi : Integrable g := integrable_D hV hfin 0 0 (by linarith) (by linarith)
  have hD : ∀ a b, h4_Dom g S (fun t' x => D V a b s t' x) := fun a b =>
    h4_Dom_D_t hV hfin a b hs (by linarith) (by linarith)
  have hΨ : ∀ {Ψk : ℝ → ℝ}, ContinuousOn Ψk (Icc 0 1) →
      h4_Bdd S (fun t' x => Ψk (D V 0 0 s t' x)) := fun hk =>
    h4_Bdd_comp hV hfin hk (fun _ => s) (fun p => p) (fun _ _ => hs) hSpos
  have hF' : h4_Dom g S (fun t' x => Ψ1 (D V 0 0 s t' x) * D V 0 2 s t' x) :=
    (hΨ hΨ1c).mul_dom (hD 0 2)
  obtain ⟨K, hK⟩ := hF'.norm_le
  -- integrability of `Ψ ∘ u`
  obtain ⟨L, hL⟩ := h4_Psi_lin h h0
  have hFint : Integrable (fun x => Ψ (D V 0 0 s t x)) := by
    refine Integrable.mono' ((integrable_D hV hfin 0 0 hs ht).const_mul L)
      (h4_cont_comp hV hfin hΨc hs ht).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs]
    exact hL _ ⟨D_zero_nonneg hV hfin hs ht x, D_zero_le_one hV hfin hs ht x⟩
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (x₀ := t)
    (F := fun t' x => Ψ (D V 0 0 s t' x))
    (F' := fun t' x => Ψ1 (D V 0 0 s t' x) * D V 0 2 s t' x)
    (bound := fun x => K * g x) (Icc_mem_nhds (by linarith) (by linarith))
    (by
      filter_upwards [Ioi_mem_nhds ht] with t' ht'
      exact (h4_cont_comp hV hfin hΨc hs ht').aestronglyMeasurable)
    hFint
    ((hF'.cont t htS).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x t' ht' => hK t' ht' x)
    (hgi.const_mul K)
    (Filter.Eventually.of_forall fun x t' ht' => by
      have ht'0 := hSpos t' ht'
      exact (h.d1 _ (h4_mem_U hV hfin h hs ht'0 x)).comp t' (hasDerivAt_D_t hV hfin 0 0 hs ht'0 x))
  refine key.2.congr_deriv ?_
  have hU := h4_mem_U hV hfin h hs ht
  have e := h4_ibp ((0 : ℝ), (1 : ℝ))
    (fun x => (h.d2 _ (hU x)).comp_hasFDerivAt x (hasFDerivAt_D hV hfin 0 0 hs ht x))
    (fun x => hasFDerivAt_D hV hfin 0 1 hs ht x)
    (fv := fun x => Ψ2 (D V 0 0 s t x) * D V 0 1 s t x)
    (gv := fun x => D V 0 2 s t x)
    (fun x => by simp) (fun x => by simp)
    ((((hΨ hΨ2c).mul_dom (hD 0 1)).mul hg01 (hD 0 1)).integrable hgi htS)
    (((hΨ hΨ1c).mul_dom (hD 0 2)).integrable hgi htS)
    (((hΨ hΨ1c).mul_dom (hD 0 1)).integrable hgi htS)
  simp only [Function.comp_apply] at e
  rw [e]
  unfold PhiT
  congr 2; funext x; ring

/-- Lemma 6.7, box form; this needs `Ψ 0 = 0` (otherwise `Φ` is not an integral of an
integrable function). -/
theorem Phi_box (h : IsC4On Ψ Ψ1 Ψ2 Ψ3 Ψ4 U) (h0 : Ψ 0 = 0) {a b c d : ℝ} (ha : 0 < a)
    (hab : a ≤ b) (hc : 0 < c) (hcd : c ≤ d) :
    Phi Ψ V a c - Phi Ψ V a d - Phi Ψ V b c + Phi Ψ V b d =
      ∫ s in a..b, ∫ t in c..d, PhiST Ψ2 Ψ3 Ψ4 V s t := by
  have hV' : MeasurableSet (Prod.swap ⁻¹' V) := measurable_swap hV
  have hfin' : volume (Prod.swap ⁻¹' V) ≠ ∞ := by
    have : volume (Prod.swap ⁻¹' V) = volume V :=
      (Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
        ).measure_preimage hV.nullMeasurableSet
    rw [this]; exact hfin
  have inner : ∀ s : ℝ, 0 < s →
      ∫ t in c..d, PhiST Ψ2 Ψ3 Ψ4 V s t =
        PhiT Ψ2 (Prod.swap ⁻¹' V) d s - PhiT Ψ2 (Prod.swap ⁻¹' V) c s := by
    intro s hs
    have e : ∫ t in c..d, PhiST Ψ2 Ψ3 Ψ4 V s t =
        ∫ t in c..d, PhiST Ψ2 Ψ3 Ψ4 (Prod.swap ⁻¹' V) t s :=
      intervalIntegral.integral_congr (fun t _ => h4_PhiST_swap Ψ2 Ψ3 Ψ4 V s t)
    rw [e]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => PhiT Ψ2 (Prod.swap ⁻¹' V) t s) (fun t ht => ?_) ?_
    · rw [uIcc_of_le hcd] at ht
      exact hasDerivAt_PhiT_s hV' hfin' h (hc.trans_le ht.1) hs
    · refine ((continuousOn_PhiST hV' hfin' h hs).mono ?_).intervalIntegrable
      rw [uIcc_of_le hcd]
      exact fun t ht => hc.trans_le ht.1
  rw [intervalIntegral.integral_congr (fun s hs => inner s (by
    rw [uIcc_of_le hab] at hs; exact ha.trans_le hs.1))]
  have hI : ∀ t : ℝ, 0 < t → IntervalIntegrable (fun s => PhiT Ψ2 (Prod.swap ⁻¹' V) t s)
      volume a b := by
    intro t ht
    refine ((continuousOn_PhiT hV' hfin' h ht).mono ?_).intervalIntegrable
    rw [uIcc_of_le hab]
    exact fun s hs => ha.trans_le hs.1
  have hFTC : ∀ t : ℝ, 0 < t → ∫ s in a..b, PhiT Ψ2 (Prod.swap ⁻¹' V) t s =
      Phi Ψ (Prod.swap ⁻¹' V) t b - Phi Ψ (Prod.swap ⁻¹' V) t a := by
    intro t ht
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s => Phi Ψ (Prod.swap ⁻¹' V) t s) (fun s hs => ?_) (hI t ht)
    rw [uIcc_of_le hab] at hs
    exact hasDerivAt_Phi_t hV' hfin' h h0 ht (ha.trans_le hs.1)
  rw [intervalIntegral.integral_sub (hI d (hc.trans_le hcd)) (hI c hc), hFTC d (hc.trans_le hcd),
    hFTC c hc, h4_Phi_swap Ψ V a c, h4_Phi_swap Ψ V a d, h4_Phi_swap Ψ V b c,
    h4_Phi_swap Ψ V b d]
  ring

end Heat
end SFBelow
