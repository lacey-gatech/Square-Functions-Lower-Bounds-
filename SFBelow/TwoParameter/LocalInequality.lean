import Mathlib

/-!
# The local inequality (paper, Lemma 5.8; blueprint, Section 6.3)

Fully proved: `local_inequality` and all lemmas it depends on.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

noncomputable section

namespace SFBelow.TwoParameter

/-- `Ψ(x) = x^{5/2}` for `x ≥ 0` (and `0` for `x < 0`, since `√x = 0` there). -/
def Psi (x : ℝ) : ℝ := x ^ 2 * Real.sqrt x

theorem Psi_nonneg (x : ℝ) : 0 ≤ Psi x := mul_nonneg (sq_nonneg x) (Real.sqrt_nonneg x)

theorem Psi_le_self {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : Psi x ≤ x := by
  obtain ⟨h0, h1⟩ := hx
  have hs : Real.sqrt x ≤ 1 := Real.sqrt_le_one.mpr h1
  unfold Psi
  nlinarith [mul_le_mul_of_nonneg_left hs (sq_nonneg x), mul_le_mul_of_nonneg_left h1 h0]

theorem Psi_of_nonpos {x : ℝ} (hx : x ≤ 0) : Psi x = 0 := by
  simp [Psi, Real.sqrt_eq_zero'.mpr hx]

theorem continuous_Psi : Continuous Psi := (continuous_pow 2).mul Real.continuous_sqrt

theorem hasDerivAt_Psi_of_ne {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt Psi (5 / 2 * x * Real.sqrt x) x := by
  rcases lt_or_gt_of_ne hx with h | h
  · have hev : Psi =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds h] with y hy
      exact Psi_of_nonpos (le_of_lt hy)
    have : 5 / 2 * x * Real.sqrt x = 0 := by simp [Real.sqrt_eq_zero'.mpr h.le]
    rw [this]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev
  · have hs : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr h).ne'
    have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt h.le
    have h1 := (hasDerivAt_pow 2 x).mul (Real.hasDerivAt_sqrt hx)
    refine h1.congr_deriv ?_
    field_simp
    rw [hsq]
    norm_num
    ring

theorem hasDerivAt_deriv_Psi_of_ne {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun x => 5 / 2 * x * Real.sqrt x) (15 / 4 * Real.sqrt x) x := by
  rcases lt_or_gt_of_ne hx with h | h
  · have hev : (fun x => 5 / 2 * x * Real.sqrt x) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds h] with y hy
      simp [Real.sqrt_eq_zero'.mpr (le_of_lt hy)]
    have : 15 / 4 * Real.sqrt x = 0 := by simp [Real.sqrt_eq_zero'.mpr h.le]
    rw [this]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev
  · have hs : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr h).ne'
    have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt h.le
    have h1 := ((hasDerivAt_id' x).const_mul (5 / 2 : ℝ)).mul (Real.hasDerivAt_sqrt hx)
    refine h1.congr_deriv ?_
    field_simp
    rw [hsq]
    ring

theorem hasDerivAt_Psi (x : ℝ) : HasDerivAt Psi (5 / 2 * x * Real.sqrt x) x := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact hasDerivAt_of_hasDerivAt_of_ne (fun y hy => hasDerivAt_Psi_of_ne hy)
      continuous_Psi.continuousAt (by fun_prop)
  · exact hasDerivAt_Psi_of_ne hx

theorem hasDerivAt_deriv_Psi (x : ℝ) :
    HasDerivAt (fun x => 5 / 2 * x * Real.sqrt x) (15 / 4 * Real.sqrt x) x := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact hasDerivAt_of_hasDerivAt_of_ne (fun y hy => hasDerivAt_deriv_Psi_of_ne hy)
      (by fun_prop) (by fun_prop)
  · exact hasDerivAt_deriv_Psi_of_ne hx

/-- The mixed second difference `Δ` with `a,b,c,d = p_ll, p_lr, p_rl, p_rr`. -/
def mixedDiff (a b c d : ℝ) : ℝ :=
  (Psi a + Psi b + Psi c + Psi d) / 4 - (Psi ((a + b) / 2) + Psi ((c + d) / 2)) / 2
    - (Psi ((a + c) / 2) + Psi ((b + d) / 2)) / 2 + Psi ((a + b + c + d) / 4)

/-- `Γ(v) = ½Ψ(v₁) + ½Ψ(v₂) - Ψ(½(v₁+v₂))`. -/
def Gamma (x y : ℝ) : ℝ := (Psi x + Psi y) / 2 - Psi ((x + y) / 2)

theorem mixedDiff_eq_Gamma (a b c d : ℝ) :
    mixedDiff a b c d = (Gamma a b + Gamma c d) / 2 - Gamma ((a + c) / 2) ((b + d) / 2) := by
  have h : ((a + c) / 2 + (b + d) / 2) / 2 = (a + b + c + d) / 4 := by ring
  simp only [mixedDiff, Gamma, h]
  ring

theorem symmetric_second_difference_le {φ φ' φ'' : ℝ → ℝ} {M : ℝ}
    (h1 : ∀ s, HasDerivAt φ (φ' s) s) (h2 : ∀ s, HasDerivAt φ' (φ'' s) s)
    (hM : ∀ s ∈ Icc (0 : ℝ) (1 / 2), φ'' s + φ'' (-s) ≤ 2 * M) :
    φ (1 / 2) / 2 + φ (-1 / 2) / 2 - φ 0 ≤ M / 8 := by
  -- `G = ψ'` and `g = ψ` for `ψ(s) = ½φ(s) + ½φ(-s) - φ(0) - (M/2) s²`
  let G : ℝ → ℝ := fun s => φ' s / 2 - φ' (-s) / 2 - M * s
  let g : ℝ → ℝ := fun s => φ s / 2 + φ (-s) / 2 - φ 0 - M / 2 * s ^ 2
  have hGd : ∀ s, HasDerivAt G (φ'' s / 2 + φ'' (-s) / 2 - M) s := by
    intro s
    have hneg : HasDerivAt (fun s => φ' (-s)) (φ'' (-s) * (-1)) s :=
      (h2 (-s)).comp s (hasDerivAt_neg s)
    refine ((((h2 s).div_const 2).sub (hneg.div_const 2)).sub
      ((hasDerivAt_id' s).const_mul M)).congr_deriv ?_
    ring
  have hgd : ∀ s, HasDerivAt g (G s) s := by
    intro s
    have hneg : HasDerivAt (fun s => φ (-s)) (φ' (-s) * (-1)) s :=
      (h1 (-s)).comp s (hasDerivAt_neg s)
    refine (((((h1 s).div_const 2).add (hneg.div_const 2)).sub_const (φ 0)).sub
      ((hasDerivAt_pow 2 s).const_mul (M / 2))).congr_deriv ?_
    simp only [G]
    ring
  have hGanti : AntitoneOn G (Icc 0 (1 / 2)) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 (1 / 2))
      (f' := fun s => φ'' s / 2 + φ'' (-s) / 2 - M)
      (fun s _ => (hGd s).continuousAt.continuousWithinAt)
      (fun s _ => (hGd s).hasDerivWithinAt) ?_
    intro s hs
    rw [interior_Icc] at hs
    have := hM s (Ioo_subset_Icc_self hs)
    linarith
  have hGle : ∀ s ∈ Icc (0 : ℝ) (1 / 2), G s ≤ 0 := by
    intro s hs
    have h0 : G 0 = 0 := by simp [G]
    have := hGanti (left_mem_Icc.2 (by norm_num)) hs hs.1
    linarith
  have hganti : AntitoneOn g (Icc 0 (1 / 2)) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 (1 / 2))
      (fun s _ => (hgd s).continuousAt.continuousWithinAt)
      (fun s _ => (hgd s).hasDerivWithinAt)
      (fun s hs => hGle s (Ioo_subset_Icc_self (by rwa [interior_Icc] at hs)))
  have key := hganti (left_mem_Icc.2 (by norm_num)) (right_mem_Icc.2 (by norm_num))
    (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have e : (-1 / 2 : ℝ) = -(1 / 2) := by norm_num
  simp only [g, neg_zero] at key
  rw [e]
  linarith

theorem two_mul_le_of_sq_eq {κ a b σ t : ℝ} (hκ : 0 ≤ κ) (ha : 0 ≤ a) (hb : b ^ 2 = κ * a) :
    2 * b * σ * t ≤ κ * σ ^ 2 + a * t ^ 2 := by
  rcases hκ.eq_or_lt with h | h
  · subst h
    have hb0 : b = 0 := (pow_eq_zero_iff (n := 2) (by norm_num)).mp (by simpa using hb)
    subst hb0
    nlinarith [sq_nonneg t]
  · have key : κ * (κ * σ ^ 2 + a * t ^ 2 - 2 * b * σ * t) = (κ * σ - b * t) ^ 2 := by
      linear_combination -t ^ 2 * hb
    have : 0 ≤ κ * σ ^ 2 + a * t ^ 2 - 2 * b * σ * t := by
      by_contra hneg
      have := mul_neg_of_pos_of_neg h (not_le.mp hneg)
      nlinarith [sq_nonneg (κ * σ - b * t)]
    linarith

theorem qm_am {x y : ℝ} (_hx : 0 ≤ x) (_hy : 0 ≤ y) :
    x + y ≤ 2 * Real.sqrt ((x ^ 2 + y ^ 2) / 2) ∧
    (x - y) ^ 2 = (2 * Real.sqrt ((x ^ 2 + y ^ 2) / 2) - x - y) *
      (2 * Real.sqrt ((x ^ 2 + y ^ 2) / 2) + x + y) := by
  have hs0 : 0 ≤ Real.sqrt ((x ^ 2 + y ^ 2) / 2) := Real.sqrt_nonneg _
  have hs2 : Real.sqrt ((x ^ 2 + y ^ 2) / 2) ^ 2 = (x ^ 2 + y ^ 2) / 2 :=
    Real.sq_sqrt (by positivity)
  constructor
  · nlinarith [sq_nonneg (x - y), sq_nonneg (x + y - 2 * Real.sqrt ((x ^ 2 + y ^ 2) / 2))]
  · linear_combination (-4) * hs2

theorem second_derivative_bound {v₁ v₂ : ℝ} (h₁ : 0 ≤ v₁) (h₂ : 0 ≤ v₂) (σ t : ℝ) :
    15 / 8 * Real.sqrt v₁ * (2 * (σ + t)) ^ 2 + 15 / 8 * Real.sqrt v₂ * (2 * (σ - t)) ^ 2
      - 15 / 16 * Real.sqrt ((v₁ + v₂) / 2) * (4 * σ) ^ 2 ≤
        45 * t ^ 2 * Real.sqrt ((v₁ + v₂) / 2) := by
  obtain ⟨hq1, hq2⟩ := qm_am (Real.sqrt_nonneg v₁) (Real.sqrt_nonneg v₂)
  rw [Real.sq_sqrt h₁, Real.sq_sqrt h₂] at hq1 hq2
  have hs0 : 0 ≤ Real.sqrt ((v₁ + v₂) / 2) := Real.sqrt_nonneg _
  have hx0 : 0 ≤ Real.sqrt v₁ := Real.sqrt_nonneg _
  have hy0 : 0 ≤ Real.sqrt v₂ := Real.sqrt_nonneg _
  have hpsd := two_mul_le_of_sq_eq (σ := σ) (t := t)
    (by linarith : 0 ≤ 2 * Real.sqrt ((v₁ + v₂) / 2) - Real.sqrt v₁ - Real.sqrt v₂)
    (by linarith : 0 ≤ 2 * Real.sqrt ((v₁ + v₂) / 2) + Real.sqrt v₁ + Real.sqrt v₂) hq2
  have h3 := mul_le_mul_of_nonneg_right hq1 (sq_nonneg t)
  nlinarith [hpsd, h3]

theorem sqrt_add_sqrt_le {q u : ℝ} (h1 : 0 ≤ q + u) (h2 : 0 ≤ q - u) :
    Real.sqrt (q + u) + Real.sqrt (q - u) ≤ 2 * Real.sqrt q := by
  have hq : 0 ≤ q := by linarith
  have hA := Real.sq_sqrt h1
  have hB := Real.sq_sqrt h2
  have hC := Real.sq_sqrt hq
  have hA0 := Real.sqrt_nonneg (q + u)
  have hB0 := Real.sqrt_nonneg (q - u)
  have hC0 := Real.sqrt_nonneg q
  nlinarith [sq_nonneg (Real.sqrt (q + u) - Real.sqrt (q - u))]

/-- Lemma 5.8 (the local inequality). -/
theorem local_inequality {a b c d : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (hc : c ∈ Icc (0 : ℝ) 1) (hd : d ∈ Icc (0 : ℝ) 1) :
    mixedDiff a b c d ≤ 45 / 8 * Real.sqrt ((a + b + c + d) / 4) * ((a - b - c + d) / 4) ^ 2 := by
  obtain ⟨ha0, -⟩ := ha
  obtain ⟨hb0, -⟩ := hb
  obtain ⟨hc0, -⟩ := hc
  obtain ⟨hd0, -⟩ := hd
  -- the segment `s ↦ μ + s δ` from `ρ₂` (at `s = -1/2`) to `ρ₁` (at `s = 1/2`)
  let v₁ : ℝ → ℝ := fun s => (a + c) / 2 + s * (a - c)
  let v₂ : ℝ → ℝ := fun s => (b + d) / 2 + s * (b - d)
  let P' : ℝ → ℝ := fun x => 5 / 2 * x * Real.sqrt x
  let P'' : ℝ → ℝ := fun x => 15 / 4 * Real.sqrt x
  let φ : ℝ → ℝ := fun s => Gamma (v₁ s) (v₂ s)
  let φ' : ℝ → ℝ := fun s => (P' (v₁ s) * (a - c) + P' (v₂ s) * (b - d)) / 2
      - P' ((v₁ s + v₂ s) / 2) * (((a - c) + (b - d)) / 2)
  let φ'' : ℝ → ℝ := fun s =>
    (P'' (v₁ s) * (a - c) * (a - c) + P'' (v₂ s) * (b - d) * (b - d)) / 2
      - P'' ((v₁ s + v₂ s) / 2) * (((a - c) + (b - d)) / 2) * (((a - c) + (b - d)) / 2)
  have hv₁ : ∀ s, HasDerivAt v₁ (a - c) s := fun s =>
    (((hasDerivAt_id' s).mul_const (a - c)).const_add ((a + c) / 2)).congr_deriv (one_mul _)
  have hv₂ : ∀ s, HasDerivAt v₂ (b - d) s := fun s =>
    (((hasDerivAt_id' s).mul_const (b - d)).const_add ((b + d) / 2)).congr_deriv (one_mul _)
  have hm : ∀ s, HasDerivAt (fun s => (v₁ s + v₂ s) / 2) (((a - c) + (b - d)) / 2) s :=
    fun s => ((hv₁ s).add (hv₂ s)).div_const 2
  -- first and second derivatives of `φ`
  have h1 : ∀ s, HasDerivAt φ (φ' s) s := by
    intro s
    have A := (hasDerivAt_Psi (v₁ s)).comp s (hv₁ s)
    have B := (hasDerivAt_Psi (v₂ s)).comp s (hv₂ s)
    have C := (hasDerivAt_Psi ((v₁ s + v₂ s) / 2)).comp s (hm s)
    refine (((A.add B).div_const 2).sub C).congr_deriv ?_
    simp only [φ', P']
  have h2 : ∀ s, HasDerivAt φ' (φ'' s) s := by
    intro s
    have A := (hasDerivAt_deriv_Psi (v₁ s)).comp s (hv₁ s)
    have B := (hasDerivAt_deriv_Psi (v₂ s)).comp s (hv₂ s)
    have C := (hasDerivAt_deriv_Psi ((v₁ s + v₂ s) / 2)).comp s (hm s)
    refine ((((A.mul_const (a - c)).add (B.mul_const (b - d))).div_const 2).sub
      (C.mul_const (((a - c) + (b - d)) / 2))).congr_deriv ?_
    simp only [φ'', P'']
  -- the pointwise bound on `φ''`
  have hpt : ∀ s ∈ Icc (-(1 / 2) : ℝ) (1 / 2),
      φ'' s ≤ 45 * ((a - b - c + d) / 4) ^ 2 * Real.sqrt ((v₁ s + v₂ s) / 2) := by
    intro s ⟨hs1, hs2⟩
    have hv1 : 0 ≤ v₁ s := by
      simp only [v₁]
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ 1 / 2 + s by linarith) ha0,
        mul_nonneg (show (0 : ℝ) ≤ 1 / 2 - s by linarith) hc0]
    have hv2 : 0 ≤ v₂ s := by
      simp only [v₂]
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ 1 / 2 + s by linarith) hb0,
        mul_nonneg (show (0 : ℝ) ≤ 1 / 2 - s by linarith) hd0]
    have hb := second_derivative_bound hv1 hv2 ((a + b - c - d) / 4) ((a - b - c + d) / 4)
    calc φ'' s = 15 / 8 * Real.sqrt (v₁ s) * (2 * ((a + b - c - d) / 4 + (a - b - c + d) / 4)) ^ 2
          + 15 / 8 * Real.sqrt (v₂ s) * (2 * ((a + b - c - d) / 4 - (a - b - c + d) / 4)) ^ 2
          - 15 / 16 * Real.sqrt ((v₁ s + v₂ s) / 2) * (4 * ((a + b - c - d) / 4)) ^ 2 := by
            simp only [φ'', P'']
            ring
      _ ≤ _ := hb
  have hM : ∀ s ∈ Icc (0 : ℝ) (1 / 2), φ'' s + φ'' (-s) ≤
      2 * (45 * ((a - b - c + d) / 4) ^ 2 * Real.sqrt ((a + b + c + d) / 4)) := by
    intro s ⟨hs1, hs2⟩
    have hp := hpt s ⟨by linarith, hs2⟩
    have hn := hpt (-s) ⟨by linarith, by linarith⟩
    have ep : (v₁ s + v₂ s) / 2 = (a + b + c + d) / 4 + s * ((a + b - c - d) / 2) := by
      simp only [v₁, v₂]; ring
    have en : (v₁ (-s) + v₂ (-s)) / 2 = (a + b + c + d) / 4 - s * ((a + b - c - d) / 2) := by
      simp only [v₁, v₂]; ring
    have mp : 0 ≤ (a + b + c + d) / 4 + s * ((a + b - c - d) / 2) := by
      rw [← ep]
      simp only [v₁, v₂]
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ 1 / 2 + s by linarith) (add_nonneg ha0 hb0),
        mul_nonneg (show (0 : ℝ) ≤ 1 / 2 - s by linarith) (add_nonneg hc0 hd0)]
    have mn : 0 ≤ (a + b + c + d) / 4 - s * ((a + b - c - d) / 2) := by
      rw [← en]
      simp only [v₁, v₂]
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ 1 / 2 + s by linarith) (add_nonneg hc0 hd0),
        mul_nonneg (show (0 : ℝ) ≤ 1 / 2 - s by linarith) (add_nonneg ha0 hb0)]
    have hsq := sqrt_add_sqrt_le mp mn
    rw [ep] at hp
    rw [en] at hn
    have ht2 : 0 ≤ 45 * ((a - b - c + d) / 4) ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hsq ht2]
  have key := symmetric_second_difference_le h1 h2 hM
  have e1 : v₁ (1 / 2) = a := by simp only [v₁]; ring
  have e2 : v₂ (1 / 2) = b := by simp only [v₂]; ring
  have e3 : v₁ (-1 / 2) = c := by simp only [v₁]; ring
  have e4 : v₂ (-1 / 2) = d := by simp only [v₂]; ring
  have e5 : v₁ 0 = (a + c) / 2 := by simp only [v₁]; ring
  have e6 : v₂ 0 = (b + d) / 2 := by simp only [v₂]; ring
  have hφ : mixedDiff a b c d = φ (1 / 2) / 2 + φ (-1 / 2) / 2 - φ 0 := by
    rw [mixedDiff_eq_Gamma]
    simp only [φ, e1, e2, e3, e4, e5, e6]
    ring
  rw [hφ]
  linarith

end SFBelow.TwoParameter
