import SFBelow.Infrastructure

/-!
# The continuous two-parameter square function (paper, Section 6)

Definitions, on `ℝ × ℝ`.  The results are proved in `SFBelow.Heat.Kernel` (the heat kernel),
`SFBelow.Heat.Semigroup` (the semigroup `u` and its derivatives), `SFBelow.Heat.Mixed`
(Lemma 6.7), `SFBelow.Heat.Limits` (the limits of `Φ`) and `SFBelow.Heat.Main` (Theorem 6.3).  The heat kernel on `ℝ` is
`h_s(x) = s^{-1/2} gauss(x/√s)` with `gauss(y) = (4π)^{-1/2} e^{-y²/4}`, so that
`∂_x^k h_s(x) = s^{-(k+1)/2} gauss^{(k)}(x/√s)`; this is `heatD k s x`.  For a measurable
`V ⊆ ℝ × ℝ` of finite measure, `D V a b s t x = ∫ ∂^a h_s(x₁ - y₁) ∂^b h_t(x₂ - y₂) 1_V(y) dy`
is `∂₁^a ∂₂^b` of `u = (h_s ⊗ h_t) * 1_V`.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal Real

noncomputable section

namespace SFBelow
namespace Heat

/-! ### The heat kernel on `ℝ` -/

/-- The heat kernel at time `1`: `(4π)^{-1/2} e^{-y²/4}`. -/
def gauss (y : ℝ) : ℝ := (4 * π) ^ (-(1 / 2 : ℝ)) * Real.exp (-(y ^ 2) / 4)

/-- `∂_x^k h_s(x)` for the heat kernel `h_s(x) = s^{-1/2} gauss(x/√s)`. -/
def heatD (k : ℕ) (s x : ℝ) : ℝ :=
  s ^ (-((k : ℝ) + 1) / 2) * iteratedDeriv k gauss (x / Real.sqrt s)

/-- The heat kernel `h_s`. -/
abbrev heat (s x : ℝ) : ℝ := heatD 0 s x

/-! ### The two-parameter heat semigroup of an indicator -/

/-- `∂₁^a ∂₂^b ((h_s ⊗ h_t) * 1_V)`. -/
def D (V : Set (ℝ × ℝ)) (a b : ℕ) (s t : ℝ) (x : ℝ × ℝ) : ℝ :=
  ∫ y, heatD a s (x.1 - y.1) * heatD b t (x.2 - y.2) * V.indicator 1 y

/-! ### The mixed derivative identity (Lemma 6.7) -/

/-- `Φ(s,t) = ∫ Ψ(u(x; s, t)) dx`. -/
def Phi (Ψ : ℝ → ℝ) (V : Set (ℝ × ℝ)) (s t : ℝ) : ℝ := ∫ x, Ψ (D V 0 0 s t x)

/-- `-∫ Ψ''(u) (∂₂u)²`, the `t`-derivative of `Φ`. -/
def PhiT (Ψ2 : ℝ → ℝ) (V : Set (ℝ × ℝ)) (s t : ℝ) : ℝ :=
  -∫ x, Ψ2 (D V 0 0 s t x) * D V 0 1 s t x ^ 2

/-- The integrand of `∂_s ∂_t Φ`: `Ψ''''(u) P² + 4 Ψ'''(u) P Q + 2 Ψ''(u) Q²` with
`P = ∂₁u ∂₂u` and `Q = ∂₁∂₂u`. -/
def mixedIntegrand (Ψ2 Ψ3 Ψ4 : ℝ → ℝ) (V : Set (ℝ × ℝ)) (s t : ℝ) (x : ℝ × ℝ) : ℝ :=
  Ψ4 (D V 0 0 s t x) * (D V 1 0 s t x * D V 0 1 s t x) ^ 2 +
    4 * Ψ3 (D V 0 0 s t x) * (D V 1 0 s t x * D V 0 1 s t x) * D V 1 1 s t x +
    2 * Ψ2 (D V 0 0 s t x) * D V 1 1 s t x ^ 2

/-- `∂_s ∂_t Φ`. -/
def PhiST (Ψ2 Ψ3 Ψ4 : ℝ → ℝ) (V : Set (ℝ × ℝ)) (s t : ℝ) : ℝ :=
  ∫ x, mixedIntegrand Ψ2 Ψ3 Ψ4 V s t x

/-- Hypotheses on `Ψ`: four derivatives on an open set `U ⊇ [0, 1]`, the fourth continuous. -/
structure IsC4On (Ψ Ψ1 Ψ2 Ψ3 Ψ4 : ℝ → ℝ) (U : Set ℝ) : Prop where
  isOpen : IsOpen U
  subset : Icc 0 1 ⊆ U
  d1 : ∀ y ∈ U, HasDerivAt Ψ (Ψ1 y) y
  d2 : ∀ y ∈ U, HasDerivAt Ψ1 (Ψ2 y) y
  d3 : ∀ y ∈ U, HasDerivAt Ψ2 (Ψ3 y) y
  d4 : ∀ y ∈ U, HasDerivAt Ψ3 (Ψ4 y) y
  cont4 : ContinuousOn Ψ4 U

/-! ### Limits of `Φ` -/

/-! ### The square functions -/

/-- `(A 1_V)²(x) = 4 ∫∫ ((h_s ⊗ h_t) * (∂₁∂₂u)²)(x) ds dt`. -/
def areaFunSq (V : Set (ℝ × ℝ)) (x : ℝ × ℝ) : ℝ≥0∞ :=
  4 * ∫⁻ s in Ioi 0, ∫⁻ t in Ioi 0,
    ENNReal.ofReal (∫ y, heat s (x.1 - y.1) * heat t (x.2 - y.2) * D V 1 1 s t y ^ 2)

end Heat
end SFBelow
