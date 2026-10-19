import SFBelow

/-!
# Axiom check

Prints the axioms used by the main results of the formalization. Every line should read
`[propext, Classical.choice, Quot.sound]`; in particular `sorryAx` must not appear.

Run with `lake env lean scripts/CheckAxioms.lean` after `lake build`.
-/

-- Section 2: indicator martingales (Theorem 2.1 and sharpness of 1/3)
#print axioms SFBelow.Martingale.main_identity
#print axioms SFBelow.Martingale.main_lower_bound
#print axioms SFBelow.martingale_sharpness

-- Section 3: the weighted dyadic lower bound (Theorem 3.1)
#print axioms SFBelow.weighted_dyadic

-- Section 4: wavelet square functions
#print axioms SFBelow.calderonZygmund_L4
#print axioms SFBelow.WaveletSystem.exists_uniformL4Bound
#print axioms SFBelow.WaveletSystem.cubic_estimate
#print axioms SFBelow.WaveletSystem.large_coefficients
#print axioms SFBelow.WaveletSystem.lower_bound
#print axioms SFBelow.WaveletSystem.local_lemma
#print axioms SFBelow.WaveletSystem.weighted_lower_bound

-- Section 6: the continuous two-parameter square function (Theorem 6.3, on ℝ × ℝ)
#print axioms SFBelow.Heat.energy_eq
#print axioms SFBelow.Heat.lintegral_areaFunSq
#print axioms SFBelow.Heat.sqrt_energy_bound
#print axioms SFBelow.Heat.lower_bound
#print axioms SFBelow.Heat.energy1_eq
#print axioms SFBelow.Heat.lintegral_areaFun1Sq
#print axioms SFBelow.Heat.setLIntegral_areaFun1Sq

-- Sections 5.1–5.4: the two-parameter Haar square function (Lemmas 5.6, 5.8, Theorem 5.1)
#print axioms SFBelow.TwoParameter.telescope
#print axioms SFBelow.TwoParameter.local_inequality
#print axioms SFBelow.TwoParameter.lower_bound

-- Section 5.5: product sets and the best constant
#print axioms SFBelow.TwoParameter.trilinear
#print axioms SFBelow.TwoParameter.one_param_identity
#print axioms SFBelow.TwoParameter.product_sets
#print axioms SFBelow.TwoParameter.paraproduct_a
#print axioms SFBelow.TwoParameter.determinant_formula_finite
#print axioms SFBelow.TwoParameter.example_below
#print axioms SFBelow.TwoParameter.bestConstant_bounds
