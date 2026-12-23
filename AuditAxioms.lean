module

public import GaussianCatalan
public import Solution

@[expose] public section

/-!
  # Formal Axiom & Kernel Soundness Audit (`AuditAxioms.lean`)
  Prints the exact kernel axiom footprint of every major lemma, proposition,
  and main theorem in `GaussianCatalan` and `Solution` (`Lean 4 v4.37.1`).
-/

-- 1. Pure-kernel Solution declarations verified by Palomar / Comparator / con-ron / nanoda:
#print axioms GaussianCatalanChallenge.chal_lemma1_no_unit_or_mixed_solution
#print axioms GaussianCatalanChallenge.chal_thm_no_even_even_signed_catalan
#print axioms GaussianCatalanChallenge.chal_thm_no_equal_odd_signed_catalan
#print axioms GaussianCatalanChallenge.chal_prop_signed_2_3_gaussian
#print axioms GaussianCatalanChallenge.chal_prop_same_odd_prime_diff_two
#print axioms GaussianCatalanChallenge.chal_prop_no_mixed_3_p_not_dvd3
#print axioms GaussianCatalanChallenge.chal_theorem1_no_high_exponent_gaussian_catalan
#print axioms GaussianCatalanChallenge.chal_theorem2_full_signed_gaussian_catalan
#print axioms GaussianCatalanChallenge.chal_corollary1_classical_gaussian_catalan

-- 2. Zero-axiom rational Cover-X interval audit & internal pure-kernel main theorems:
#print axioms GaussianCatalan.QRat.gaussian_atg_rational_audit_verified
#print axioms GaussianCatalan.theorem1_high_exponents_from_spec
#print axioms GaussianCatalan.theorem2_full_signed_gaussian_catalan_from_spec
#print axioms GaussianCatalan.corollary1_classical_gaussian_catalan_from_spec

-- 3. Native-evaluated finite box specializations (`by native_decide` in VerifiedCertificates.lean):
#print axioms GaussianCatalan.finiteGaussianSearchCert_verified
#print axioms GaussianCatalan.theorem1_from_ATG
#print axioms GaussianCatalan.theorem2_from_ATG
#print axioms GaussianCatalan.corollary1_from_ATG
