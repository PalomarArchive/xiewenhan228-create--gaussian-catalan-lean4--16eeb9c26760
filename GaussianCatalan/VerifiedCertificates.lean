module

/-
  GaussianCatalan/VerifiedCertificates.lean
  Native-compiled finite Gaussian lattice box verification (`FiniteGaussianSearchCert`)
  and direct specialization of Theorem 1.1, Theorem 1.2, and Corollary 1.3 to the single
  upstream Cover-X spectral height specification `hATG : CoverXGaussianSpec`.
-/

public import GaussianCatalan.MainTheorems
public meta import GaussianCatalan.FiniteExhaustion

@[expose] public section

namespace GaussianCatalan

open GInt

theorem checkBox_2_p_ge3_verified : checkBox_2_p_ge3 = true := by native_decide
theorem checkBox_2_5_k1_verified  : checkBox_2_5_k1  = true := by native_decide
theorem checkBox_3_p_dvd3_verified : checkBox_3_p_dvd3 = true := by native_decide
theorem checkBox_q_p_lt_verified  : checkBox_q_p_lt  = true := by native_decide

theorem finiteGaussianSearchCert_verified : FiniteGaussianSearchCert := by
  unfold FiniteGaussianSearchCert checkAllFiniteGaussianBoxes
  rw [checkBox_2_p_ge3_verified, checkBox_2_5_k1_verified,
      checkBox_3_p_dvd3_verified, checkBox_q_p_lt_verified]
  rfl

/-- **Theorem 1.1** specialized with the machine-verified finite Gaussian box certificate:
    ZERO nonzero solutions to `ε α^m + δ β^n = 1` in `Z[i] \ {0}` for ALL `m, n ≥ 3`. -/
theorem theorem1_from_ATG (hATG : CoverXGaussianSpec)
    {m n : Nat} {ε δ : Int} {α β : GInt}
    (hm : 3 ≤ m) (hn : 3 ≤ n) (hε : IsSign ε) (hδ : IsSign δ)
    (hα : α ≠ 0) (hβ : β ≠ 0) :
    ofInt ε * (α ^ m) + ofInt δ * (β ^ n) ≠ 1 :=
  theorem1_no_high_exponent_gaussian_catalan hATG finiteGaussianSearchCert_verified hm hn hε hδ hα hβ

/-- **Theorem 1.2** specialized with the machine-verified finite Gaussian box certificate:
    Complete classification (`48` signed solutions) for ALL `m, n ≥ 2` and `ε, δ ∈ {±1}`. -/
theorem theorem2_from_ATG (hATG : CoverXGaussianSpec)
    {m n : Nat} {ε δ : Int} {α β : GInt}
    (hm : 2 ≤ m) (hn : 2 ≤ n) (hε : IsSign ε) (hδ : IsSign δ)
    (hα : α ≠ 0) (hβ : β ≠ 0) :
    ofInt ε * (α ^ m) + ofInt δ * (β ^ n) = 1 ↔
      IsSignedGaussianCatalanSol m n ε δ α β :=
  theorem2_full_signed_gaussian_catalan hATG finiteGaussianSearchCert_verified hm hn hε hδ hα hβ

/-- **Corollary 1.3** specialized with the machine-verified finite Gaussian box certificate:
    Complete classification (`12` solutions) of `α^m - β^n = 1` in `Z[i] \ {0}` for ALL `m, n ≥ 2`. -/
theorem corollary1_from_ATG (hATG : CoverXGaussianSpec)
    {m n : Nat} {α β : GInt}
    (hm : 2 ≤ m) (hn : 2 ≤ n) (hα : α ≠ 0) (hβ : β ≠ 0) :
    α ^ m - β ^ n = 1 ↔ IsClassicalGaussianCatalanSol m n α β :=
  corollary1_classical_gaussian_catalan hATG finiteGaussianSearchCert_verified hm hn hα hβ

end GaussianCatalan
