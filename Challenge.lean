module

@[expose] public section

/-!
# Generalized Signed Catalan Equation over the Gaussian Integers `ℤ[i]`

Self-contained Challenge module (importing only core Lean 4 `Init`, zero external dependencies)
stating the principal unconditional and global classification theorems for
`ε α^m + δ β^n = 1` (`α, β ∈ ℤ[i] \ {0}`, `m, n ≥ 2`, `ε, δ ∈ {+1, -1}`):

1. **Six unconditional infinite-family theorems** (`chal_lemma1_no_unit_or_mixed_solution`
   through `chal_prop_no_mixed_3_p_not_dvd3`): complete absence of unit and mixed solutions,
   elimination of all even-even exponents `(2k, 2ℓ)` across all sign pairs, elimination of
   all equal odd exponents `(2r+1, 2r+1)` (`≥ 3`), `{2, 3}` rational-chord elliptic 2-isogeny
   classification, `γ₂^p - γ₁^p = 2` (`p ≥ 5` prime), and `{3, p}` with `3 ∤ β` (`p ≥ 5` prime).
2. **Three global classification theorems** (`chal_theorem1_no_high_exponent_gaussian_catalan`,
   `chal_theorem2_full_signed_gaussian_catalan`, `chal_corollary1_classical_gaussian_catalan`),
   explicitly parameterized by `CoverXGaussianSpec` and `FiniteGaussianSearchSpec`.
-/

namespace GaussianCatalanChallenge

/-- A Gaussian integer `re + im * i ∈ ℤ[i]`, where `i² + 1 = 0`. -/
structure GInt where
  re : Int
  im : Int
  deriving DecidableEq, Repr

namespace GInt

def ofInt (n : Int) : GInt := ⟨n, 0⟩

instance : OfNat GInt n := ⟨⟨Int.ofNat n, 0⟩⟩

/-- Imaginary unit `i` (`i² = -1`). -/
def iu : GInt := ⟨0, 1⟩

/-- Unique ramified prime `π₂ = 1 + i` above `2` (`2 = -i π₂²`, `N(π₂) = 2`). -/
def pi2 : GInt := ⟨1, 1⟩

def add (x y : GInt) : GInt := ⟨x.re + y.re, x.im + y.im⟩
def neg (x : GInt) : GInt := ⟨-x.re, -x.im⟩
def sub (x y : GInt) : GInt := ⟨x.re - y.re, x.im - y.im⟩
def mul (x y : GInt) : GInt :=
  ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re⟩

/-- Algebraic field norm `N_{ℚ(i)/ℚ}(a + bi) = a² + b²`. -/
def norm (x : GInt) : Int := x.re * x.re + x.im * x.im

def gpow (x : GInt) : Nat → GInt
  | 0 => 1
  | k + 1 => mul (gpow x k) x

instance : Add GInt := ⟨add⟩
instance : Neg GInt := ⟨neg⟩
instance : Sub GInt := ⟨sub⟩
instance : Mul GInt := ⟨mul⟩
instance : Pow GInt Nat := ⟨gpow⟩

def DvdG (a b : GInt) : Prop := ∃ c : GInt, b = a * c

infix:50 " ∣₉ " => DvdG

def IsUnitG (u : GInt) : Prop := ∃ v : GInt, u * v = 1

def IsCoprimeG (a b : GInt) : Prop := ∃ u v : GInt, u * a + v * b = 1

def PrimeG (p : GInt) : Prop :=
  p ≠ 0 ∧ ¬IsUnitG p ∧ ∀ a b : GInt, (p ∣₉ (a * b)) → (p ∣₉ a) ∨ (p ∣₉ b)

end GInt

open GInt

def IsNatPrime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

def IsSign (s : Int) : Prop := s = 1 ∨ s = -1

structure PrimitiveSumG (T1 T2 T3 : GInt) : Prop where
  nz1 : T1 ≠ 0
  nz2 : T2 ≠ 0
  nz3 : T3 ≠ 0
  cop12 : IsCoprimeG T1 T2
  cop23 : IsCoprimeG T2 T3
  cop13 : IsCoprimeG T1 T3
  sum_zero : T1 + T2 + T3 = 0

def Full3G (T : GInt) : Prop :=
  T ≠ 0 ∧ ∀ p : GInt, PrimeG p → (p ∣₉ T) → ((p ^ (3 : Nat)) ∣₉ T)

def Full4G (T : GInt) : Prop :=
  T ≠ 0 ∧ ∀ p : GInt, PrimeG p → (p ∣₉ T) → ((p ^ (4 : Nat)) ∣₉ T)

def Full4AwayPi2G (T : GInt) : Prop :=
  T ≠ 0 ∧ ∀ p : GInt, PrimeG p → ¬(p ∣₉ pi2) → (p ∣₉ T) → ((p ^ (4 : Nat)) ∣₉ T)

/-- Explicit hypothesis interface isolating Proposition 2.2 (Cover-X spectral height bounds over `ℚ(i)`). -/
structure CoverXGaussianSpec : Prop where
  bound_full4 :
    ∀ T1 T2 T3 : GInt,
      PrimitiveSumG T1 T2 T3 →
      Full4G T1 → Full4G T2 → Full4G T3 →
      IsUnitG T3 →
      norm T1 < (2 : Int) ^ (106 : Nat) ∧ norm T2 < (2 : Int) ^ (106 : Nat)
  bound_full4_away_pi2 :
    ∀ T1 T2 T3 : GInt,
      PrimitiveSumG T1 T2 T3 →
      Full4AwayPi2G T1 → Full4AwayPi2G T2 → Full4AwayPi2G T3 →
      IsUnitG T3 →
      norm T1 < (2 : Int) ^ (127 : Nat) ∧ norm T2 < (2 : Int) ^ (127 : Nat)
  bound_full3 :
    ∀ T1 T2 T3 : GInt,
      PrimitiveSumG T1 T2 T3 →
      Full3G T1 → Full4G T2 → Full4G T3 →
      IsUnitG T3 →
      norm T1 < (2 : Int) ^ (206 : Nat) ∧ norm T2 < (2 : Int) ^ (206 : Nat)

/-- Explicit mathematical specification of the four finite Gaussian lattice boxes (Proposition 4.1)
    discharged computationally in `GaussianCatalan/VerifiedCertificates.lean`, abstracted
    as an explicit parameter here so `Solution.lean` is verified without `Lean.ofReduceBool`. -/
structure FiniteGaussianSearchSpec : Prop where
  box_2_p_ge3 :
    ∀ (p k e : Nat) (τ γ2 : GInt),
      IsNatPrime p → 5 ≤ p → 1 ≤ k → e = k * p - 4 → 3 ≤ e →
      1 ≤ norm τ → γ2 ≠ 0 →
      (e = 3 → (norm ((1 : GInt) + (pi2 ^ e) * τ)) ^ p < (2 : Int) ^ (127 : Nat)) →
      (4 ≤ e → (norm ((1 : GInt) + (pi2 ^ e) * τ)) ^ p < (2 : Int) ^ (106 : Nat)) →
      ((1 : GInt) + (pi2 ^ e) * τ) ^ p - (pi2 ^ e) * (γ2 ^ p) ≠ 1
  box_2_5_k1 :
    ∀ (Y γ2 : GInt),
      2 ≤ norm Y → norm Y ≤ 44275338 →
      Y.re % 2 = 0 → Y.im % 2 = 1 → 1 ≤ Y.im →
      γ2 ≠ 0 →
      Y ^ (5 : Nat) + 1 ≠ -(pi2 * (γ2 ^ (5 : Nat)))
  box_3_p_dvd3 :
    ∀ (p k e : Nat) (γ1 γ2 : GInt),
      IsNatPrime p → 5 ≤ p → 1 ≤ k → e = k * p - 1 → e ≤ 21 →
      ¬(ofInt 3 ∣₉ γ1) → γ1 ≠ 0 → γ2 ≠ 0 →
      ((9 : Int) ^ e) * ((norm γ1) ^ p) ≤ 21645278821 * 21645278821 →
      let q := ((ofInt 3) ^ (e - 1)) * (γ1 ^ p)
      ofInt 3 * (q ^ (2 : Nat)) + ofInt 3 * q + 1 ≠ γ2 ^ p
  box_q_p_lt :
    ∀ (p q : Nat) (ε δ : Int) (α β : GInt),
      IsNatPrime p → IsNatPrime q → 5 ≤ p → p < q → q ≤ 103 →
      IsSign ε → IsSign δ →
      2 ≤ norm α → (norm α) ^ q < (2 : Int) ^ (106 : Nat) →
      0 ≤ α.re → 0 ≤ α.im → β ≠ 0 →
      ofInt ε * (α ^ q) + ofInt δ * (β ^ p) ≠ 1

/-- Exact `8` signed solutions to `ε α² + δ β³ = 1` in `ℤ[i] \ {0}`. -/
def IsSigned23Sol (ε δ : Int) (α β : GInt) : Prop :=
  ((ε = 1 ∧ (α = ofInt 3 ∨ α = ofInt (-3))) ∨
   (ε = -1 ∧ (α = ofInt 3 * iu ∨ α = ofInt (-3) * iu))) ∧
  β = ofInt (-2 * δ)

/-- Exact `16` signed solutions to `ε α² + δ β⁵ = 1` in `ℤ[i] \ {0}` from `2 = -i(1+i)²`. -/
def IsSigned25Sol (ε δ : Int) (α β : GInt) : Prop :=
  (ε = 1 ∧
   (((α = ⟨1, 2⟩ ∨ α = ⟨-1, -2⟩) ∧ β = ofInt δ * ⟨-1, 1⟩) ∨
    ((α = ⟨1, -2⟩ ∨ α = ⟨-1, 2⟩) ∧ β = ofInt δ * ⟨-1, -1⟩))) ∨
  (ε = -1 ∧
   (((α = ⟨2, -1⟩ ∨ α = ⟨-2, 1⟩) ∧ β = ofInt δ * ⟨-1, 1⟩) ∨
    ((α = ⟨2, 1⟩ ∨ α = ⟨-2, -1⟩) ∧ β = ofInt δ * ⟨-1, -1⟩)))

/-- Exact `48` signed solutions to `ε α^m + δ β^n = 1` in `ℤ[i] \ {0}` across all `m, n ≥ 2`. -/
def IsSignedGaussianCatalanSol (m n : Nat) (ε δ : Int) (α β : GInt) : Prop :=
  (m = 2 ∧ n = 3 ∧ IsSigned23Sol ε δ α β) ∨
  (m = 3 ∧ n = 2 ∧ IsSigned23Sol δ ε β α) ∨
  (m = 2 ∧ n = 5 ∧ IsSigned25Sol ε δ α β) ∨
  (m = 5 ∧ n = 2 ∧ IsSigned25Sol δ ε β α)

/-- Exact `12` classical solutions to `α^m - β^n = 1` in `ℤ[i] \ {0}` across all `m, n ≥ 2`. -/
def IsClassicalGaussianCatalanSol (m n : Nat) (α β : GInt) : Prop :=
  (m = 2 ∧ n = 3 ∧ (α = ⟨3, 0⟩ ∨ α = ⟨-3, 0⟩) ∧ β = ⟨2, 0⟩) ∨
  (m = 3 ∧ n = 2 ∧ α = ⟨-2, 0⟩ ∧ (β = ⟨0, 3⟩ ∨ β = ⟨0, -3⟩)) ∨
  (m = 2 ∧ n = 5 ∧
    (((α = ⟨1, 2⟩ ∨ α = ⟨-1, -2⟩) ∧ β = ⟨1, -1⟩) ∨
     ((α = ⟨1, -2⟩ ∨ α = ⟨-1, 2⟩) ∧ β = ⟨1, 1⟩))) ∨
  (m = 5 ∧ n = 2 ∧
    ((α = ⟨-1, 1⟩ ∧ (β = ⟨2, -1⟩ ∨ β = ⟨-2, 1⟩)) ∨
     (α = ⟨-1, -1⟩ ∧ (β = ⟨2, 1⟩ ∨ β = ⟨-2, -1⟩))))

/-- **Lemma 2.1 (Unconditional)**: Zero unit or mixed unit/non-unit solutions for all `m, n ≥ 2`. -/
theorem chal_lemma1_no_unit_or_mixed_solution {m n : Nat} {ε δ : Int} {α β : GInt}
    (hm : 2 ≤ m) (hn : 2 ≤ n) (hε : IsSign ε) (hδ : IsSign δ)
    (hα : α ≠ 0) (hβ : β ≠ 0)
    (heq : ofInt ε * (α ^ m) + ofInt δ * (β ^ n) = 1) :
    ¬IsUnitG α ∧ ¬IsUnitG β ∧ 2 ≤ norm α ∧ 2 ≤ norm β := by
  sorry

/-- **Proposition 3.1 (Unconditional)**: `ε α^(2k) + δ β^(2ℓ) ≠ 1` in `ℤ[i] \ {0}` for all `k, ℓ ≥ 1`. -/
theorem chal_thm_no_even_even_signed_catalan {k l : Nat} {ε δ : Int} {α β : GInt}
    (hk : 1 ≤ k) (hl : 1 ≤ l) (hε : IsSign ε) (hδ : IsSign δ)
    (hα : α ≠ 0) (hβ : β ≠ 0) :
    ofInt ε * (α ^ (2 * k)) + ofInt δ * (β ^ (2 * l)) ≠ 1 := by
  sorry

/-- **Proposition 3.2 (Unconditional)**: `ε α^(2r+1) + δ β^(2r+1) ≠ 1` in `ℤ[i] \ {0}` for all `r ≥ 1`. -/
theorem chal_thm_no_equal_odd_signed_catalan {r : Nat} {ε δ : Int} {α β : GInt}
    (hr : 1 ≤ r) (hε : IsSign ε) (hδ : IsSign δ)
    (hα : α ≠ 0) (hβ : β ≠ 0) :
    ofInt ε * (α ^ (2 * r + 1)) + ofInt δ * (β ^ (2 * r + 1)) ≠ 1 := by
  sorry

/-- **Proposition 3.3 (Unconditional)**: Complete classification of `ε α² + δ β³ = 1` in `ℤ[i] \ {0}`. -/
theorem chal_prop_signed_2_3_gaussian {ε δ : Int} {α β : GInt}
    (hε : IsSign ε) (hδ : IsSign δ) (hα : α ≠ 0) (hβ : β ≠ 0) :
    ofInt ε * (α ^ (2 : Nat)) + ofInt δ * (β ^ (3 : Nat)) = 1 ↔
      IsSigned23Sol ε δ α β := by
  sorry

/-- **Proposition 3.4(1) (Unconditional)**: For prime `p ≥ 5`, `γ₂^p - γ₁^p = 2 ↔ γ₁ = -1 ∧ γ₂ = 1`. -/
theorem chal_prop_same_odd_prime_diff_two {p : Nat} {γ1 γ2 : GInt}
    (hp : IsNatPrime p) (h5 : 5 ≤ p) (hγ1 : γ1 ≠ 0) (hγ2 : γ2 ≠ 0) :
    γ2 ^ p - γ1 ^ p = ofInt 2 ↔ (γ1 = -1 ∧ γ2 = 1) := by
  sorry

/-- **Proposition 3.4(2) (Unconditional)**: For prime `p ≥ 5`, `ε α³ + δ β^p ≠ 1` whenever `3 ∤ β`. -/
theorem chal_prop_no_mixed_3_p_not_dvd3 {p : Nat} {ε δ : Int} {α β : GInt}
    (hp : IsNatPrime p) (h5 : 5 ≤ p) (hε : IsSign ε) (hδ : IsSign δ)
    (hα : α ≠ 0) (hβ : β ≠ 0) (hnot3 : ¬(ofInt 3 ∣₉ β)) :
    ofInt ε * (α ^ (3 : Nat)) + ofInt δ * (β ^ p) ≠ 1 := by
  sorry

/-- **Theorem 1.1 (Conditional on `CoverXGaussianSpec` and `FiniteGaussianSearchSpec`)**:
    For ALL `m, n ≥ 3` and `ε, δ ∈ {+1, -1}`, `ε α^m + δ β^n ≠ 1` in `ℤ[i] \ {0}` (`0` solutions). -/
theorem chal_theorem1_no_high_exponent_gaussian_catalan
    (hATG : CoverXGaussianSpec) (hBox : FiniteGaussianSearchSpec)
    {m n : Nat} {ε δ : Int} {α β : GInt}
    (hm : 3 ≤ m) (hn : 3 ≤ n) (hε : IsSign ε) (hδ : IsSign δ)
    (hα : α ≠ 0) (hβ : β ≠ 0) :
    ofInt ε * (α ^ m) + ofInt δ * (β ^ n) ≠ 1 := by
  sorry

/-- **Theorem 1.2 (Conditional on `CoverXGaussianSpec` and `FiniteGaussianSearchSpec`)**:
    Complete classification (`48` signed solutions) of `ε α^m + δ β^n = 1` in `ℤ[i] \ {0}`
    for ALL `m, n ≥ 2` and ALL `ε, δ ∈ {+1, -1}`. -/
theorem chal_theorem2_full_signed_gaussian_catalan
    (hATG : CoverXGaussianSpec) (hBox : FiniteGaussianSearchSpec)
    {m n : Nat} {ε δ : Int} {α β : GInt}
    (hm : 2 ≤ m) (hn : 2 ≤ n) (hε : IsSign ε) (hδ : IsSign δ)
    (hα : α ≠ 0) (hβ : β ≠ 0) :
    ofInt ε * (α ^ m) + ofInt δ * (β ^ n) = 1 ↔
      IsSignedGaussianCatalanSol m n ε δ α β := by
  sorry

/-- **Corollary 1.3 (Conditional on `CoverXGaussianSpec` and `FiniteGaussianSearchSpec`)**:
    Complete classification (`12` solutions) of the classical Catalan equation `α^m - β^n = 1`
    in `ℤ[i] \ {0}` for ALL `m, n ≥ 2`. -/
theorem chal_corollary1_classical_gaussian_catalan
    (hATG : CoverXGaussianSpec) (hBox : FiniteGaussianSearchSpec)
    {m n : Nat} {α β : GInt}
    (hm : 2 ≤ m) (hn : 2 ≤ n) (hα : α ≠ 0) (hβ : β ≠ 0) :
    α ^ m - β ^ n = 1 ↔ IsClassicalGaussianCatalanSol m n α β := by
  sorry

end GaussianCatalanChallenge
