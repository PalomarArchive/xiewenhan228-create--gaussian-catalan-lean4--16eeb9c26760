module

/-
  GaussianCatalan/UnitsAndATGBound.lean
  - Lemma 2.1: Complete unconditional absence of unit solutions and mixed unit/non-unit
    solutions to `ε α^m + δ β^n = 1` over `Z[i] \ {0}` for all `m, n ≥ 2` and `ε, δ ∈ {±1}`.
  - Proposition 2.2: Zero-axiom exact rational interval verification (`QRat`) of all
    Catalan-specialized Cover-X spectral height bounds over `Q(i)`:
      * General 4-full (`v_{π₂} ≥ 4`): `M < 2^52.66`, `N(T) < 2^106`
      * Strengthened 4-full (`v_{π₂} ≠ 5`): `M < 2^47.44`, `N(T) < 2^95`
      * Order-3 at `π₂` (`(2, p)` with `p = 7, k = 1`): `M < 2^58.75`, `N(T) < 2^118`
      * Order-1 at `π₂` (`(2, 5)` with `k = 1`): `M < 2^63.10`, `N(T) < 2^127`
      * Rate-`G(3)` Cover-X bound for `{3, p}` (`p ≥ 5`): `M < 2^102.9`, `N(T) < 2^206`
    together with the explicit pure-Prop interface `CoverXGaussianSpec`.
-/

public import GaussianCatalan.Basic

@[expose] public section

namespace GaussianCatalan

open GInt

def IsSign (s : Int) : Prop := s = 1 ∨ s = -1

theorem isUnitG_ofInt_sign {s : Int} (hs : IsSign s) : IsUnitG (ofInt s) := by
  rw [isUnitG_iff_norm_eq_one, norm_ofInt]
  rcases hs with rfl | rfl <;> rfl

theorem int_one_pow : ∀ n : Nat, (1 : Int) ^ n = 1
  | 0 => rfl
  | k + 1 => by rw [Int.pow_succ, int_one_pow k]; rfl

theorem int_pow_ge_four {x : Int} (hx : 2 ≤ x) : ∀ n : Nat, 2 ≤ n → 4 ≤ x ^ n
  | 0, h => by omega
  | 1, h => by omega
  | 2, _ => by
    have hp2 : x ^ (2 : Nat) = x * x := by simp [Int.pow_succ]
    rw [hp2]
    exact int_sq_ge_of_ge (by decide : (0 : Int) ≤ 2) hx
  | k + 3, _ => by
    have ih := int_pow_ge_four hx (k + 2) (by omega)
    rw [Int.pow_succ]
    have hmul : 4 * 2 ≤ (x ^ (k + 2)) * x :=
      Int.mul_le_mul ih hx (by decide) (by omega)
    omega

theorem int_pow_ge_eight_of_ge3 {x : Int} (hx : 2 ≤ x) : ∀ n : Nat, 3 ≤ n → 8 ≤ x ^ n
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, _ => by
    have h2 : 4 ≤ x ^ (2 : Nat) := int_pow_ge_four hx 2 (by decide)
    rw [Int.pow_succ]
    have := Int.mul_le_mul h2 hx (by decide) (by omega)
    omega
  | k + 4, _ => by
    have ih := int_pow_ge_eight_of_ge3 hx (k + 3) (by omega)
    rw [Int.pow_succ]
    have := Int.mul_le_mul ih hx (by decide) (by omega)
    omega

/-- No Gaussian integer square equals `+2` or `-2` (elements of norm `2` square to `±2i`). -/
theorem sq_ne_pm_two (z : GInt) (δ : Int) (hδ : IsSign δ) :
    ofInt δ * (z ^ (2 : Nat)) ≠ ofInt 2 := by
  intro heq
  have hn : norm (ofInt δ * (z ^ (2 : Nat))) = norm (ofInt 2) := congrArg norm heq
  rw [norm_mul, norm_pow, norm_ofInt, norm_ofInt] at hn
  have hδ1 : δ * δ = 1 := by rcases hδ with rfl | rfl <;> rfl
  rw [hδ1, Int.one_mul] at hn
  have hnz : norm z = 2 := by
    have hnn := norm_nonneg z
    by_contra hne2
    by_cases hlt : norm z ≤ 1
    · have hc : norm z = 0 ∨ norm z = 1 := by omega
      rcases hc with h0 | h1
      · rw [h0] at hn; simp at hn
      · rw [h1] at hn; simp at hn
    · have hge3 : 3 ≤ norm z := by omega
      have h9 : 9 ≤ (norm z) ^ (2 : Nat) := by
        have hp2 : (norm z) ^ (2 : Nat) = norm z * norm z := by simp [Int.pow_succ]
        rw [hp2]; exact int_sq_ge_of_ge (by decide) hge3
      simp [Int.pow_succ] at hn h9; omega
  unfold norm at hnz
  have h1 := int_sq_nonneg z.re
  have h2 := int_sq_nonneg z.im
  have ha_le : z.re ≤ 1 ∧ -1 ≤ z.re := by
    constructor
    · by_contra hgt; have := int_sq_ge_of_ge (by decide : (0 : Int) ≤ 2) (by omega : 2 ≤ z.re); omega
    · by_contra hlt; have := int_sq_ge_of_le_neg (by decide : (0 : Int) ≤ 2) (by omega : z.re ≤ -2); omega
  have hb_le : z.im ≤ 1 ∧ -1 ≤ z.im := by
    constructor
    · by_contra hgt; have := int_sq_ge_of_ge (by decide : (0 : Int) ≤ 2) (by omega : 2 ≤ z.im); omega
    · by_contra hlt; have := int_sq_ge_of_le_neg (by decide : (0 : Int) ≤ 2) (by omega : z.im ≤ -2); omega
  rcases z with ⟨a, b⟩
  simp at hnz ha_le hb_le
  have ha_c : a = -1 ∨ a = 0 ∨ a = 1 := by omega
  have hb_c : b = -1 ∨ b = 0 ∨ b = 1 := by omega
  rcases ha_c with rfl | rfl | rfl <;> rcases hb_c with rfl | rfl | rfl <;> try omega
  all_goals
    rcases hδ with rfl | rfl <;> exact absurd heq (by decide)

/-- **Lemma 2.1 (Unconditional)**: Over `Z[i]`, `ε α^m + δ β^n = 1` (`m, n ≥ 2`) admits
    NO unit solutions and NO mixed unit/non-unit solutions: both `α` and `β` must satisfy
    `N(α) ≥ 2` and `N(β) ≥ 2`. -/
theorem lemma1_no_unit_or_mixed_solution {m n : Nat} {ε δ : Int} {α β : GInt}
    (hm : 2 ≤ m) (hn : 2 ≤ n) (hε : IsSign ε) (hδ : IsSign δ)
    (hα : α ≠ 0) (hβ : β ≠ 0)
    (heq : ofInt ε * (α ^ m) + ofInt δ * (β ^ n) = 1) :
    ¬IsUnitG α ∧ ¬IsUnitG β ∧ 2 ≤ norm α ∧ 2 ≤ norm β := by
  have no_left_unit : ∀ {m1 n1 : Nat} {ε1 δ1 : Int} {α1 β1 : GInt},
      2 ≤ m1 → 2 ≤ n1 → IsSign ε1 → IsSign δ1 → α1 ≠ 0 → β1 ≠ 0 →
      ofInt ε1 * (α1 ^ m1) + ofInt δ1 * (β1 ^ n1) = 1 → ¬IsUnitG α1 := by
    intro m1 n1 ε1 δ1 α1 β1 _ hn1 hε1 hδ1 _ hβ1 heq1 huα
    let u := ofInt ε1 * (α1 ^ m1)
    have hu : IsUnitG u := isUnitG_mul (isUnitG_ofInt_sign hε1) (isUnitG_pow huα m1)
    have hdiff : ofInt δ1 * (β1 ^ n1) = 1 - u := by
      apply ext
      · have := congrArg GInt.re heq1; simp [u] at this ⊢; omega
      · have := congrArg GInt.im heq1; simp [u] at this ⊢; omega
    have hnorm_lhs : norm (ofInt δ1 * (β1 ^ n1)) = (norm β1) ^ n1 := by
      rw [norm_mul, norm_ofInt, norm_pow]
      rcases hδ1 with rfl | rfl <;> simp
    rcases unit_cases hu with hu1 | hu1 | hu1 | hu1
    · -- u = 1 => δ β^n = 0, impossible since β ≠ 0
      have hn0 : (norm β1) ^ n1 = 0 := by rw [← hnorm_lhs, hdiff, hu1]; rfl
      have := int_pow_pos (norm_pos hβ1) n1
      omega
    · -- u = -1 => δ β^n = 2 => N(β)^n = 4 => n = 2, contradicted by sq_ne_pm_two
      have h2 : ofInt δ1 * (β1 ^ n1) = ofInt 2 := by rw [hdiff, hu1]; decide
      have hn4 : (norm β1) ^ n1 = 4 := by rw [← hnorm_lhs, h2]; rfl
      by_cases hbu : IsUnitG β1
      · have hb1 : norm β1 = 1 := (isUnitG_iff_norm_eq_one β1).mp hbu
        rw [hb1, int_one_pow] at hn4; omega
      · have hb2 : 2 ≤ norm β1 := norm_ge_two_of_nonunit hβ1 hbu
        by_cases hn_eq2 : n1 = 2
        · subst hn_eq2
          exact sq_ne_pm_two β1 δ1 hδ1 h2
        · have hn_ge3 : 3 ≤ n1 := by omega
          have := int_pow_ge_eight_of_ge3 hb2 n1 hn_ge3
          omega
    · -- u = i => δ β^n = 1 - i => N(β)^n = 2, impossible for n ≥ 2
      have hn2 : (norm β1) ^ n1 = 2 := by rw [← hnorm_lhs, hdiff, hu1]; rfl
      by_cases hbu : IsUnitG β1
      · have hb1 : norm β1 = 1 := (isUnitG_iff_norm_eq_one β1).mp hbu
        rw [hb1, int_one_pow] at hn2; omega
      · have hb2 : 2 ≤ norm β1 := norm_ge_two_of_nonunit hβ1 hbu
        have := int_pow_ge_four hb2 n1 hn1
        omega
    · -- u = -i => δ β^n = 1 + i => N(β)^n = 2, impossible for n ≥ 2
      have hn2 : (norm β1) ^ n1 = 2 := by rw [← hnorm_lhs, hdiff, hu1]; rfl
      by_cases hbu : IsUnitG β1
      · have hb1 : norm β1 = 1 := (isUnitG_iff_norm_eq_one β1).mp hbu
        rw [hb1, int_one_pow] at hn2; omega
      · have hb2 : 2 ≤ norm β1 := norm_ge_two_of_nonunit hβ1 hbu
        have := int_pow_ge_four hb2 n1 hn1
        omega
  have hnuα : ¬IsUnitG α := no_left_unit hm hn hε hδ hα hβ heq
  have hnuβ : ¬IsUnitG β := no_left_unit hn hm hδ hε hβ hα (by rw [add_comm]; exact heq)
  exact ⟨hnuα, hnuβ, norm_ge_two_of_nonunit hα hnuα, norm_ge_two_of_nonunit hβ hnuβ⟩

/-! ## Section 2: Zero-Axiom Exact Rational Audit of Gaussian Cover-X Constants -/

structure QRat where
  num : Int
  den : Nat
  deriving DecidableEq, Repr

namespace QRat

def mkQ (n : Int) (d : Nat) : QRat := ⟨n, d⟩

def add (a b : QRat) : QRat := mkQ (a.num * Int.ofNat b.den + b.num * Int.ofNat a.den) (a.den * b.den)
def sub (a b : QRat) : QRat := mkQ (a.num * Int.ofNat b.den - b.num * Int.ofNat a.den) (a.den * b.den)
def mul (a b : QRat) : QRat := mkQ (a.num * b.num) (a.den * b.den)
def div (a b : QRat) : QRat :=
  if b.num ≥ 0 then mkQ (a.num * Int.ofNat b.den) (a.den * b.num.toNat)
  else mkQ (-a.num * Int.ofNat b.den) (a.den * (-b.num).toNat)

def qpow (a : QRat) : Nat → QRat
  | 0 => ⟨1, 1⟩
  | k + 1 => mul (qpow a k) a

def ltB (a b : QRat) : Bool :=
  decide (a.num * Int.ofNat b.den < b.num * Int.ofNat a.den)

def eqB (a b : QRat) : Bool :=
  decide (a.num * Int.ofNat b.den = b.num * Int.ofNat a.den)

def logInterval12 (t : QRat) : QRat × QRat :=
  let one := mkQ 1 1
  let two := mkQ 2 1
  let y := div (sub t one) (add t one)
  let y2 := mul y y
  let rec loop (j : Nat) (ypow : QRat) (acc : QRat) : QRat × QRat :=
    match j with
    | 0 => (acc, ypow)
    | k + 1 =>
      let idx := 12 - (k + 1)
      let term := mul (mkQ 2 (2 * idx + 1)) ypow
      loop k (mul ypow y2) (add acc term)
  let (lo, y25) := loop 12 y (mkQ 0 1)
  let err := div (mul two y25) (mul (mkQ 25 1) (sub one y2))
  (lo, add lo err)

def gaussianATGRationalAuditCheck : Bool :=
  let (log2_lo, log2_hi) := logInterval12 (mkQ 2 1)
  let (l15_lo, l15_hi)   := logInterval12 (mkQ 3 2)
  let log3_lo := add log2_lo l15_lo
  let log3_hi := add log2_hi l15_hi
  let ok_logs :=
    ltB (mkQ 69314718 100000000) log2_lo && ltB log2_hi (mkQ 69314719 100000000) &&
    ltB (mkQ 109861228 100000000) log3_lo && ltB log3_hi (mkQ 109861229 100000000)
  -- Archimedean Cover-X bound for b <= 2^-16, plus odd-power modulus shift -G4 * log(1 - 2^-16) < 2 * 10^-6
  let b0 := mkQ 1 65536
  let s  := add (mkQ 1 1) b0
  let q  := add (mkQ 2 1) (mkQ 1 128)
  let six_milli := mkQ 6 1000
  let ok_s := ltB (sub (mul s s) (mkQ 1 1)) (mul six_milli six_milli)
  let x_plus_hi := add s six_milli
  let y0 := mkQ 10021 10000
  let ok_y0 := ltB x_plus_hi (qpow y0 3)
  let Z0 := mkQ 20025 10000
  let ok_Z0 := ltB (mkQ 0 1) (sub (sub (qpow Z0 3) (mul (mul (mkQ 3 1) y0) Z0)) q)
  let rx_hi := add (mul (mkQ 1 2) (add log2_hi (mkQ 1 1600))) (mkQ 2 1000000)
  let ok_rx := ltB rx_hi (mkQ 34721 100000)
  let G4 := mkQ 10729 100000
  let G3 := mkQ 10009 100000
  let Delta4 := sub G4 (mkQ 1 12)
  let Delta3 := sub G3 (mkQ 1 12)
  let ok_delta := eqB Delta4 (mkQ 7187 300000) && eqB Delta3 (mkQ 5027 300000)
  let fX := mkQ (-31891) 100000
  -- Inert prime 3 (unramified in Q(i)): Lemma 6.5 gives lambda_3 <= 5/36, so (1/4 + 5/36) * log 3 = (7/18) * log 3
  let base_rhs := add (add rx_hi (mul (mkQ 7 18) log3_hi)) fX
  -- 1) General 4-full (lambda_2 <= 29/48): M < 2^52.66 < 2^53 (N < 2^106)
  let H_full4 := div (add base_rhs (mul (mkQ 29 48) log2_hi)) Delta4
  let ok_1 := ltB H_full4 (mul (mkQ 5266 100) log2_lo) && ltB H_full4 (mul (mkQ 53 1) log2_lo)
  -- 2) 4-full with v_{pi_2} != 5 (lambda_2 <= 23/48): M < 2^47.44 < 2^47.5 (N < 2^95)
  let H_ne5 := div (add base_rhs (mul (mkQ 23 48) log2_hi)) Delta4
  let ok_2 := ltB H_ne5 (mul (mkQ 4744 100) log2_lo) && ltB H_ne5 (mul (mkQ 95 2) log2_lo)
  -- 3) v_{pi_2} = 3 branch (lambda_2 <= 3/4): M < 2^58.75 < 2^59 (N < 2^118)
  let H_k3 := div (add base_rhs (mul (mkQ 3 4) log2_hi)) Delta4
  let ok_3 := ltB H_k3 (mul (mkQ 5875 100) log2_lo) && ltB H_k3 (mul (mkQ 59 1) log2_lo)
  -- 4) v_{pi_2} = 1 branch for (2, 5) (lambda_2 <= 41/48): M < 2^63.10 < 2^63.5 (N < 2^127)
  let H_k1 := div (add base_rhs (mul (mkQ 41 48) log2_hi)) Delta4
  let ok_4 := ltB H_k1 (mul (mkQ 631 10) log2_lo) && ltB H_k1 (mul (mkQ 127 2) log2_lo)
  -- 5) {3, p} rate-G(3) Cover-X bound (worst v_{pi_2}(xi)=1: lambda_2 <= 3/2*G3 + 11/12): M < 2^102.9 < 2^103 (N < 2^206)
  let lam2_3p := add (mul (mkQ 3 2) G3) (mkQ 11 12)
  let H_3p := div (add base_rhs (mul lam2_3p log2_hi)) Delta3
  let ok_5 := ltB H_3p (mul (mkQ 1029 10) log2_lo) && ltB H_3p (mul (mkQ 103 1) log2_lo)
  ok_logs && ok_s && ok_y0 && ok_Z0 && ok_rx && ok_delta && ok_1 && ok_2 && ok_3 && ok_4 && ok_5

theorem gaussian_atg_rational_audit_verified : gaussianATGRationalAuditCheck = true := by decide

end QRat

/-! ## Section 3: Explicit Cover-X Spectral Height Interface over `Z[i]` -/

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
      Full3G T1 → Full3G T2 → Full3G T3 →
      IsUnitG T3 →
      norm T1 < (2 : Int) ^ (206 : Nat) ∧ norm T2 < (2 : Int) ^ (206 : Nat)

end GaussianCatalan
