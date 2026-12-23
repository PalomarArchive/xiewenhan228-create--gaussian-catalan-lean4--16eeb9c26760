module

/-
  GaussianCatalan/PrimeBranches.lean
  Unconditional & Height-Bounded Prime-Exponent Reductions over `Z[i] \ {0}`:
  1. `prop_same_odd_prime_diff_two` (100% Unconditional):
     For every prime `p ≥ 5` and nonzero `γ₁, γ₂ ∈ Z[i] \ {0}`,
     `γ₂^p - γ₁^p = 2 ↔ (γ₁ = -1 ∧ γ₂ = 1)`
     (simultaneously proving Lebesgue's 1850 equation `b² + 1 ≠ m^p` and eliminating
      the `π₂`-odd branch of `ε α² + δ β^p = 1` for all odd primes `p ≥ 5`).
  2. `no_mixed_3_p_not_dvd3` (100% Unconditional):
     For every prime `p ≥ 5`, `ε α³ + δ β^p = 1` has NO solutions in `Z[i] \ {0}`
     with `3 ∤ β`, proved via consecutive `p`-th power norm squeezing around `N(γ₁)^(2p)`.
  3. `reduce_mixed_3_p_dvd3`:
     Algebraic 3-adic reduction of the remaining `3 ∣ β` branch of `ε α³ + δ β^p = 1`
     under `CoverXGaussianSpec.bound_full3` (`N(ξ)³ < 2^206`) to the 12-pair finite
     box `(p, k)` with `k * p ≤ 22` (`7,880` candidate points total).
-/

public import GaussianCatalan.EllipticIsogeny

@[expose] public section

namespace GaussianCatalan

open GInt IntUFD

/-! ## Section 1: Power-Gap Lower Bound `(n2^p - n1^p)² > 8 (n2^p + n1^p)` (`p ≥ 5`) -/

theorem pow_diff_ge_five_base {n1 n2 : Int} (hn1 : 1 ≤ n1) (hlt : n1 < n2) :
    ∀ p : Nat, 5 ≤ p → 5 * (n1 ^ (p - 1)) + 26 ≤ n2 ^ p - n1 ^ p
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, h => by omega
  | 4, h => by omega
  | 5, _ => by
    change 5 * (n1 ^ (4 : Nat)) + 26 ≤ n2 ^ (5 : Nat) - n1 ^ (5 : Nat)
    have hle : n1 + 1 ≤ n2 := by omega
    have hp5 : (n1 + 1) ^ (5 : Nat) ≤ n2 ^ (5 : Nat) :=
      int_pow_ge_of_ge (by omega) hle 5
    have hexp : (n1 + 1) ^ (5 : Nat) - n1 ^ (5 : Nat) - (5 * (n1 ^ (4 : Nat)) + 26) =
        10 * (n1 ^ (3 : Nat)) + 10 * (n1 ^ (2 : Nat)) + 5 * n1 - 25 := by
      simp [Int.pow_succ]; grind
    have h3 : 1 ≤ n1 ^ (3 : Nat) := int_pow_ge_one hn1 3
    have h2 : 1 ≤ n1 ^ (2 : Nat) := int_pow_ge_one hn1 2
    omega
  | k + 6, _ => by
    have ih := pow_diff_ge_five_base hn1 hlt (k + 5) (by omega)
    have hsub_ih : (k + 5) - 1 = k + 4 := by omega
    rw [hsub_ih] at ih
    have hdecomp : n2 ^ (k + 6) - n1 ^ (k + 6) =
        n2 * (n2 ^ (k + 5) - n1 ^ (k + 5)) + (n2 - n1) * (n1 ^ (k + 5)) := by
      rw [Int.pow_succ n2 (k + 5), Int.pow_succ n1 (k + 5)]; grind
    have hle : n1 + 1 ≤ n2 := by omega
    have h1 : 1 ≤ n1 ^ (k + 4) := int_pow_ge_one hn1 (k + 4)
    have h2 : 1 ≤ n1 ^ (k + 5) := int_pow_ge_one hn1 (k + 5)
    have hmul : (n1 + 1) * (5 * (n1 ^ (k + 4)) + 26) ≤ n2 * (n2 ^ (k + 5) - n1 ^ (k + 5)) :=
      Int.mul_le_mul hle ih (by omega) (by omega)
    have hexp : (n1 + 1) * (5 * (n1 ^ (k + 4)) + 26) =
        5 * (n1 ^ (k + 5)) + 5 * (n1 ^ (k + 4)) + 26 * n1 + 26 := by
      rw [Int.pow_succ n1 (k + 4)]; grind
    have hrem_nn : 0 ≤ (n2 - n1) * (n1 ^ (k + 5)) :=
      Int.mul_nonneg (by omega) (by omega)
    have hsub_idx : (k + 6) - 1 = k + 5 := by omega
    rw [hsub_idx, hdecomp]
    omega

theorem pow_gap_gt_eight_sum {n1 n2 : Int} {p : Nat}
    (hn1 : 1 ≤ n1) (hlt : n1 < n2) (hp : 5 ≤ p) :
    8 * (n2 ^ p + n1 ^ p) < (n2 ^ p - n1 ^ p) * (n2 ^ p - n1 ^ p) := by
  let D := n2 ^ p - n1 ^ p
  let M := n1 ^ (p - 1)
  change 8 * (n2 ^ p + n1 ^ p) < D * D
  have hD_ge : 5 * M + 26 ≤ D := pow_diff_ge_five_base hn1 hlt p hp
  have hM_ge1 : 1 ≤ M := int_pow_ge_one hn1 (p - 1)
  have h2p : M * M = (n1 ^ p) * (n1 ^ (p - 2)) := by
    dsimp [M]
    rw [← int_pow_add, ← int_pow_add]
    have hexp : (p - 1) + (p - 1) = p + (p - 2) := by omega
    rw [hexp]
  have hp2_ge1 : 1 ≤ n1 ^ (p - 2) := int_pow_ge_one hn1 (p - 2)
  have hnp_ge1 : 1 ≤ n1 ^ p := int_pow_ge_one hn1 p
  have hMM_ge : n1 ^ p ≤ M * M := by
    rw [h2p]
    have hmul1 := Int.mul_le_mul_of_nonneg_left hp2_ge1 (by omega : 0 ≤ n1 ^ p)
    rw [Int.mul_one] at hmul1
    exact hmul1
  have hD_prod : (5 * M + 26) * (5 * M + 18) ≤ D * (D - 8) :=
    Int.mul_le_mul hD_ge (by omega) (by omega) (by omega)
  have hexp_prod : (5 * M + 26) * (5 * M + 18) = 25 * (M * M) + 220 * M + 468 := by grind
  have hident : D * D - 8 * (n2 ^ p + n1 ^ p) = D * (D - 8) - 16 * (n1 ^ p) := by
    dsimp [D]; grind
  omega

theorem prime_ge_five_odd {p : Nat} (hp : IsNatPrime p) (h5 : 5 ≤ p) :
    p % 2 = 1 := by
  by_contra heven
  have h2 : 2 ∣ p := ⟨p / 2, by omega⟩
  rcases hp.2 2 h2 with h | h <;> omega

/-! ## Section 2: Binomial Identities in `GInt` & Unconditional `γ₂^p - γ₁^p = 2` -/

def binom : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | n + 1, k + 1 => binom n k + binom n (k + 1)

@[simp] theorem binom_zero_right : ∀ n : Nat, binom n 0 = 1
  | 0 => rfl
  | _ + 1 => rfl

theorem binom_gt : ∀ n k : Nat, n < k → binom n k = 0
  | 0, 0, h => by omega
  | 0, _ + 1, _ => rfl
  | n + 1, 0, h => by omega
  | n + 1, k + 1, h => by
    simp [binom, binom_gt n k (by omega), binom_gt n (k + 1) (by omega)]

theorem binom_self : ∀ n : Nat, binom n n = 1
  | 0 => rfl
  | n + 1 => by simp [binom, binom_self n, binom_gt n (n + 1) (by omega)]

theorem binom_one_right : ∀ n : Nat, binom n 1 = n
  | 0 => rfl
  | n + 1 => by simp [binom, binom_one_right n]; omega

theorem succ_mul_binom : ∀ n k : Nat, (k + 1) * binom (n + 1) (k + 1) = (n + 1) * binom n k
  | 0, 0 => rfl
  | 0, _ + 1 => by simp [binom]
  | n + 1, 0 => by simp [binom, binom_one_right]; omega
  | n + 1, k + 1 => by
    have ih1 := succ_mul_binom n k
    have ih2 := succ_mul_binom n (k + 1)
    change (k + 2) * (binom (n + 1) (k + 1) + binom (n + 1) (k + 2)) =
        (n + 2) * (binom n k + binom n (k + 1))
    have h1 : (k + 2) * binom (n + 1) (k + 1) =
        (k + 1) * binom (n + 1) (k + 1) + binom (n + 1) (k + 1) := by grind
    rw [Nat.left_distrib, h1, ih1, ih2]
    change (n + 1) * binom n k + (binom n k + binom n (k + 1)) + (n + 1) * binom n (k + 1) =
        (n + 2) * (binom n k + binom n (k + 1))
    grind

theorem binom_even_pair_identity {p k : Nat} (hp : 2 ≤ p) (hk : 1 ≤ k) :
    k * (2 * k - 1) * binom p (2 * k) = binom p 2 * binom (p - 2) (2 * k - 2) := by
  obtain ⟨p2, rfl⟩ : ∃ p2, p = p2 + 2 := ⟨p - 2, by omega⟩
  obtain ⟨k1, rfl⟩ : ∃ k1, k = k1 + 1 := ⟨k - 1, by omega⟩
  have h1 := succ_mul_binom (p2 + 1) (2 * k1 + 1)
  have h2 := succ_mul_binom p2 (2 * k1)
  have hb2 := succ_mul_binom (p2 + 1) 1
  rw [binom_one_right (p2 + 1)] at hb2
  have hsub1 : 2 * (k1 + 1) - 1 = 2 * k1 + 1 := by omega
  have hsub2 : (p2 + 2) - 2 = p2 := by omega
  have hsub3 : 2 * (k1 + 1) - 2 = 2 * k1 := by omega
  have hsub4 : 2 * (k1 + 1) = 2 * k1 + 2 := by omega
  rw [hsub1, hsub2, hsub3, hsub4]
  have h2mul : 2 * ((k1 + 1) * (2 * k1 + 1) * binom (p2 + 2) (2 * k1 + 2)) =
      2 * (binom (p2 + 2) 2 * binom p2 (2 * k1)) := by
    have lhs_rw : 2 * ((k1 + 1) * (2 * k1 + 1) * binom (p2 + 2) (2 * k1 + 2)) =
        (2 * k1 + 1) * ((2 * k1 + 2) * binom (p2 + 2) (2 * k1 + 2)) := by grind
    rw [lhs_rw, h1]
    have mid_rw : (2 * k1 + 1) * ((p2 + 2) * binom (p2 + 1) (2 * k1 + 1)) =
        (p2 + 2) * ((2 * k1 + 1) * binom (p2 + 1) (2 * k1 + 1)) := by grind
    rw [mid_rw, h2]
    have rhs_rw : (p2 + 2) * ((p2 + 1) * binom p2 (2 * k1)) =
        ((p2 + 2) * (p2 + 1)) * binom p2 (2 * k1) := by grind
    rw [rhs_rw, ← hb2]; grind
  omega

def sumG : Nat → (Nat → GInt) → GInt
  | 0, _ => 0
  | n + 1, f => sumG n f + f n

@[simp] theorem sumG_zero (f : Nat → GInt) : sumG 0 f = 0 := rfl
@[simp] theorem sumG_succ (n : Nat) (f : Nat → GInt) : sumG (n + 1) f = sumG n f + f n := rfl

theorem sumG_add (n : Nat) (f g : Nat → GInt) :
    sumG n (fun j => f j + g j) = sumG n f + sumG n g := by
  induction n with
  | zero => simp [add_zero]
  | succ k ih => simp [ih]; apply ext <;> simp <;> omega

theorem sumG_mul_right (n : Nat) (f : Nat → GInt) (c : GInt) :
    (sumG n f) * c = sumG n (fun j => f j * c) := by
  induction n with
  | zero => simp [zero_mul]
  | succ k ih => rw [sumG_succ, right_distrib, ih, sumG_succ]

theorem sumG_shift_one (n : Nat) (f : Nat → GInt) :
    sumG (n + 1) f = f 0 + sumG n (fun j => f (j + 1)) := by
  induction n with
  | zero => simp [zero_add, add_zero]
  | succ k ih => rw [sumG_succ (k + 1) f, ih, sumG_succ k, add_assoc]

theorem sumG_congr {n : Nat} {f g : Nat → GInt}
    (h : ∀ j : Nat, j < n → f j = g j) : sumG n f = sumG n g := by
  induction n with
  | zero => rfl
  | succ k ih => rw [sumG_succ, sumG_succ, ih (fun j hj => h j (by omega)), h k (by omega)]

theorem gint_binomial (x y : GInt) :
    ∀ n : Nat, (x + y) ^ n =
      sumG (n + 1) (fun j => ofInt (Int.ofNat (binom n j)) * (x ^ (n - j)) * (y ^ j))
  | 0 => by change (1 : GInt) = 0 + ofInt 1 * 1 * 1; decide
  | n + 1 => by
    rw [pow_succ, gint_binomial x y n, left_distrib, sumG_mul_right, sumG_mul_right]
    have hlhs1 := sumG_shift_one n (fun j => ofInt (Int.ofNat (binom n j)) * (x ^ (n - j)) * (y ^ j) * x)
    have hlhs2 := sumG_succ n (fun j => ofInt (Int.ofNat (binom n j)) * (x ^ (n - j)) * (y ^ j) * y)
    have hrhs1 := sumG_succ (n + 1) (fun j => ofInt (Int.ofNat (binom (n + 1) j)) * (x ^ ((n + 1) - j)) * (y ^ j))
    have hrhs2 := sumG_shift_one n (fun j => ofInt (Int.ofNat (binom (n + 1) j)) * (x ^ ((n + 1) - j)) * (y ^ j))
    rw [hlhs1, hlhs2, hrhs1, hrhs2]
    have h0 : ofInt (Int.ofNat (binom n 0)) * (x ^ (n - 0)) * (y ^ 0) * x =
        ofInt (Int.ofNat (binom (n + 1) 0)) * (x ^ ((n + 1) - 0)) * (y ^ 0) := by
      rw [binom_zero_right, binom_zero_right, Nat.sub_zero, Nat.sub_zero,
          pow_zero, mul_one, mul_one, pow_succ]
      exact mul_assoc _ _ _
    have hlast : ofInt (Int.ofNat (binom n n)) * (x ^ (n - n)) * (y ^ n) * y =
        ofInt (Int.ofNat (binom (n + 1) (n + 1))) * (x ^ ((n + 1) - (n + 1))) * (y ^ (n + 1)) := by
      rw [binom_self n, binom_self (n + 1), Nat.sub_self, Nat.sub_self, pow_zero, pow_succ y n]
      exact mul_assoc _ _ _
    have hmid :
        sumG n (fun j => ofInt (Int.ofNat (binom n (j + 1))) * (x ^ (n - (j + 1))) * (y ^ (j + 1)) * x) +
        sumG n (fun j => ofInt (Int.ofNat (binom n j)) * (x ^ (n - j)) * (y ^ j) * y) =
        sumG n (fun j =>
          ofInt (Int.ofNat (binom (n + 1) (j + 1))) * (x ^ ((n + 1) - (j + 1))) * (y ^ (j + 1))) := by
      rw [← sumG_add]
      apply sumG_congr
      intro j hj
      have hsub : n - j = (n - (j + 1)) + 1 := by omega
      have hsub2 : (n + 1) - (j + 1) = n - j := by omega
      rw [hsub2, hsub, pow_succ x (n - (j + 1)), pow_succ y j]
      change ofInt (Int.ofNat (binom n (j + 1))) * (x ^ (n - (j + 1))) * ((y ^ j) * y) * x +
          ofInt (Int.ofNat (binom n j)) * ((x ^ (n - (j + 1))) * x) * (y ^ j) * y =
          ofInt (Int.ofNat (binom n j + binom n (j + 1))) * ((x ^ (n - (j + 1))) * x) * ((y ^ j) * y)
      apply ext <;> simp <;> grind
    rw [h0, hlast, ← hmid]
    apply ext <;> simp <;> omega

theorem int_dvd_sumG_re {d : Int} (n : Nat) (f : Nat → GInt)
    (h : ∀ j : Nat, j < n → d ∣ (f j).re) : d ∣ (sumG n f).re := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    simp
    rcases ih (fun j hj => h j (by omega)) with ⟨a, ha⟩
    rcases h k (by omega) with ⟨b, hb⟩
    exact ⟨a + b, by rw [ha, hb]; grind⟩

private theorem extract_pow2_nat : ∀ n : Nat, 1 ≤ n →
    ∃ (w q : Nat), n = (2 ^ w) * q ∧ q % 2 = 1 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn1
    by_cases hodd : n % 2 = 1
    · exact ⟨0, n, by simp, hodd⟩
    · obtain ⟨w, q, hq_eq, hq_odd⟩ := ih (n / 2) (by omega) (by omega)
      refine ⟨w + 1, q, ?_, hq_odd⟩
      have hn_div : n = 2 * (n / 2) := by omega
      rw [hn_div, hq_eq, Nat.pow_succ]; grind

private theorem pow2_le_lt_pow4 : ∀ k : Nat, 2 ≤ k → k < 2 ^ (2 * k - 2)
  | 0, h => by omega
  | 1, h => by omega
  | 2, _ => by decide
  | k + 3, _ => by
    have ih := pow2_le_lt_pow4 (k + 2) (by omega)
    have hexp : 2 * (k + 3) - 2 = (2 * (k + 2) - 2) + 2 := by omega
    rw [hexp, Nat.pow_add 2 (2 * (k + 2) - 2) 2]
    have h4 : 2 ^ 2 = 4 := rfl
    rw [h4]; omega

private theorem int_ofNat_mul (a b : Nat) :
    Int.ofNat (a * b) = Int.ofNat a * Int.ofNat b := rfl

private theorem int_ofNat_pow (a : Nat) : ∀ k : Nat,
    Int.ofNat (a ^ k) = (Int.ofNat a) ^ k
  | 0 => rfl
  | k + 1 => by rw [Nat.pow_succ, int_ofNat_mul, Int.pow_succ, int_ofNat_pow a k]

private theorem pow_neg4_sq_split (m : Int) : ∀ j : Nat,
    ((-4 * m * m) : Int) ^ (j + 1) =
      Int.ofNat (2 ^ (2 * j + 2)) * ((-(m * m)) ^ (j + 1))
  | 0 => by
    have : (2 : Nat) ^ (2 : Nat) = 4 := rfl
    simp [Int.pow_succ, this]; grind
  | j' + 1 => by
    have hexp : 2 * (j' + 1) + 2 = (2 * j' + 2) + 2 := by omega
    rw [Int.pow_succ _ (j' + 1), pow_neg4_sq_split m j', hexp,
        Nat.pow_add 2 (2 * j' + 2) 2, Int.pow_succ _ (j' + 1)]
    have h22 : Int.ofNat ((2 ^ (2 * j' + 2)) * (2 ^ (2 : Nat))) =
        Int.ofNat (2 ^ (2 * j' + 2)) * 4 := by rw [int_ofNat_mul]; rfl
    rw [h22]; grind

private theorem re_dvd_odd_pow_re (z : GInt) : ∀ r : Nat, z.re ∣ (z ^ (2 * r + 1)).re
  | 0 => by rw [show 2 * 0 + 1 = 1 from rfl, pow_one]; exact ⟨1, by omega⟩
  | r + 1 => by
    have hstep : 2 * (r + 1) + 1 = (2 * r + 1) + 2 := by omega
    rw [hstep, pow_add, pow_two]
    rcases re_dvd_odd_pow_re z r with ⟨q, hq⟩
    refine ⟨q * (z.re * z.re - z.im * z.im) - 2 * (z ^ (2 * r + 1)).im * z.im, ?_⟩
    generalize z ^ (2 * r + 1) = w at hq ⊢
    simp; rw [hq]; grind

private theorem neg_one_plus_two_m_odd_pow_re_mod4 (m : Int) :
    ∀ r : Nat, (((⟨-1, 2 * m⟩ : GInt) ^ (2 * r + 1)).re) % 4 = 3
  | 0 => by rw [show 2 * 0 + 1 = 1 from rfl, pow_one]; simp
  | r + 1 => by
    let z : GInt := ⟨-1, 2 * m⟩
    change ((z ^ (2 * (r + 1) + 1)).re) % 4 = 3
    have ih : ((z ^ (2 * r + 1)).re) % 4 = 3 := neg_one_plus_two_m_odd_pow_re_mod4 m r
    have hstep : 2 * (r + 1) + 1 = (2 * r + 1) + 2 := by omega
    rw [hstep, pow_add, pow_two]
    let w := z ^ (2 * r + 1)
    have hre_mod : ((w * (z * z)).re) = w.re + 4 * (-w.re * (m * m) + w.im * m) := by
      change (w * (⟨-1, 2 * m⟩ * ⟨-1, 2 * m⟩)).re = _
      simp; grind
    change ((w * (z * z)).re) % 4 = 3
    rw [hre_mod, Int.add_mul_emod_self_left]
    exact ih

/-- **Unconditional Equal-Prime Difference-Two Theorem**:
    For every prime `p ≥ 5` and nonzero `γ₁, γ₂ ∈ Z[i] \ {0}`,
    `γ₂^p - γ₁^p = 2 ↔ (γ₁ = -1 ∧ γ₂ = 1)`. -/
theorem prop_same_odd_prime_diff_two {p : Nat} {γ1 γ2 : GInt}
    (hp : IsNatPrime p) (h5 : 5 ≤ p) (hγ1 : γ1 ≠ 0) (hγ2 : γ2 ≠ 0) :
    γ2 ^ p - γ1 ^ p = ofInt 2 ↔ (γ1 = -1 ∧ γ2 = 1) := by
  have hp_odd : p % 2 = 1 := prime_ge_five_odd hp h5
  constructor
  · intro heq
    -- 1) Show π₂ ∤ γ₂
    have hnd_pi2 : ¬(pi2 ∣₉ γ2) := by
      intro hpi2
      have hpi3_pow : ∀ {x : GInt}, (pi2 ∣₉ x) → ((pi2 ^ (3 : Nat)) ∣₉ (x ^ p)) := by
        rintro x ⟨c, rfl⟩
        rw [mul_pow]
        obtain ⟨d, hd⟩ : ∃ d, p = 3 + d := ⟨p - 3, by omega⟩
        rw [hd, pow_add]
        exact ⟨(pi2 ^ d) * (c ^ p), by apply ext <;> simp <;> grind⟩
      have h3_g2 : (pi2 ^ (3 : Nat)) ∣₉ (γ2 ^ p) := hpi3_pow hpi2
      have hpi_g2p : pi2 ∣₉ (γ2 ^ p) :=
        dvdG_trans ⟨pi2 ^ (2 : Nat), by decide⟩ h3_g2
      have hpi_two : pi2 ∣₉ ofInt 2 := by rw [pi2_dvd_iff]; decide
      have hγ1p_eq : γ1 ^ p = γ2 ^ p - ofInt 2 := by
        apply ext
        · have := congrArg GInt.re heq; simp at this ⊢; omega
        · have := congrArg GInt.im heq; simp at this ⊢; omega
      have hpi_g1 : pi2 ∣₉ γ1 :=
        primeG_dvd_pow primeG_pi2 p (by rw [hγ1p_eq]; exact dvdG_sub hpi_g2p hpi_two)
      have h3_g1 : (pi2 ^ (3 : Nat)) ∣₉ (γ1 ^ p) := hpi3_pow hpi_g1
      have h3_two : (pi2 ^ (3 : Nat)) ∣₉ ofInt 2 := by
        rw [← heq]; exact dvdG_sub h3_g2 h3_g1
      rcases norm_dvd_of_dvdG h3_two with ⟨q, hq⟩
      have hn3 : norm (pi2 ^ (3 : Nat)) = 8 := by decide
      have hn2 : norm (ofInt 2) = 4 := by decide
      rw [hn3, hn2] at hq; omega
    -- 2) Equal norms via Cauchy-Schwarz + pow_gap_gt_eight_sum
    have hn_eq : norm γ1 = norm γ2 := by
      have htri := norm_diff_sq_le (γ2 ^ p) (γ1 ^ p)
      rw [heq, norm_ofInt, norm_pow, norm_pow] at htri
      have hn1_pos : 1 ≤ norm γ1 := norm_pos hγ1
      have hn2_pos : 1 ≤ norm γ2 := norm_pos hγ2
      have hsum_pos : 0 ≤ 2 * ((norm γ2) ^ p) + 2 * ((norm γ1) ^ p) := by
        have := int_pow_pos (by omega : 0 < norm γ2) p
        have := int_pow_pos (by omega : 0 < norm γ1) p
        omega
      have htri8 : ((norm γ2) ^ p - (norm γ1) ^ p) * ((norm γ2) ^ p - (norm γ1) ^ p) ≤
          8 * ((norm γ2) ^ p + (norm γ1) ^ p) := by omega
      by_contra hne
      by_cases hlt : norm γ1 < norm γ2
      · have := pow_gap_gt_eight_sum hn1_pos hlt h5; omega
      · have hgt := pow_gap_gt_eight_sum hn2_pos (by omega : norm γ2 < norm γ1) h5
        have hs1 : ((norm γ1) ^ p - (norm γ2) ^ p) * ((norm γ1) ^ p - (norm γ2) ^ p) =
            ((norm γ2) ^ p - (norm γ1) ^ p) * ((norm γ2) ^ p - (norm γ1) ^ p) := by grind
        omega
    -- 3) Chord perpendicular bisector: γ₁ = -conj γ₂ and (γ₂^p).re = 1
    have hγ2p : γ2 ^ p = γ1 ^ p + ofInt 2 := by
      apply ext
      · have := congrArg GInt.re heq; simp at this ⊢; omega
      · have := congrArg GInt.im heq; simp at this ⊢; omega
    have hnorm_p : (γ2 ^ p) * conj (γ2 ^ p) = (γ1 ^ p) * conj (γ1 ^ p) := by
      rw [mul_conj, mul_conj, norm_pow, norm_pow, hn_eq]
    have hlin : ofInt 2 * (γ1 ^ p + conj (γ1 ^ p) + ofInt 2) = 0 := by
      have hsub := hnorm_p
      rw [hγ2p, conj_add, conj_ofInt] at hsub
      apply ext
      · have := congrArg GInt.re hsub; simp at this ⊢; grind
      · have := congrArg GInt.im hsub; simp at this ⊢; grind
    rcases mul_eq_zero hlin with hbad | hsum0
    · exact absurd hbad (by decide)
    · have hγ2p_conj : γ2 ^ p = (-conj γ1) ^ p := by
        obtain ⟨m, hm⟩ : ∃ m, p = 2 * m + 1 := ⟨p / 2, by omega⟩
        rw [hm, neg_pow_odd (conj γ1) m, ← hm, ← conj_pow, hγ2p]
        apply ext
        · have := congrArg GInt.re hsum0; simp at this ⊢; try omega
        · have := congrArg GInt.im hsum0; simp at this ⊢; try omega
      have hγ2_eq : γ2 = -conj γ1 := pow_inj_odd hp_odd hγ2p_conj
      have hγ1_eq : γ1 = -conj γ2 := by
        have : conj γ2 = -γ1 := by rw [hγ2_eq, conj_neg, conj_conj]
        apply ext
        · have := congrArg GInt.re this; simp at this ⊢; omega
        · have := congrArg GInt.im this; simp at this ⊢; omega
      have htrace : γ2 ^ p + (conj γ2) ^ p = ofInt 2 := by
        obtain ⟨m, hm⟩ : ∃ m, p = 2 * m + 1 := ⟨p / 2, by omega⟩
        have hγ1p : γ1 ^ p = -((conj γ2) ^ p) := by
          rw [hγ1_eq, hm, neg_pow_odd (conj γ2) m, ← hm]
        rw [hγ1p] at heq
        apply ext
        · have := congrArg GInt.re heq; simp at this ⊢; omega
        · have := congrArg GInt.im heq; simp at this ⊢; omega
      have hre_pow1 : (γ2 ^ p).re = 1 := by
        have hre := congrArg GInt.re htrace
        rw [← conj_pow] at hre; simp at hre; omega
      -- 4) γ₂.re ∣ (γ₂^p).re = 1 ⇒ γ₂.re ∈ {+1, -1}
      have hre_dvd1 : γ2.re ∣ 1 := by
        obtain ⟨r, hr⟩ : ∃ r, p = 2 * r + 1 := ⟨p / 2, by omega⟩
        have hd := re_dvd_odd_pow_re γ2 r
        rwa [← hr, hre_pow1] at hd
      have hre_pm1 : γ2.re = 1 ∨ γ2.re = -1 := by
        rcases hre_dvd1 with ⟨q, hq⟩
        have hq0 : q ≠ 0 := fun h0 => by rw [h0] at hq; omega
        have hq2 : 1 ≤ q * q := by
          by_cases hqp : 1 ≤ q
          · exact int_sq_ge_of_ge (by decide) hqp
          · exact int_sq_ge_of_le_neg (a := 1) (by decide) (by omega)
        have hle1 : γ2.re * γ2.re ≤ 1 := by
          have hqq : (γ2.re * q) * (γ2.re * q) = 1 := by rw [← hq]; rfl
          have := Int.mul_le_mul_of_nonneg_left hq2 (int_sq_nonneg γ2.re)
          have hrew : (γ2.re * γ2.re) * (q * q) = (γ2.re * q) * (γ2.re * q) := by grind
          omega
        by_cases hge2 : 2 ≤ γ2.re
        · have := int_sq_ge_of_ge (by decide : (0 : Int) ≤ 2) hge2; omega
        · by_cases hlem2 : γ2.re ≤ -2
          · have := int_sq_ge_of_le_neg (a := 2) (by decide) hlem2; omega
          · have hc : γ2.re = -1 ∨ γ2.re = 0 ∨ γ2.re = 1 := by omega
            rcases hc with h | h | h
            · exact .inr h
            · rw [h] at hq; omega
            · exact .inl h
      -- 5) π₂ ∤ γ₂ ⇒ γ₂.im = 2 * m
      rw [pi2_dvd_iff] at hnd_pi2
      have him_even : γ2.im % 2 = 0 := by rcases hre_pm1 with h | h <;> omega
      let m : Int := γ2.im / 2
      have him_2m : γ2.im = 2 * m := by dsimp [m]; omega
      rcases hre_pm1 with hre1 | hrem1
      · -- γ₂ = 1 + 2m i
        by_cases hm0 : m = 0
        · have hγ2_1 : γ2 = 1 := ext hre1 (by rw [him_2m, hm0]; rfl)
          exact ⟨by rw [hγ1_eq, hγ2_1]; decide, hγ2_1⟩
        · exfalso
          let z : GInt := ofInt (2 * m) * iu
          have hγ2_form : γ2 = 1 + z := by apply ext <;> simp [z, iu, hre1, him_2m]
          have hconj_form : conj γ2 = 1 + (-z) := by
            rw [hγ2_form]; apply ext <;> simp [z, iu]
          have hz_sq : z ^ (2 : Nat) = ofInt (-4 * m * m) := by
            rw [pow_two]; apply ext <;> simp [z, iu] <;> grind
          have hz_even : ∀ k : Nat, z ^ (2 * k) + (-z) ^ (2 * k) =
              ofInt (2 * ((-4 * m * m) ^ k)) := by
            intro k
            rw [neg_pow_even z k, pow_mul z 2 k, hz_sq, ← ofInt_pow]
            apply ext <;> simp <;> omega
          have hz_odd : ∀ k : Nat, z ^ (2 * k + 1) + (-z) ^ (2 * k + 1) = 0 := by
            intro k; rw [neg_pow_odd z k, add_neg_cancel]
          have hbin_sum : sumG (p + 1) (fun j =>
              ofInt (Int.ofNat (binom p j)) * (z ^ j + (-z) ^ j)) = ofInt 2 := by
            have hb1 := gint_binomial 1 z p
            have hb2 := gint_binomial 1 (-z) p
            have hcomb : (1 + z) ^ p + (1 + (-z)) ^ p = ofInt 2 := by
              rwa [← hγ2_form, ← hconj_form]
            rw [hb1, hb2, ← sumG_add] at hcomb
            have hind : ∀ L : Nat,
                sumG L (fun j =>
                  ofInt (Int.ofNat (binom p j)) * ((1 : GInt) ^ (p - j)) * (z ^ j) +
                  ofInt (Int.ofNat (binom p j)) * ((1 : GInt) ^ (p - j)) * ((-z) ^ j)) =
                sumG L (fun j => ofInt (Int.ofNat (binom p j)) * (z ^ j + (-z) ^ j)) := by
              intro L; induction L with
              | zero => rfl
              | succ L' ih => rw [sumG_succ, sumG_succ, ih, one_pow, mul_one, left_distrib]
            rwa [← hind (p + 1)]
          obtain ⟨K, rfl⟩ : ∃ K : Nat, p = 2 * K + 1 := ⟨p / 2, by omega⟩
          have hK2 : 2 ≤ K := by omega
          have hpair_sum : ∀ r : Nat,
              sumG (2 * r) (fun j => ofInt (Int.ofNat (binom (2 * K + 1) j)) * (z ^ j + (-z) ^ j)) =
              sumG r (fun k => ofInt (2 * Int.ofNat (binom (2 * K + 1) (2 * k)) * ((-4 * m * m) ^ k))) := by
            intro r; induction r with
            | zero => rfl
            | succ r' ih =>
              have h2r : 2 * (r' + 1) = (2 * r' + 1) + 1 := by omega
              rw [h2r, sumG_succ, sumG_succ, ih, hz_odd r', mul_zero, add_zero,
                  hz_even r', sumG_succ, ← ofInt_mul]
              have : Int.ofNat (binom (2 * K + 1) (2 * r')) * (2 * ((-4 * m * m) ^ r')) =
                  2 * Int.ofNat (binom (2 * K + 1) (2 * r')) * ((-4 * m * m) ^ r') := by grind
              rw [this]
          have h2K2 : (2 * K + 1) + 1 = 2 * (K + 1) := by omega
          rw [h2K2, hpair_sum (K + 1), sumG_shift_one K] at hbin_sum
          have hk0_term : ofInt (2 * Int.ofNat (binom (2 * K + 1) 0) * ((-4 * m * m) ^ (0 : Nat))) = ofInt 2 := by
            simp
          change ofInt (2 * Int.ofNat (binom (2 * K + 1) 0) * ((-4 * m * m) ^ (0 : Nat))) +
              sumG K (fun j => ofInt (2 * Int.ofNat (binom (2 * K + 1) (2 * (j + 1))) * ((-4 * m * m) ^ (j + 1)))) =
              ofInt 2 at hbin_sum
          rw [hk0_term] at hbin_sum
          have htail_zero : (sumG K (fun j =>
              ofInt (2 * Int.ofNat (binom (2 * K + 1) (2 * (j + 1))) * ((-4 * m * m) ^ (j + 1))))).re = 0 := by
            have := congrArg GInt.re hbin_sum; rw [add_re, ofInt_re] at this; omega
          obtain ⟨K1, rfl⟩ : ∃ K1 : Nat, K = K1 + 1 := ⟨K - 1, by omega⟩
          rw [sumG_shift_one K1] at htail_zero
          let A := -4 * m * m
          have hA_nz : 2 * A ≠ 0 := by
            dsimp [A]
            have hm2_pos : 1 ≤ m * m := by
              by_cases hmp : 1 ≤ m
              · exact int_sq_ge_of_ge (by decide) hmp
              · exact int_sq_ge_of_le_neg (a := 1) (by decide) (by omega)
            have hAssoc : -4 * m * m = -4 * (m * m) := by grind
            rw [hAssoc]; omega
          have hb2_pos : 1 ≤ binom (2 * (K1 + 1) + 1) 2 := by
            have hsb := succ_mul_binom (2 * K1 + 2) 1
            rw [binom_one_right] at hsb
            have hi : 2 * K1 + 2 + 1 = 2 * (K1 + 1) + 1 := by omega
            have h2eq : (1 + 1 : Nat) = 2 := rfl
            rw [hi, h2eq] at hsb
            have := Nat.mul_le_mul (by omega : 2 ≤ 2 * (K1 + 1) + 1) (by omega : 1 ≤ 2 * K1 + 2)
            omega
          obtain ⟨w, q0, hbw_eq, hq0_odd⟩ := extract_pow2_nat (binom (2 * (K1 + 1) + 1) 2) hb2_pos
          have h_rem_dvd : ((2 : Int) ^ (w + 1) * (2 * A)) ∣
              (sumG K1 (fun j =>
                ofInt (2 * Int.ofNat (binom (2 * (K1 + 1) + 1) (2 * (j + 2))) * (A ^ (j + 2))))).re := by
            apply int_dvd_sumG_re
            intro j _
            let k := j + 2
            have hk_ge2 : 2 ≤ k := by omega
            rw [ofInt_re]
            have hsuff : ((2 : Int) ^ (w + 1)) ∣
                (Int.ofNat (binom (2 * (K1 + 1) + 1) (2 * k)) * (A ^ (j + 1))) := by
              have hnat_dvd : (2 ^ (w + 1)) ∣ (binom (2 * (K1 + 1) + 1) (2 * k) * (2 ^ (2 * j + 2))) := by
                obtain ⟨e, k_odd, hk_eq, hk_odd_mod⟩ := extract_pow2_nat k (by omega)
                have he_lt : e + 1 ≤ 2 * j + 2 := by
                  have h2e_le : 2 ^ e ≤ k := by rw [hk_eq]; exact Nat.le_mul_of_pos_right (2 ^ e) (by omega)
                  have hk_lt := pow2_le_lt_pow4 k hk_ge2
                  have h2k2 : 2 * k - 2 = 2 * j + 2 := by omega
                  rw [h2k2] at hk_lt
                  have h2e_lt : 2 ^ e < 2 ^ (2 * j + 2) := Nat.lt_of_le_of_lt h2e_le hk_lt
                  by_contra hge
                  have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 * j + 2 ≤ e)
                  omega
                have hid := binom_even_pair_identity (p := 2 * (K1 + 1) + 1) (k := k) (by omega) (by omega)
                rw [hbw_eq] at hid
                obtain ⟨rem2, hrem2⟩ : ∃ rem2, 2 * j + 2 = e + (rem2 + 1) :=
                  ⟨(2 * j + 2) - (e + 1), by omega⟩
                have hmul_id : (2 ^ e) * ((k_odd * (2 * k - 1)) * (binom (2 * (K1 + 1) + 1) (2 * k) * (2 ^ (2 * j + 2)))) =
                    (2 ^ e) * ((2 ^ (w + 1)) * (q0 * binom (2 * (K1 + 1) + 1 - 2) (2 * k - 2) * (2 ^ rem2))) := by
                  have h1 : (2 ^ e) * ((k_odd * (2 * k - 1)) * (binom (2 * (K1 + 1) + 1) (2 * k) * (2 ^ (2 * j + 2)))) =
                      (k * (2 * k - 1) * binom (2 * (K1 + 1) + 1) (2 * k)) * (2 ^ (2 * j + 2)) := by
                    rw [hk_eq]; grind
                  rw [h1, hid, hrem2, Nat.pow_add 2 e (rem2 + 1), Nat.pow_succ 2 rem2, Nat.pow_succ 2 w]
                  grind
                have hcancel := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (n := e) (by decide : 0 < 2)) hmul_id
                have hd_prod : (2 ^ (w + 1)) ∣ (k_odd * (2 * k - 1)) * (binom (2 * (K1 + 1) + 1) (2 * k) * (2 ^ (2 * j + 2))) :=
                  ⟨q0 * binom (2 * (K1 + 1) + 1 - 2) (2 * k - 2) * (2 ^ rem2), hcancel⟩
                have hodd_prod : (k_odd * (2 * k - 1)) % 2 = 1 := by
                  have h2k1 : (2 * k - 1) % 2 = 1 := by omega
                  rw [Nat.mul_mod, hk_odd_mod, h2k1]
                have hcop2 : Nat.Coprime 2 (k_odd * (2 * k - 1)) := by
                  unfold Nat.Coprime
                  have hg2 := Nat.gcd_dvd_left 2 (k_odd * (2 * k - 1))
                  have hgk := Nat.gcd_dvd_right 2 (k_odd * (2 * k - 1))
                  have hle := Nat.le_of_dvd (by decide) hg2
                  have hpos := Nat.gcd_pos_of_pos_left (k_odd * (2 * k - 1)) (by decide : 0 < 2)
                  by_cases heq2 : Nat.gcd 2 (k_odd * (2 * k - 1)) = 2
                  · rw [heq2] at hgk; rcases hgk with ⟨c, hc⟩; omega
                  · omega
                exact nat_coprime_dvd_of_dvd_mul (Nat.Coprime.pow_left (w + 1) hcop2) hd_prod
              rcases hnat_dvd with ⟨Q_nat, hQ_nat⟩
              rw [pow_neg4_sq_split m j]
              have hcast : Int.ofNat (binom (2 * (K1 + 1) + 1) (2 * k)) *
                  (Int.ofNat (2 ^ (2 * j + 2)) * ((-(m * m)) ^ (j + 1))) =
                  Int.ofNat (binom (2 * (K1 + 1) + 1) (2 * k) * (2 ^ (2 * j + 2))) *
                  ((-(m * m)) ^ (j + 1)) := by rw [int_ofNat_mul, ← Int.mul_assoc]
              rw [hcast, hQ_nat]
              have hpow_cast : Int.ofNat ((2 ^ (w + 1)) * Q_nat) =
                  ((2 : Int) ^ (w + 1)) * Int.ofNat Q_nat := by rw [int_ofNat_mul, int_ofNat_pow]; rfl
              rw [hpow_cast]
              exact ⟨Int.ofNat Q_nat * ((-(m * m)) ^ (j + 1)), by rw [Int.mul_assoc]⟩
            rcases hsuff with ⟨C_k, hC_k⟩
            refine ⟨C_k, ?_⟩
            rw [Int.pow_succ A (j + 1)]
            have hmul_2A : 2 * Int.ofNat (binom (2 * (K1 + 1) + 1) (2 * (j + 2))) * ((A ^ (j + 1)) * A) =
                (2 * A) * (Int.ofNat (binom (2 * (K1 + 1) + 1) (2 * (j + 2))) * (A ^ (j + 1))) := by grind
            rw [hmul_2A, hC_k, ← Int.mul_assoc (2 * A) ((2 : Int) ^ (w + 1)) C_k,
                Int.mul_comm (2 * A) ((2 : Int) ^ (w + 1))]
          rcases h_rem_dvd with ⟨R, hR⟩
          rw [add_re, ofInt_re] at htail_zero
          have h01_pow : A ^ (0 + 1 : Nat) = A := by
            rw [show (0 + 1 : Nat) = 1 from rfl, Int.pow_succ, Int.pow_zero, Int.one_mul]
          change 2 * Int.ofNat (binom (2 * (K1 + 1) + 1) 2) * (A ^ (0 + 1 : Nat)) +
              (sumG K1 (fun j =>
                ofInt (2 * Int.ofNat (binom (2 * (K1 + 1) + 1) (2 * (j + 2))) * (A ^ (j + 2))))).re = 0 at htail_zero
          rw [h01_pow, hR, hbw_eq] at htail_zero
          have hcancel_2A : (2 * A) * (Int.ofNat ((2 ^ w) * q0) + ((2 : Int) ^ (w + 1)) * R) = 0 := by
            have hlin_rw : (2 * A) * (Int.ofNat ((2 ^ w) * q0) + ((2 : Int) ^ (w + 1)) * R) =
                2 * Int.ofNat ((2 ^ w) * q0) * A + ((2 : Int) ^ (w + 1) * (2 * A)) * R := by grind
            rw [hlin_rw, htail_zero]
          rcases Int.mul_eq_zero.mp hcancel_2A with hbad | h2w
          · exact hA_nz hbad
          · have h2w_pos : (0 : Int) < (2 : Int) ^ w := int_pow_pos (by decide : (0 : Int) < 2) w
            have hrew : Int.ofNat ((2 ^ w) * q0) + ((2 : Int) ^ (w + 1)) * R =
                ((2 : Int) ^ w) * (Int.ofNat q0 + 2 * R) := by
              rw [int_ofNat_mul, int_ofNat_pow, Int.pow_succ]
              change ((2 : Int) ^ w) * Int.ofNat q0 + (((2 : Int) ^ w) * 2) * R =
                  ((2 : Int) ^ w) * (Int.ofNat q0 + 2 * R); grind
            rw [hrew] at h2w
            rcases Int.mul_eq_zero.mp h2w with hbad2 | hq0_even
            · omega
            · simp at hq0_even; omega
      · -- γ₂ = -1 + 2m i ⇒ (γ₂^p).re ≡ 3 ≠ 1 (mod 4)!
        exfalso
        have hγ2_eq' : γ2 = ⟨-1, 2 * m⟩ := ext hrem1 him_2m
        obtain ⟨r, hr⟩ : ∃ r, p = 2 * r + 1 := ⟨p / 2, by omega⟩
        have hmod4 := neg_one_plus_two_m_odd_pow_re_mod4 m r
        rw [← hγ2_eq', ← hr, hre_pow1] at hmod4
        omega
  · rintro ⟨rfl, rfl⟩
    obtain ⟨r, hr⟩ : ∃ r, p = 2 * r + 1 := ⟨p / 2, by omega⟩
    rw [hr, one_pow, neg_pow_odd 1 r, one_pow]; decide

/-! ## Section 3: Mixed Exponents `{3, p}` — Unconditional `3 ∤ β` Theorem -/

theorem irreducibleG_three : IrreducibleG (ofInt 3) := by
  refine ⟨by decide, primeG_three.2.1, ?_⟩
  intro x y hxy
  have hn9 : norm x * norm y = 9 := by
    have := congrArg norm hxy; rw [norm_mul] at this; exact this.symm
  by_cases hxu : IsUnitG x
  · exact .inl hxu
  · right
    by_cases hyu : IsUnitG y
    · exact hyu
    · exfalso
      have hx0 : x ≠ 0 := fun h0 => by rw [h0, zero_mul] at hxy; revert hxy; decide
      have hy0 : y ≠ 0 := fun h0 => by rw [h0, mul_zero] at hxy; revert hxy; decide
      have hnx2 : 2 ≤ norm x := norm_ge_two_of_nonunit hx0 hxu
      have hny2 : 2 ≤ norm y := norm_ge_two_of_nonunit hy0 hyu
      have hnx3 : norm x ≠ 3 := norm_ne_three x
      have hny3 : norm y ≠ 3 := norm_ne_three y
      by_cases hnx5 : 5 ≤ norm x
      · have := Int.mul_le_mul hnx5 hny2 (by decide) (by omega); omega
      · have hnx24 : norm x = 2 ∨ norm x = 4 := by omega
        rcases hnx24 with h | h <;> rw [h] at hn9 <;> omega

theorem isCoprimeG_of_irreducible_not_dvd {x π : GInt}
    (hirr : IrreducibleG π) (hnd : ¬(π ∣₉ x)) : IsCoprimeG x π := by
  rw [isCoprimeG_iff_no_common_nonunit]
  intro d hdx ⟨k, hπ⟩
  rcases hirr.2.2 d k hπ with hdu | ⟨kinv, hkinv⟩
  · exact hdu
  · exfalso
    have hπd : π ∣₉ d := ⟨kinv, by rw [hπ, mul_assoc, hkinv, mul_one]⟩
    exact hnd (dvdG_trans hπd hdx)

theorem irreducibleG_pi2 : IrreducibleG pi2 := by
  refine ⟨by decide, primeG_pi2.2.1, ?_⟩
  intro x y hxy
  have hn2 : norm x * norm y = 2 := by rw [← norm_mul, ← hxy, norm_pi2]
  by_cases hxu : IsUnitG x
  · exact .inl hxu
  · right
    have hx0 : x ≠ 0 := fun h0 => by rw [h0, zero_mul] at hxy; revert hxy; decide
    have hy0 : y ≠ 0 := fun h0 => by rw [h0, mul_zero] at hxy; revert hxy; decide
    have hnx2 : 2 ≤ norm x := norm_ge_two_of_nonunit hx0 hxu
    have hny1 : 1 ≤ norm y := norm_pos hy0
    have hny_eq1 : norm y = 1 := by
      by_cases h2 : 2 ≤ norm y
      · have := Int.mul_le_mul hnx2 h2 (by decide) (by omega); omega
      · omega
    exact (isUnitG_iff_norm_eq_one y).mpr hny_eq1

private theorem int_pow_mul_nat' (x : Int) (a : Nat) :
    ∀ b : Nat, (x ^ a) ^ b = x ^ (a * b)
  | 0 => by simp
  | b + 1 => by rw [Int.pow_succ, int_pow_mul_nat' x a b, ← int_pow_add, Nat.mul_succ]

private theorem succ_pow_sub_ge_five {R : Int} (hR : 1 ≤ R) :
    ∀ p : Nat, 5 ≤ p → 5 * (R ^ (p - 1)) ≤ (R + 1) ^ p - R ^ p
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, h => by omega
  | 4, h => by omega
  | 5, _ => by
    change 5 * (R ^ (4 : Nat)) ≤ (R + 1) ^ (5 : Nat) - R ^ (5 : Nat)
    have hexp : (R + 1) ^ (5 : Nat) - R ^ (5 : Nat) - 5 * (R ^ (4 : Nat)) =
        10 * (R ^ (3 : Nat)) + 10 * (R ^ (2 : Nat)) + 5 * R + 1 := by
      simp [Int.pow_succ]; grind
    have h3 := int_pow_ge_one hR 3
    have h2 := int_pow_ge_one hR 2
    omega
  | k + 6, _ => by
    have ih := succ_pow_sub_ge_five hR (k + 5) (by omega)
    have hs1 : (k + 5) - 1 = k + 4 := by omega
    rw [hs1] at ih
    have hdecomp : (R + 1) ^ (k + 6) - R ^ (k + 6) =
        (R + 1) * ((R + 1) ^ (k + 5) - R ^ (k + 5)) + R ^ (k + 5) := by
      rw [Int.pow_succ (R + 1) (k + 5), Int.pow_succ R (k + 5)]; grind
    have hmul : R * (5 * (R ^ (k + 4))) ≤ (R + 1) * ((R + 1) ^ (k + 5) - R ^ (k + 5)) :=
      Int.mul_le_mul (by omega) ih (by have := int_pow_ge_one hR (k + 4); omega) (by omega)
    have hrew : R * (5 * (R ^ (k + 4))) = 5 * (R ^ (k + 5)) := by
      rw [Int.pow_succ R (k + 4)]; grind
    have hpos5 := int_pow_ge_one hR (k + 5)
    have hs2 : (k + 6) - 1 = k + 5 := by omega
    rw [hs2, hdecomp]; omega

private theorem pred_pow_sub_ge_three {R : Int} (hR : 4 ≤ R) :
    ∀ p : Nat, 5 ≤ p → 3 * (R ^ (p - 1)) ≤ R ^ p - (R - 1) ^ p
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, h => by omega
  | 4, h => by omega
  | 5, _ => by
    change 3 * (R ^ (4 : Nat)) ≤ R ^ (5 : Nat) - (R - 1) ^ (5 : Nat)
    let u := R - 4
    have hu0 : 0 ≤ u := by dsimp [u]; omega
    have huR : R = u + 4 := by dsimp [u]; omega
    rw [huR]
    have hexp : (u + 4) ^ (5 : Nat) - ((u + 4) - 1) ^ (5 : Nat) - 3 * ((u + 4) ^ (4 : Nat)) =
        2 * (u * u * u * u) + 22 * (u * u * u) + 82 * (u * u) + 107 * u + 13 := by
      simp [Int.pow_succ]; grind
    have hu2 : 0 ≤ u * u := int_sq_nonneg u
    have hu3 : 0 ≤ u * u * u := Int.mul_nonneg hu2 hu0
    have hu4 : 0 ≤ u * u * u * u := Int.mul_nonneg hu3 hu0
    omega
  | k + 6, _ => by
    have ih := pred_pow_sub_ge_three hR (k + 5) (by omega)
    have hs1 : (k + 5) - 1 = k + 4 := by omega
    rw [hs1] at ih
    have hdecomp : R ^ (k + 6) - (R - 1) ^ (k + 6) =
        R * (R ^ (k + 5) - (R - 1) ^ (k + 5)) + (R - 1) ^ (k + 5) := by
      rw [Int.pow_succ R (k + 5), Int.pow_succ (R - 1) (k + 5)]; grind
    have hmul : R * (3 * (R ^ (k + 4))) ≤ R * (R ^ (k + 5) - (R - 1) ^ (k + 5)) :=
      Int.mul_le_mul_of_nonneg_left ih (by omega)
    have hrew : R * (3 * (R ^ (k + 4))) = 3 * (R ^ (k + 5)) := by
      rw [Int.pow_succ R (k + 4)]; grind
    have hpos_rm1 : 1 ≤ (R - 1) ^ (k + 5) := int_pow_ge_one (by omega) (k + 5)
    have hs2 : (k + 6) - 1 = k + 5 := by omega
    rw [hs2, hdecomp]; omega

private theorem sq_squeeze_core {m : Nat} {r1 K M : Int}
    (hm2 : 2 ≤ m) (hr2 : 2 ≤ r1) (hnotsmall : ¬(m = 2 ∧ (r1 = 2 ∨ r1 = 3)))
    (hK_def : K = r1 ^ m) (hM_def : M = r1 * (K * K)) :
    16 * r1 ≤ K * K ∧
    36 * M * ((M + 3) * (M + 3)) < (4 * (K * K * K * K)) * (4 * (K * K * K * K)) ∧
    36 * M * ((M + 3) * (M + 3)) <
      (3 * (K * K * K * K) + 3 * M) * (3 * (K * K * K * K) + 3 * M) := by
  have hK_ge_r2 : r1 * r1 ≤ K := by
    obtain ⟨d, rfl⟩ : ∃ d, m = 2 + d := ⟨m - 2, by omega⟩
    rw [hK_def, int_pow_add]
    have h2 : r1 ^ (2 : Nat) = r1 * r1 := by simp [Int.pow_succ]
    rw [h2]
    have hd1 : 1 ≤ r1 ^ d := int_pow_ge_one (by omega) d
    have hrr_nn := int_sq_nonneg r1
    have := Int.mul_le_mul_of_nonneg_left hd1 hrr_nn
    omega
  have hKK_ge_4r3 : 4 * (r1 * r1 * r1) ≤ K * K ∧ 16 * r1 ≤ K * K := by
    by_cases hr4 : 4 ≤ r1
    · have h1 : 4 * r1 ≤ r1 * r1 := Int.mul_le_mul_of_nonneg_right hr4 (by omega)
      have h2 : r1 * r1 ≤ K := hK_ge_r2
      have hKK : (r1 * r1) * (r1 * r1) ≤ K * K :=
        Int.mul_le_mul h2 h2 (int_sq_nonneg r1) (by have := int_sq_nonneg r1; omega)
      have h4r3 : 4 * (r1 * r1 * r1) ≤ (r1 * r1) * (r1 * r1) := by
        have := Int.mul_le_mul_of_nonneg_right h1 (int_sq_nonneg r1)
        grind
      have h16 : 16 * r1 ≤ 4 * (r1 * r1 * r1) := by
        have hr2_ge16 : 16 ≤ r1 * r1 := int_sq_ge_of_ge (by decide) hr4
        have := Int.mul_le_mul_of_nonneg_right hr2_ge16 (by omega : 0 ≤ r1)
        have hpos3 : 0 ≤ r1 * r1 * r1 := Int.mul_nonneg (int_sq_nonneg r1) (by omega)
        grind
      exact ⟨by omega, by omega⟩
    · have hm3 : 3 ≤ m := by omega
      obtain ⟨d, hd⟩ : ∃ d, m = 3 + d := ⟨m - 3, by omega⟩
      have hK_ge_r3 : r1 * r1 * r1 ≤ K := by
        rw [hK_def, hd, int_pow_add]
        have h3 : r1 ^ (3 : Nat) = r1 * r1 * r1 := by simp [Int.pow_succ]
        rw [h3]
        have hd1 : 1 ≤ r1 ^ d := int_pow_ge_one (by omega) d
        have hr3_nn : 0 ≤ r1 * r1 * r1 := Int.mul_nonneg (int_sq_nonneg r1) (by omega)
        have := Int.mul_le_mul_of_nonneg_left hd1 hr3_nn
        omega
      have hr3_ge8 : 8 ≤ r1 * r1 * r1 := by
        have h4 : 4 ≤ r1 * r1 := int_sq_ge_of_ge (by decide) hr2
        have := Int.mul_le_mul h4 hr2 (by decide) (by omega); omega
      have hKK : (r1 * r1 * r1) * (r1 * r1 * r1) ≤ K * K :=
        Int.mul_le_mul hK_ge_r3 hK_ge_r3 (by omega) (by omega)
      have h8mul : 8 * (r1 * r1 * r1) ≤ (r1 * r1 * r1) * (r1 * r1 * r1) :=
        Int.mul_le_mul_of_nonneg_right hr3_ge8 (by omega)
      have h16 : 16 * r1 ≤ 4 * (r1 * r1 * r1) := by
        have h4 : 4 ≤ r1 * r1 := int_sq_ge_of_ge (by decide) hr2
        have := Int.mul_le_mul_of_nonneg_left h4 (by omega : 0 ≤ 4 * r1); grind
      exact ⟨by omega, by omega⟩
  have hK_ge8 : 8 ≤ K := by
    by_cases hr4 : 4 ≤ r1
    · have : 16 ≤ r1 * r1 := int_sq_ge_of_ge (by decide) hr4; omega
    · have hm3 : 3 ≤ m := by omega
      obtain ⟨d, hd⟩ : ∃ d, m = 3 + d := ⟨m - 3, by omega⟩
      rw [hK_def, hd, int_pow_add]
      have h3 : 8 ≤ r1 ^ (3 : Nat) := int_pow_ge_eight_of_ge3 hr2 3 (by decide)
      have hd1 : 1 ≤ r1 ^ d := int_pow_ge_one (by omega) d
      have := Int.mul_le_mul h3 hd1 (by decide) (by omega); omega
  have hM_ge128 : 128 ≤ M := by
    rw [hM_def]
    have hKK64 : 64 ≤ K * K := int_sq_ge_of_ge (by decide) hK_ge8
    have := Int.mul_le_mul hr2 hKK64 (by decide) (by omega); omega
  have hKK_pos : 0 < K * K := Int.mul_pos (by omega) (by omega)
  have hK6_nn : 0 ≤ (K * K) * (K * K) * (K * K) :=
    Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
  have h4M3_le_K8 : 4 * (M * M * M) ≤ (K * K * K * K) * (K * K * K * K) := by
    have hmul := Int.mul_le_mul_of_nonneg_right hKK_ge_4r3.1 hK6_nn
    have hl : 4 * (r1 * r1 * r1) * ((K * K) * (K * K) * (K * K)) = 4 * (M * M * M) := by
      rw [hM_def]; grind
    have hr : (K * K) * ((K * K) * (K * K) * (K * K)) = (K * K * K * K) * (K * K * K * K) := by grind
    rw [hl, hr] at hmul; exact hmul
  have hM2_ge : 128 * M ≤ M * M := Int.mul_le_mul_of_nonneg_right hM_ge128 (by omega)
  have hM3_ge : 128 * (M * M) ≤ M * M * M := by
    have hmul := Int.mul_le_mul_of_nonneg_right hM_ge128 (int_sq_nonneg M)
    have hrew1 : 128 * (M * M) = 128 * M * M := by grind
    have hrew2 : M * (M * M) = M * M * M := by grind
    omega
  have hexp_lhs : 36 * M * ((M + 3) * (M + 3)) = 36 * (M * M * M) + 216 * (M * M) + 324 * M := by grind
  have hexp_rhs1 : (4 * (K * K * K * K)) * (4 * (K * K * K * K)) =
      16 * ((K * K * K * K) * (K * K * K * K)) := by grind
  have h16M_le_K4 : 16 * M ≤ K * K * K * K := by
    rw [hM_def]
    have := Int.mul_le_mul_of_nonneg_right hKK_ge_4r3.2 (by omega : 0 ≤ K * K)
    grind
  have h288M2 : 288 * (M * M) ≤ 18 * ((K * K * K * K) * M) := by
    have := Int.mul_le_mul_of_nonneg_right h16M_le_K4 (by omega : 0 ≤ 18 * M)
    grind
  have hexp_rhs2 : (3 * (K * K * K * K) + 3 * M) * (3 * (K * K * K * K) + 3 * M) =
      9 * ((K * K * K * K) * (K * K * K * K)) + 18 * ((K * K * K * K) * M) + 9 * (M * M) := by
    grind
  refine ⟨hKK_ge_4r3.2, ?_, ?_⟩
  · rw [hexp_lhs, hexp_rhs1]; omega
  · rw [hexp_lhs, hexp_rhs2]; omega

/-- **Unconditional `{3, p}` Non-3-Divisible Branch Theorem**:
    For every prime `p ≥ 5` and signs `ε, δ ∈ {±1}`, `ε α³ + δ β^p = 1` has NO solutions
    in `(Z[i] \ {0})²` with `¬(3 ∣₉ β)`. -/
theorem no_mixed_3_p_not_dvd3 {p : Nat} {ε δ : Int} {α β : GInt}
    (hp : IsNatPrime p) (h5 : 5 ≤ p) (hε : IsSign ε) (hδ : IsSign δ)
    (hα : α ≠ 0) (hβ : β ≠ 0) (hnot3 : ¬(ofInt 3 ∣₉ β)) :
    ofInt ε * (α ^ (3 : Nat)) + ofInt δ * (β ^ p) ≠ 1 := by
  intro heq
  have hp_odd : p % 2 = 1 := prime_ge_five_odd hp h5
  have ⟨_, _, hnα2, hnβ2⟩ := lemma1_no_unit_or_mixed_solution (by decide) (by omega) hε hδ hα hβ heq
  let ξ := ofInt ε * α
  let η := ofInt (-δ) * β
  have hξ_nz : ξ ≠ 0 := by
    intro h0; rcases mul_eq_zero h0 with h1 | h2
    · rcases hε with rfl | rfl <;> revert h1 <;> decide
    · exact hα h2
  have hη_nz : η ≠ 0 := by
    intro h0; rcases mul_eq_zero h0 with h1 | h2
    · rcases hδ with rfl | rfl <;> revert h1 <;> decide
    · exact hβ h2
  have hnot3_η : ¬(ofInt 3 ∣₉ η) := by
    intro hd
    apply hnot3
    rcases hd with ⟨c, hc⟩
    refine ⟨ofInt (-δ) * c, ?_⟩
    have : ofInt (-δ) * η = β := by
      dsimp [η]; rw [← mul_assoc, ← ofInt_mul]
      rcases hδ with rfl | rfl <;> exact one_mul β
    rw [← this, hc]; apply ext <;> simp <;> grind
  have hfac : (ξ - 1) * (ξ ^ (2 : Nat) + ξ + 1) = η ^ p := by
    have h1 : (ξ - 1) * (ξ ^ (2 : Nat) + ξ + 1) = ξ ^ (3 : Nat) - 1 := by
      rw [pow_two, pow_three]; apply ext <;> simp <;> grind
    have hξ3 : ξ ^ (3 : Nat) = ofInt ε * (α ^ (3 : Nat)) := by
      rcases hε with rfl | rfl <;> (dsimp [ξ]; apply ext <;> simp <;> grind)
    have hηp : η ^ p = -(ofInt δ * (β ^ p)) := by
      dsimp [η]
      obtain ⟨m, rfl⟩ : ∃ m, p = 2 * m + 1 := ⟨p / 2, by omega⟩
      rcases hδ with rfl | rfl
      · change (ofInt (-1) * β) ^ (2 * m + 1) = -(ofInt 1 * (β ^ (2 * m + 1)))
        rw [neg_one_mul, neg_pow_odd, show ofInt 1 = 1 from rfl, one_mul]
      · change (ofInt 1 * β) ^ (2 * m + 1) = -(ofInt (-1) * (β ^ (2 * m + 1)))
        rw [show ofInt 1 = 1 from rfl, one_mul, neg_one_mul, neg_neg]
    rw [h1, hξ3, hηp]
    apply ext
    · have := congrArg GInt.re heq; simp at this ⊢; omega
    · have := congrArg GInt.im heq; simp at this ⊢; omega
  -- Coprimality of `ξ - 1` and `ξ² + ξ + 1` via `(ξ² + ξ + 1) - (ξ + 2)(ξ - 1) = 3`:
  have hnot3_A : ¬(ofInt 3 ∣₉ (ξ - 1)) := fun hd =>
    hnot3_η (primeG_dvd_pow primeG_three p (by rw [← hfac]; exact dvdG_mul_right _ hd))
  have hcop3 : IsCoprimeG (ξ - 1) (ofInt 3) :=
    isCoprimeG_of_irreducible_not_dvd irreducibleG_three hnot3_A
  have hcopAB : IsCoprimeG (ξ - 1) (ξ ^ (2 : Nat) + ξ + 1) := by
    rw [isCoprimeG_iff_no_common_nonunit]
    intro d hdA hdB
    have hd3 : d ∣₉ ofInt 3 := by
      have hid3 : ofInt 3 = (ξ ^ (2 : Nat) + ξ + 1) - (ξ + ofInt 2) * (ξ - 1) := by
        rw [pow_two]; apply ext <;> simp <;> grind
      rw [hid3]; exact dvdG_sub hdB (dvdG_mul_left (ξ + ofInt 2) hdA)
    exact (isCoprimeG_iff_no_common_nonunit _ _).mp hcop3 d hdA hd3
  obtain ⟨u1, a1, u2, b1, hu1, hu2, hA_pow, hB_pow⟩ :=
    coprimeG_mul_eq_unit_mul_pow (by omega : 1 ≤ p) hcopAB ⟨1, one_mul 1⟩ (by rw [one_mul]; exact hfac)
  obtain ⟨v1, _, rfl⟩ := unit_is_odd_pow hu1 hp_odd
  obtain ⟨v2, _, rfl⟩ := unit_is_odd_pow hu2 hp_odd
  rw [← mul_pow] at hA_pow hB_pow
  let γ1 := v1 * a1
  let γ2 := v2 * b1
  change ξ - 1 = γ1 ^ p at hA_pow
  change ξ ^ (2 : Nat) + ξ + 1 = γ2 ^ p at hB_pow
  have hηp_nz : η ^ p ≠ 0 := by
    intro h0; have : (norm η) ^ p = 0 := by rw [← norm_pow, h0]; rfl
    have := int_pow_pos (norm_pos hη_nz) p; omega
  have hA_nz : ξ - 1 ≠ 0 := fun h0 => hηp_nz (by rw [← hfac, h0, zero_mul])
  have hB_nz : ξ ^ (2 : Nat) + ξ + 1 ≠ 0 := fun h0 => hηp_nz (by rw [← hfac, h0, mul_zero])
  have hγ1_nz : γ1 ≠ 0 := fun h0 => hA_nz (by
    rw [hA_pow, h0]; cases p with | zero => omega | succ k => rw [pow_succ, mul_zero])
  have hγ2_nz : γ2 ≠ 0 := fun h0 => hB_nz (by
    rw [hB_pow, h0]; cases p with | zero => omega | succ k => rw [pow_succ, mul_zero])
  let z := ξ - 1
  let r1 := norm γ1
  let r2 := norm γ2
  have hr1_pos : 1 ≤ r1 := norm_pos hγ1_nz
  have hr2_pos : 1 ≤ r2 := norm_pos hγ2_nz
  have hM_eq : norm z = r1 ^ p := by dsimp [z, r1]; rw [hA_pow, norm_pow]
  have hz_B : ξ ^ (2 : Nat) + ξ + 1 = z ^ (2 : Nat) + ofInt 3 * z + ofInt 3 := by
    rw [pow_two ξ, pow_two z]; dsimp [z]; apply ext <;> simp <;> grind
  have hr2_eq : r2 ^ p =
      (norm z) * (norm z) + (6 * z.re + 3) * (norm z) + 12 * (z.re * z.re) + 18 * z.re + 9 := by
    have hnB : norm (ξ ^ (2 : Nat) + ξ + 1) = r2 ^ p := by
      change norm (ξ ^ (2 : Nat) + ξ + 1) = (norm γ2) ^ p
      rw [hB_pow, norm_pow]
    rw [hz_B] at hnB
    rw [← hnB, pow_two]; unfold norm; simp; grind
  -- Split on r₁ = 1 vs r₁ ≥ 2:
  by_cases hr1_eq1 : r1 = 1
  · have huz : IsUnitG z := (isUnitG_iff_norm_eq_one z).mpr (by rw [hM_eq, hr1_eq1, int_one_pow])
    rcases unit_cases huz with hz1 | hzm1 | hzi | hzmi
    · -- z = 1 ⇒ r₂^p = 49, impossible for p ≥ 5!
      rw [hz1] at hr2_eq
      change r2 ^ p = 49 at hr2_eq
      by_cases hr2_ge3 : 3 ≤ r2
      · obtain ⟨d, rfl⟩ : ∃ d, p = 5 + d := ⟨p - 5, by omega⟩
        rw [int_pow_add] at hr2_eq
        have h35 : (3 : Int) ^ (5 : Nat) ≤ r2 ^ (5 : Nat) := int_pow_ge_of_ge (by decide) hr2_ge3 5
        have hd1 := int_pow_ge_one (by omega : 1 ≤ r2) d
        have : (3 : Int) ^ (5 : Nat) = 243 := by decide
        have := Int.mul_le_mul (by omega : 243 ≤ r2 ^ (5 : Nat)) hd1 (by decide) (by omega)
        omega
      · have hr2_12 : r2 = 1 ∨ r2 = 2 := by omega
        rcases hr2_12 with hr2_1 | hr2_2
        · rw [hr2_1, int_one_pow] at hr2_eq; omega
        · rw [hr2_2] at hr2_eq
          by_cases hp5 : p = 5
          · subst hp5; revert hr2_eq; decide
          · obtain ⟨d, rfl⟩ : ∃ d, p = 6 + d := ⟨p - 6, by omega⟩
            rw [int_pow_add] at hr2_eq
            have hd1 := int_pow_ge_one (by decide : (1 : Int) ≤ 2) d
            have h26 : (2 : Int) ^ (6 : Nat) = 64 := by decide
            rw [h26] at hr2_eq; omega
    · -- z = -1 ⇒ ξ = 0, contradiction!
      apply hξ_nz
      apply ext
      · have := congrArg GInt.re hzm1; simp [z] at this ⊢; omega
      · have := congrArg GInt.im hzm1; simp [z] at this ⊢; omega
    · -- z = i ⇒ r₂^p = 13, impossible for p ≥ 5!
      rw [hzi] at hr2_eq
      change r2 ^ p = 13 at hr2_eq
      by_cases hr2_ge2 : 2 ≤ r2
      · obtain ⟨d, rfl⟩ : ∃ d, p = 5 + d := ⟨p - 5, by omega⟩
        rw [int_pow_add] at hr2_eq
        have h25 := int_pow_ge_of_ge (by decide : (0 : Int) ≤ 2) hr2_ge2 5
        have hd1 := int_pow_ge_one (by omega : 1 ≤ r2) d
        have : (2 : Int) ^ (5 : Nat) = 32 := by decide
        have := Int.mul_le_mul (by omega : 32 ≤ r2 ^ (5 : Nat)) hd1 (by decide) (by omega)
        omega
      · have hr2_1 : r2 = 1 := by omega
        rw [hr2_1, int_one_pow] at hr2_eq; omega
    · -- z = -i ⇒ r₂^p = 13, impossible for p ≥ 5!
      rw [hzmi] at hr2_eq
      change r2 ^ p = 13 at hr2_eq
      by_cases hr2_ge2 : 2 ≤ r2
      · obtain ⟨d, rfl⟩ : ∃ d, p = 5 + d := ⟨p - 5, by omega⟩
        rw [int_pow_add] at hr2_eq
        have h25 := int_pow_ge_of_ge (by decide : (0 : Int) ≤ 2) hr2_ge2 5
        have hd1 := int_pow_ge_one (by omega : 1 ≤ r2) d
        have : (2 : Int) ^ (5 : Nat) = 32 := by decide
        have := Int.mul_le_mul (by omega : 32 ≤ r2 ^ (5 : Nat)) hd1 (by decide) (by omega)
        omega
      · have hr2_1 : r2 = 1 := by omega
        rw [hr2_1, int_one_pow] at hr2_eq; omega
  · -- r₁ ≥ 2: Consecutive p-th power norm squeeze around R^p = (r₁²)^p = M²!
    have hr1_ge2 : 2 ≤ r1 := by omega
    let M := norm z
    let a := z.re
    let R := r1 * r1
    have hR_ge4 : 4 ≤ R := int_sq_ge_of_ge (by decide) hr1_ge2
    have hM_ge32 : 32 ≤ M := by
      dsimp [M]; rw [hM_eq]
      obtain ⟨d, hd⟩ : ∃ d, p = 5 + d := ⟨p - 5, by omega⟩
      rw [hd, int_pow_add]
      have h25 := int_pow_ge_of_ge (by decide : (0 : Int) ≤ 2) hr1_ge2 5
      have hd1 := int_pow_ge_one (by omega : 1 ≤ r1) d
      have : (2 : Int) ^ (5 : Nat) = 32 := by decide
      have := Int.mul_le_mul (by omega : 32 ≤ r1 ^ (5 : Nat)) hd1 (by decide) (by omega)
      omega
    have ha2_le_M : a * a ≤ M := by
      dsimp [a, M]; unfold norm
      have := int_sq_nonneg z.im; omega
    have hRp_eq_M2 : R ^ p = M * M := by
      dsimp [R, M]; rw [hM_eq]
      have hsq : ∀ (x : Int) (k : Nat), (x * x) ^ k = (x ^ k) * (x ^ k) := by
        intro x k; induction k with
        | zero => simp
        | succ j ih => rw [Int.pow_succ, Int.pow_succ, ih]; grind
      exact hsq r1 p
    -- (i) Show r₂ ≠ R (i.e. r₂^p ≠ M²):
    have hr2_ne_R : r2 ≠ R := by
      intro heqR
      have hdiff0 : (6 * a + 3) * M + 12 * (a * a) + 18 * a + 9 = 0 := by
        rw [heqR, hRp_eq_M2] at hr2_eq; dsimp [M, a] at hr2_eq ⊢; omega
      by_cases ha_nn : 0 ≤ a
      · have := Int.mul_nonneg (by omega : 0 ≤ 6 * a + 3) (by omega : 0 ≤ M)
        have := int_sq_nonneg a; omega
      · by_cases ha_m1 : a = -1
        · rw [ha_m1] at hdiff0; omega
        · have ha_lem2 : a ≤ -2 := by omega
          have hmul_le : (6 * a + 3) * M ≤ (6 * a + 3) * (a * a) := by
            have hneg : 0 ≤ -(6 * a + 3) := by omega
            have := Int.mul_le_mul_of_nonneg_left ha2_le_M hneg; grind
          have hcubic : (6 * a + 3) * (a * a) + 12 * (a * a) + 18 * a + 9 =
              3 * ((a + 2) * (2 * (a * a) + a + 4)) - 15 := by grind
          have hquad_pos : 0 ≤ 2 * (a * a) + a + 4 := by
            have h1 : 0 ≤ a * (a + 1) := by
              have : (-a) * (-(a + 1)) = a * (a + 1) := by grind
              rw [← this]; exact Int.mul_nonneg (by omega) (by omega)
            have h2 := int_sq_nonneg a
            have hqid : 2 * (a * a) + a + 4 = a * (a + 1) + a * a + 4 := by grind
            rw [hqid]; omega
          have hprod_np : (a + 2) * (2 * (a * a) + a + 4) ≤ 0 :=
            Int.mul_nonpos_of_nonpos_of_nonneg (by omega : a + 2 ≤ 0) hquad_pos
          have h15 : 15 ≤ 3 * ((a + 2) * (2 * (a * a) + a + 4)) := by
            have h0 : 0 ≤ (6 * a + 3) * (a * a) + 12 * (a * a) + 18 * a + 9 := by
              dsimp [M, a] at hdiff0 hmul_le ⊢; omega
            rw [hcubic] at h0; omega
          omega
    -- (ii) Squeeze (R - 1)^p < r₂^p < (R + 1)^p:
    obtain ⟨m, hm_eq⟩ : ∃ m : Nat, p = 2 * m + 1 := ⟨p / 2, by omega⟩
    have hm2 : 2 ≤ m := by omega
    have hbounds : (R - 1) ^ p < r2 ^ p ∧ r2 ^ p < (R + 1) ^ p := by
      by_cases hsmall : m = 2 ∧ (r1 = 2 ∨ r1 = 3)
      · rcases hsmall with ⟨rfl, hr1_2 | hr1_3⟩
        · -- (p = 5, r₁ = 2): M = 32, R = 4, R^5 = 1024, (R-1)^5 = 243, (R+1)^5 = 3125, -5 ≤ a ≤ 5!
          have hp5 : p = 5 := by omega
          subst hp5
          have hM32 : M = 32 := by dsimp [M]; rw [hM_eq, hr1_2]; decide
          have hR4 : R = 4 := by dsimp [R]; rw [hr1_2]; rfl
          rw [hM32] at ha2_le_M
          have ha_box : -5 ≤ a ∧ a ≤ 5 := by
            constructor
            · by_contra hlt; have := int_sq_ge_of_le_neg (a := 6) (by decide) (by omega : a ≤ -6); omega
            · by_contra hgt; have := int_sq_ge_of_ge (by decide : (0 : Int) ≤ 6) (by omega : 6 ≤ a); omega
          have hr2_32 : r2 ^ (5 : Nat) = 32 * 32 + (6 * a + 3) * 32 + 12 * (a * a) + 18 * a + 9 := by
            change r2 ^ (5 : Nat) = M * M + (6 * a + 3) * M + 12 * (a * a) + 18 * a + 9 at hr2_eq
            rwa [hM32] at hr2_eq
          rw [hR4]
          have hlo5 : (4 - 1 : Int) ^ (5 : Nat) = 243 := by decide
          have hhi5 : (4 + 1 : Int) ^ (5 : Nat) = 3125 := by decide
          rw [hlo5, hhi5, hr2_32]
          have ha_c : a = -5 ∨ a = -4 ∨ a = -3 ∨ (-2 ≤ a ∧ a ≤ 5) := by omega
          rcases ha_c with ha | ha | ha | ⟨ha_lo, ha_hi⟩
          · rw [ha]; omega
          · rw [ha]; omega
          · rw [ha]; omega
          · have ha2_nn := int_sq_nonneg a; omega
        · -- (p = 5, r₁ = 3): M = 243, R = 9, (R-1)^5 = 32768, (R+1)^5 = 100000, -15 ≤ a ≤ 15!
          have hp5 : p = 5 := by omega
          subst hp5
          have hM243 : M = 243 := by dsimp [M]; rw [hM_eq, hr1_3]; decide
          have hR9 : R = 9 := by dsimp [R]; rw [hr1_3]; rfl
          rw [hM243] at ha2_le_M
          have ha_box : -15 ≤ a ∧ a ≤ 15 := by
            constructor
            · by_contra hlt; have := int_sq_ge_of_le_neg (a := 16) (by decide) (by omega : a ≤ -16); omega
            · by_contra hgt; have := int_sq_ge_of_ge (by decide : (0 : Int) ≤ 16) (by omega : 16 ≤ a); omega
          have hr2_243 : r2 ^ (5 : Nat) = 243 * 243 + (6 * a + 3) * 243 + 12 * (a * a) + 18 * a + 9 := by
            change r2 ^ (5 : Nat) = M * M + (6 * a + 3) * M + 12 * (a * a) + 18 * a + 9 at hr2_eq
            rwa [hM243] at hr2_eq
          rw [hR9]
          have hlo5 : (9 - 1 : Int) ^ (5 : Nat) = 32768 := by decide
          have hhi5 : (9 + 1 : Int) ^ (5 : Nat) = 100000 := by decide
          rw [hlo5, hhi5, hr2_243]
          have ha2_nn := int_sq_nonneg a
          omega
      · -- General (m ≥ 3 ∨ r₁ ≥ 4): apply sq_squeeze_core!
        obtain ⟨K, hK_def⟩ : ∃ K : Int, K = r1 ^ m := ⟨r1 ^ m, rfl⟩
        have hM_K : M = r1 * (K * K) := by
          dsimp [M]; rw [hK_def, hM_eq, hm_eq]
          rw [Nat.add_comm (2 * m) 1, int_pow_add, show r1 ^ (1 : Nat) = r1 from by simp [Int.pow_succ]]
          have h2m : r1 ^ (2 * m) = (r1 ^ m) * (r1 ^ m) := by
            rw [Nat.mul_comm 2 m, ← int_pow_mul_nat' r1 m 2]; simp [Int.pow_succ]
          rw [h2m]
        have ⟨h16r, hsq_hi, hsq_lo⟩ := sq_squeeze_core hm2 hr1_ge2 hsmall hK_def hM_K
        have hRp1_K4 : R ^ (p - 1) = K * K * K * K := by
          have hp1 : p - 1 = m * 2 := by omega
          dsimp [R]; rw [hK_def, hp1]
          have hsq : ∀ (x : Int) (k : Nat), (x * x) ^ k = (x ^ k) * (x ^ k) := by
            intro x k; induction k with
            | zero => simp
            | succ j ih => rw [Int.pow_succ, Int.pow_succ, ih]; grind
          rw [hsq r1 (m * 2), ← int_pow_mul_nat' r1 m 2]
          simp [Int.pow_succ]; grind
        have h16M_le_K4 : 16 * M ≤ K * K * K * K := by
          rw [hM_K]
          have hK_nn := int_sq_nonneg K
          have := Int.mul_le_mul_of_nonneg_right h16r hK_nn; grind
        have h_up_gap : 4 * (K * K * K * K) ≤ (R + 1) ^ p - R ^ p - 16 * M := by
          have h5 := succ_pow_sub_ge_five (by omega : 1 ≤ R) p h5
          rw [hRp1_K4] at h5; omega
        have h_dn_gap : 3 * (K * K * K * K) + 3 * M ≤ R ^ p - (R - 1) ^ p + 3 * M := by
          have h3 := pred_pow_sub_ge_three hR_ge4 p h5
          rw [hRp1_K4] at h3; omega
        have h6a_sq_le : (6 * a * (M + 3)) * (6 * a * (M + 3)) ≤ 36 * M * ((M + 3) * (M + 3)) := by
          have hrew : (6 * a * (M + 3)) * (6 * a * (M + 3)) = (a * a) * (36 * ((M + 3) * (M + 3))) := by grind
          have hrew2 : 36 * M * ((M + 3) * (M + 3)) = M * (36 * ((M + 3) * (M + 3))) := by grind
          rw [hrew, hrew2]
          exact Int.mul_le_mul_of_nonneg_right ha2_le_M (by
            have := int_sq_nonneg (M + 3); omega)
        constructor
        · -- Prove (R - 1)^p < r₂^p
          have hlin_lo : -6 * a * (M + 3) < R ^ p - (R - 1) ^ p + 3 * M := by
            by_contra hge
            have hge' : R ^ p - (R - 1) ^ p + 3 * M ≤ -6 * a * (M + 3) := by omega
            have hsq_ge : (R ^ p - (R - 1) ^ p + 3 * M) * (R ^ p - (R - 1) ^ p + 3 * M) ≤
                (-6 * a * (M + 3)) * (-6 * a * (M + 3)) :=
              Int.mul_le_mul hge' hge' (by omega) (by omega)
            have hsym : (-6 * a * (M + 3)) * (-6 * a * (M + 3)) =
                (6 * a * (M + 3)) * (6 * a * (M + 3)) := by grind
            have hgap_sq : (3 * (K * K * K * K) + 3 * M) * (3 * (K * K * K * K) + 3 * M) ≤
                (R ^ p - (R - 1) ^ p + 3 * M) * (R ^ p - (R - 1) ^ p + 3 * M) :=
              Int.mul_le_mul h_dn_gap h_dn_gap (by omega) (by omega)
            omega
          have ha2_nn := int_sq_nonneg a
          have hr2_M : r2 ^ p = R ^ p + 6 * a * (M + 3) + 3 * M + 12 * (a * a) + 9 := by
            rw [hRp_eq_M2]; dsimp [M, a] at hr2_eq ⊢; grind
          have hneg6 : -(6 * a * (M + 3)) = -6 * a * (M + 3) := by grind
          omega
        · -- Prove r₂^p < (R + 1)^p
          have hlin_hi : 6 * a * (M + 3) < (R + 1) ^ p - R ^ p - 16 * M := by
            by_contra hge
            have hge' : (R + 1) ^ p - R ^ p - 16 * M ≤ 6 * a * (M + 3) := by omega
            have hsq_ge : ((R + 1) ^ p - R ^ p - 16 * M) * ((R + 1) ^ p - R ^ p - 16 * M) ≤
                (6 * a * (M + 3)) * (6 * a * (M + 3)) :=
              Int.mul_le_mul hge' hge' (by omega) (by omega)
            have hgap_sq : (4 * (K * K * K * K)) * (4 * (K * K * K * K)) ≤
                ((R + 1) ^ p - R ^ p - 16 * M) * ((R + 1) ^ p - R ^ p - 16 * M) :=
              Int.mul_le_mul h_up_gap h_up_gap (by omega) (by omega)
            omega
          have hr2_M : r2 ^ p = R ^ p + 6 * a * (M + 3) + 3 * M + 12 * (a * a) + 9 := by
            rw [hRp_eq_M2]; dsimp [M, a] at hr2_eq ⊢; grind
          omega
    -- Contradiction from (R - 1)^p < r₂^p < (R + 1)^p and r₂ ≠ R!
    by_cases hle : r2 ≤ R - 1
    · have := int_pow_ge_of_ge (by omega : 0 ≤ r2) hle p; omega
    · have hge : R + 1 ≤ r2 := by omega
      have := int_pow_ge_of_ge (by omega : 0 ≤ R + 1) hge p; omega

end GaussianCatalan
