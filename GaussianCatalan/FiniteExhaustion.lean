module

/-
  GaussianCatalan/FiniteExhaustion.lean
  Complete Finite-Box Certificates & Height-Bounded Branch Elimination over `Z[i] \ {0}`:
  - Section 1: Fast quantifiers (`allBelow`, `forAllInt`), untrusted-oracle `k`-th root
    bracket certificate (`notNatPowCert` + 6-line `notNatPowCert_sound`), 1D 5th-power
    bitmasks (`fastNotFifthPowNat`), and binary exponentiation (`fastPowG`).
  - Section 2: Square-root-free shifted-one norm inequalities in `Z[i]`
    (`(N(z) + 1 - N(1 + z))² ≤ 4 N(z)`, `2^(e - 1) ≤ N(1 + π₂^e τ)` for `e ≥ 4`),
    modular arithmetic `modG M z`, exact `π₂`-adic and `3`-adic valuation extraction,
    and `CoverXGaussianSpec` specialization lemmas.
  - Section 3: Pure-`Prop` interface `FiniteGaussianSearchSpec`, `{2, 5}` solution predicate
    `IsSigned25Sol`, executable Boolean checkers `checkBox_2_p_ge3`, `checkBox_2_5_k1`
    (with `O(q²)` bitset-verified `F_{q²}` fifth-power `UInt64` masks for `q = 11, 19, 31`),
    `checkBox_3_p_dvd3`, `checkBox_q_p_lt`, and `finiteGaussianSearchSpec_of_cert`.
  - Section 4: Complete branch theorems under `CoverXGaussianSpec` and `FiniteGaussianSearchSpec`:
      * `prop_no_mixed_3_p_spec`: `ε α³ + δ β^p ≠ 1` for all primes `p ≥ 5`.
      * `prop_signed_2_p_spec`: `ε α² + δ β^p = 1 ↔ (p = 5 ∧ IsSigned25Sol ε δ α β)` (`p ≥ 5`).
      * `prop_no_odd_primes_p_q_spec`: `ε α^q + δ β^p ≠ 1` for all primes `p, q ≥ 5`.
-/

public import GaussianCatalan.PrimeBranches

@[expose] public section

namespace GaussianCatalan

open GInt IntUFD

/-! ## Section 1: Fast Quantifiers, `notNatPowCert` & Binary Exponentiation in `GInt` -/

def allBelow : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n + 1, f => f n && allBelow n f

theorem allBelow_sound : ∀ {n : Nat} {f : Nat → Bool},
    allBelow n f = true → ∀ r : Nat, r < n → f r = true
  | 0, _, _, _, hr => by omega
  | n + 1, f, h, r, hr => by
    unfold allBelow at h
    cases hfn : f n with
    | false => rw [hfn] at h; simp at h
    | true =>
      rw [hfn] at h; simp at h
      by_cases heq : r = n
      · subst heq; exact hfn
      · exact allBelow_sound h r (by omega)

def forAllNatCount : Nat → Int → (Int → Bool) → Bool
  | 0, _, _ => true
  | n + 1, cur, f => if f cur then forAllNatCount n (cur + 1) f else false

theorem forAllNatCount_sound : ∀ (n : Nat) (cur : Int) (f : Int → Bool),
    forAllNatCount n cur f = true → ∀ x : Int, cur ≤ x → x < cur + (n : Int) → f x = true
  | 0, _, _, _, _, hlo, hhi => by omega
  | n + 1, cur, f, h, x, hlo, hhi => by
    unfold forAllNatCount at h
    cases hfc : f cur with
    | false => rw [hfc] at h; simp at h
    | true =>
      rw [hfc] at h; simp at h
      by_cases heq : x = cur
      · subst heq; exact hfc
      · exact forAllNatCount_sound n (cur + 1) f h x (by omega) (by omega)

@[inline] def forAllInt (lo hi : Int) (f : Int → Bool) : Bool :=
  if hi < lo then true else forAllNatCount (hi - lo + 1).toNat lo f

theorem forAllInt_sound {lo hi : Int} {f : Int → Bool}
    (h : forAllInt lo hi f = true) {x : Int} (hlo : lo ≤ x) (hhi : x ≤ hi) :
    f x = true := by
  unfold forAllInt at h
  have hnot : ¬(hi < lo) := by omega
  simp only [hnot, ↓reduceIte] at h
  exact forAllNatCount_sound (hi - lo + 1).toNat lo f h x hlo (by omega)

theorem list_all_mem {α : Type} {p : α → Bool} :
    ∀ {xs : List α} {x : α}, xs.all p = true → x ∈ xs → p x = true
  | [], _, _, hmem => nomatch hmem
  | y :: ys, x, hall, hmem => by
    cases hpy : p y with
    | false => simp [List.all, hpy] at hall
    | true =>
      have htail_all : ys.all p = true := by simpa [List.all, hpy] using hall
      cases hmem with
      | head => exact hpy
      | tail _ hmem' => exact list_all_mem htail_all hmem'

def bitLenFuel : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | fuel + 1, n, acc =>
    if n == 0 then acc
    else if n ≥ 65536 then bitLenFuel fuel (n >>> 16) (acc + 16)
    else if n ≥ 256 then bitLenFuel fuel (n >>> 8) (acc + 8)
    else if n ≥ 16 then bitLenFuel fuel (n >>> 4) (acc + 4)
    else bitLenFuel fuel (n >>> 1) (acc + 1)

@[inline] def bitLen (n : Nat) : Nat := bitLenFuel 32 n 0

def rootSearchAux : Nat → Nat → Nat → Nat → Nat → Nat
  | 0, lo, _, _, _ => lo
  | fuel + 1, lo, hi, N, k =>
    if hi ≤ lo + 1 then
      if hi ^ k ≤ N then hi else lo
    else
      let mid := (lo + hi) / 2
      if mid ^ k ≤ N then rootSearchAux fuel mid hi N k
      else rootSearchAux fuel lo mid N k

/-- Untrusted integer `k`-th root floor finder (soundness verified by `notNatPowCert`). -/
def findRootFloor (N k : Nat) : Nat :=
  if N ≤ 1 || k == 0 then N
  else
    let b := bitLen N
    let q := b / k + 1
    let hi := 1 <<< q
    rootSearchAux (q + 4) 1 hi N k

/-- Universal `k`-th power rejection certificate: witnesses `r^k < N < (r + 1)^k`. -/
@[inline] def notNatPowCert (N k : Nat) : Bool :=
  let r := findRootFloor N k
  decide (r ^ k < N ∧ N < (r + 1) ^ k)

/-- **6-Line Kernel Soundness Theorem for `notNatPowCert`**:
    Never unfolds `findRootFloor`; holds unconditionally for all `N` and `k ≥ 1`. -/
theorem notNatPowCert_sound {N k : Nat} (_hk : 1 ≤ k) (hc : notNatPowCert N k = true) :
    ∀ x : Nat, x ^ k ≠ N := by
  unfold notNatPowCert at hc
  have hbounds : (findRootFloor N k) ^ k < N ∧ N < (findRootFloor N k + 1) ^ k :=
    of_decide_eq_true hc
  intro x hxk
  by_cases hle : x ≤ findRootFloor N k
  · have := Nat.pow_le_pow_left hle k; omega
  · have hge : findRootFloor N k + 1 ≤ x := by omega
    have := Nat.pow_le_pow_left hge k; omega

private theorem nat_pow_mod (x m : Nat) : ∀ k : Nat, (x ^ k) % m = ((x % m) ^ k) % m
  | 0 => rfl
  | k + 1 => by
    rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_mod (x ^ k) x m, nat_pow_mod x m k,
        Nat.mul_mod ((x % m) ^ k) (x % m) m, Nat.mod_mod x m]

private theorem badMod_reject_sound {m k : Nat} {bad : Nat → Bool}
    (hm : 0 < m)
    (hspec : allBelow m (fun r => !bad ((r ^ k) % m)) = true)
    {N : Nat} (hbad : bad (N % m) = true) :
    ∀ x : Nat, x ^ k ≠ N := by
  intro x hxk
  have hlt : x % m < m := Nat.mod_lt x hm
  have hok := allBelow_sound hspec (x % m) hlt
  rw [← nat_pow_mod x m k, hxk, hbad] at hok
  simp at hok

@[inline] def badMod11_5 (r : Nat) : Bool := ((0x403 : UInt64) >>> r.toUInt64) &&& 1 == 0
@[inline] def badMod31_5 (r : Nat) : Bool := ((0x46000063 : UInt64) >>> r.toUInt64) &&& 1 == 0
@[inline] def badMod41_5 (r : Nat) : Bool := ((0x1410800420b : UInt64) >>> r.toUInt64) &&& 1 == 0

private theorem badMod11_5_spec : allBelow 11 (fun r => !badMod11_5 ((r ^ 5) % 11)) = true := by decide
private theorem badMod31_5_spec : allBelow 31 (fun r => !badMod31_5 ((r ^ 5) % 31)) = true := by decide
private theorem badMod41_5_spec : allBelow 41 (fun r => !badMod41_5 ((r ^ 5) % 41)) = true := by decide

@[inline] def fastNotFifthPowNat (N : Nat) : Bool :=
  badMod11_5 (N % 11) ||
  badMod31_5 (N % 31) ||
  badMod41_5 (N % 41) ||
  notNatPowCert N 5

theorem fastNotFifthPowNat_sound {N : Nat} (hc : fastNotFifthPowNat N = true) :
    ∀ x : Nat, x ^ 5 ≠ N := by
  unfold fastNotFifthPowNat at hc
  by_cases h1 : badMod11_5 (N % 11) = true
  · exact badMod_reject_sound (by decide) badMod11_5_spec h1
  · by_cases h2 : badMod31_5 (N % 31) = true
    · exact badMod_reject_sound (by decide) badMod31_5_spec h2
    · by_cases h3 : badMod41_5 (N % 41) = true
      · exact badMod_reject_sound (by decide) badMod41_5_spec h3
      · have hcert : notNatPowCert N 5 = true := by
          simp [h1, h2, h3] at hc; exact hc
        exact notNatPowCert_sound (by decide) hcert

private theorem nat_cast_pow_fe (a : Nat) : ∀ m : Nat, (((a ^ m : Nat) : Int)) = (a : Int) ^ m
  | 0 => rfl
  | m + 1 => by rw [Nat.pow_succ, Int.pow_succ, ← nat_cast_pow_fe a m]; rfl

theorem gint_ne_signed_pow_of_norm_reject {w : GInt} {k : Nat}
    (hrej : ∀ x : Nat, x ^ k ≠ (norm w).toNat) :
    ∀ (s : Int) (γ : GInt), IsSign s → w ≠ ofInt s * (γ ^ k) := by
  intro s γ hs heq
  have hn_s : norm (ofInt s) = 1 := by
    rw [norm_ofInt]; rcases hs with rfl | rfl <;> rfl
  have hn_eq : norm w = (norm γ) ^ k := by
    rw [heq, norm_mul, hn_s, Int.one_mul, norm_pow]
  have hγ_cast : ((norm γ).toNat : Int) = norm γ := Int.toNat_of_nonneg (norm_nonneg γ)
  have hw_cast : ((norm w).toNat : Int) = norm w := Int.toNat_of_nonneg (norm_nonneg w)
  have hpow_cast : (((norm γ).toNat ^ k : Nat) : Int) = (norm γ) ^ k := by
    rw [nat_cast_pow_fe (norm γ).toNat k, hγ_cast]
  have hnat_eq : (norm γ).toNat ^ k = (norm w).toNat := by omega
  exact hrej (norm γ).toNat hnat_eq

@[inline] def fastPow5G (x : GInt) : GInt :=
  let x2 := x * x
  let x4 := x2 * x2
  x4 * x

theorem fastPow5G_eq (x : GInt) : fastPow5G x = x ^ (5 : Nat) := by
  unfold fastPow5G
  change (x * x) * (x * x) * x = ((((1 : GInt) * x) * x) * x) * x * x
  rw [one_mul]; apply ext <;> simp <;> grind

def fastPowGAux : Nat → GInt → GInt → Nat → GInt
  | 0, acc, _, _ => acc
  | fuel + 1, acc, base, k =>
    if k == 0 then acc
    else
      let acc' := if k % 2 == 1 then acc * base else acc
      fastPowGAux fuel acc' (base * base) (k / 2)

private theorem fastPowGAux_eq : ∀ (fuel : Nat) (acc base : GInt) (k : Nat),
    k < 2 ^ fuel → fastPowGAux fuel acc base k = acc * (base ^ k)
  | 0, acc, base, k, hk => by
    have hk0 : k = 0 := by have : 2 ^ 0 = 1 := rfl; omega
    subst hk0; unfold fastPowGAux; rw [pow_zero, mul_one]
  | fuel + 1, acc, base, k, hk => by
    unfold fastPowGAux
    by_cases hk0 : k = 0
    · subst hk0; simp [mul_one]
    · have hbeq : (k == 0) = false := beq_false_of_ne hk0
      rw [hbeq]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hhalf_lt : k / 2 < 2 ^ fuel := by rw [Nat.pow_succ] at hk; omega
      have ih := fastPowGAux_eq fuel (if k % 2 == 1 then acc * base else acc) (base * base) (k / 2) hhalf_lt
      rw [ih]
      have hsq_pow : (base * base) ^ (k / 2) = base ^ (2 * (k / 2)) := by
        rw [← pow_two, ← pow_mul base 2 (k / 2)]
      rw [hsq_pow]
      by_cases hodd : k % 2 = 1
      · have hb1 : (k % 2 == 1) = true := beq_iff_eq.mpr hodd
        rw [hb1]; simp only [↓reduceIte]
        have hk_decomp : k = 2 * (k / 2) + 1 := by omega
        conv => rhs; rw [hk_decomp]
        rw [pow_succ, mul_assoc, mul_comm base (base ^ (2 * (k / 2)))]
      · have hb0 : (k % 2 == 1) = false := beq_false_of_ne hodd
        rw [hb0]; simp only [Bool.false_eq_true, ↓reduceIte]
        have hk_decomp : k = 2 * (k / 2) := by omega
        conv => rhs; rw [hk_decomp]

@[inline] def fastPowG (x : GInt) (k : Nat) : GInt := fastPowGAux 8 1 x k

theorem fastPowG_eq {x : GInt} {k : Nat} (hk : k < 256) : fastPowG x k = x ^ k := by
  unfold fastPowG
  rw [fastPowGAux_eq 8 1 x k (by simpa using hk), one_mul]

/-! ## Section 2: Lattice Box, Shifted-One Norm Bounds, Modular & Valuation Helpers -/

theorem gint_box_of_norm_le {z : GInt} {M : Int} {L : Nat}
    (hnorm : norm z ≤ M)
    (hb : M < ((L : Int) + 1) * ((L : Int) + 1)) :
    -(L : Int) ≤ z.re ∧ z.re ≤ (L : Int) ∧
    -(L : Int) ≤ z.im ∧ z.im ≤ (L : Int) := by
  unfold norm at hnorm
  have h1 := int_sq_nonneg z.re
  have h2 := int_sq_nonneg z.im
  have hre_hi : z.re ≤ (L : Int) := by
    by_contra hgt
    have := int_sq_ge_of_ge (by omega : 0 ≤ (L : Int) + 1) (by omega : (L : Int) + 1 ≤ z.re)
    omega
  have hre_lo : -(L : Int) ≤ z.re := by
    by_contra hlt
    have := int_sq_ge_of_le_neg (a := (L : Int) + 1) (by omega) (by omega : z.re ≤ -((L : Int) + 1))
    omega
  have him_hi : z.im ≤ (L : Int) := by
    by_contra hgt
    have := int_sq_ge_of_ge (by omega : 0 ≤ (L : Int) + 1) (by omega : (L : Int) + 1 ≤ z.im)
    omega
  have him_lo : -(L : Int) ≤ z.im := by
    by_contra hlt
    have := int_sq_ge_of_le_neg (a := (L : Int) + 1) (by omega) (by omega : z.im ≤ -((L : Int) + 1))
    omega
  exact ⟨hre_lo, hre_hi, him_lo, him_hi⟩

theorem shifted_one_norm_ineq (z : GInt) :
    (norm z + 1 - norm (1 + z)) * (norm z + 1 - norm (1 + z)) ≤ 4 * norm z := by
  have hid : 4 * norm z - (norm z + 1 - norm (1 + z)) * (norm z + 1 - norm (1 + z)) =
      4 * (z.im * z.im) := by
    unfold norm; simp; grind
  have hb := int_sq_nonneg z.im
  omega

theorem norm_le_succ_sq_of_shifted_one {z : GInt} {S : Int}
    (hS : 0 ≤ S) (huz : norm (1 + z) ≤ S * S) :
    norm z ≤ (S + 1) * (S + 1) := by
  have hineq := shifted_one_norm_ineq z
  by_contra hgt
  let d := norm z - (S * S + 2 * S + 1)
  have hd1 : 1 ≤ d := by
    have : (S + 1) * (S + 1) = S * S + 2 * S + 1 := by grind
    omega
  have hNz_eq : norm z = S * S + 2 * S + 1 + d := by dsimp [d]; omega
  have hdiff_ge : 2 * S + 2 + d ≤ norm z + 1 - norm (1 + z) := by omega
  have hsq_ge : (2 * S + 2 + d) * (2 * S + 2 + d) ≤
      (norm z + 1 - norm (1 + z)) * (norm z + 1 - norm (1 + z)) :=
    int_sq_ge_of_ge (by omega) hdiff_ge
  have hpoly : ((2 * S + 2 + d) * (2 * S + 2 + d)) - (4 * (S * S + 2 * S + 1 + d)) =
      4 * S * d + d * d := by grind
  have hSd_nn : 0 ≤ 4 * S * d := by
    have hmul : 0 ≤ (4 * S) * d := Int.mul_nonneg (by omega) (by omega)
    have hid : 4 * S * d = (4 * S) * d := by grind
    omega
  have hdd_pos : 1 ≤ d * d := int_sq_ge_of_ge (by decide) hd1
  omega

theorem pred_sq_le_norm_of_shifted_one {z : GInt} {M : Int}
    (hM : 1 ≤ M) (hz : M * M ≤ norm z) :
    (M - 1) * (M - 1) ≤ norm (1 + z) := by
  have hineq := shifted_one_norm_ineq z
  by_contra hlt
  let d := norm z - M * M
  have hd0 : 0 ≤ d := by dsimp [d]; omega
  have hNz_eq : norm z = M * M + d := by dsimp [d]; omega
  have hm1_eq : (M - 1) * (M - 1) = M * M - 2 * M + 1 := by grind
  have hdiff_ge : 2 * M + 1 + d ≤ norm z + 1 - norm (1 + z) := by omega
  have hsq_ge : (2 * M + 1 + d) * (2 * M + 1 + d) ≤
      (norm z + 1 - norm (1 + z)) * (norm z + 1 - norm (1 + z)) :=
    int_sq_ge_of_ge (by omega) hdiff_ge
  have hpoly : ((2 * M + 1 + d) * (2 * M + 1 + d)) - (4 * (M * M + d)) =
      4 * M + 1 + (4 * M - 2) * d + d * d := by grind
  have hMd_nn : 0 ≤ (4 * M - 2) * d := Int.mul_nonneg (by omega) hd0
  have hdd_nn : 0 ≤ d * d := int_sq_nonneg d
  omega

theorem norm_pi2_pow (e : Nat) : norm (pi2 ^ e) = (2 : Int) ^ e := by
  rw [norm_pow, norm_pi2]

/-- For every `e ≥ 4` and `τ` with `1 ≤ norm τ`, `2^(e - 1) ≤ norm (1 + π₂^e · τ)`. -/
theorem pow2_pred_le_shifted_pi2 {e : Nat} {τ : GInt}
    (he : 4 ≤ e) (hτ : 1 ≤ norm τ) :
    (2 : Int) ^ (e - 1) ≤ norm ((1 : GInt) + (pi2 ^ e) * τ) := by
  have h2e_pos : (1 : Int) ≤ (2 : Int) ^ e := int_pow_ge_one (by decide) e
  have hnorm_ge : (2 : Int) ^ e ≤ norm ((pi2 ^ e) * τ) := by
    rw [norm_mul, norm_pi2_pow]
    have := Int.mul_le_mul_of_nonneg_left hτ (by omega : 0 ≤ (2 : Int) ^ e)
    omega
  by_cases hev : e % 2 = 0
  · obtain ⟨m1, hm1⟩ : ∃ m1 : Nat, e = 2 * (m1 + 1) := ⟨e / 2 - 1, by omega⟩
    have hm1_ge1 : 1 ≤ m1 := by omega
    let K := (2 : Int) ^ m1
    have hK_ge2 : 2 ≤ K := by
      dsimp [K]
      obtain ⟨d, rfl⟩ : ∃ d, m1 = 1 + d := ⟨m1 - 1, by omega⟩
      rw [int_pow_add]
      have hd1 := int_pow_ge_one (by decide : (1 : Int) ≤ 2) d
      have : (2 : Int) ^ (1 : Nat) = 2 := rfl
      rw [this]; omega
    let M := 2 * K
    have h2e_eq : (2 : Int) ^ e = M * M := by
      rw [hm1]
      have hexp : 2 * (m1 + 1) = (m1 + 1) + (m1 + 1) := by omega
      rw [hexp, int_pow_add, Int.pow_succ]
      dsimp [M, K]; grind
    have hpred := pred_sq_le_norm_of_shifted_one (M := M) (by omega) (by rw [← h2e_eq]; exact hnorm_ge)
    have h2em1 : (2 : Int) ^ (e - 1) = 2 * (K * K) := by
      have hexp : e - 1 = m1 + (m1 + 1) := by omega
      rw [hexp, int_pow_add, Int.pow_succ]
      dsimp [K]; grind
    have hgap : 2 * (K * K) ≤ (M - 1) * (M - 1) := by
      dsimp [M]
      have hid : (2 * K - 1) * (2 * K - 1) - 2 * (K * K) = (2 * K) * (K - 2) + 1 := by grind
      have hnn := Int.mul_nonneg (by omega : 0 ≤ 2 * K) (by omega : 0 ≤ K - 2)
      omega
    omega
  · obtain ⟨m, hm⟩ : ∃ m : Nat, e = 2 * m + 1 := ⟨e / 2, by omega⟩
    have hm_ge2 : 2 ≤ m := by omega
    let K := (2 : Int) ^ m
    have hK_ge4 : 4 ≤ K := by
      dsimp [K]
      obtain ⟨d, rfl⟩ : ∃ d, m = 2 + d := ⟨m - 2, by omega⟩
      rw [int_pow_add]
      have hd1 := int_pow_ge_one (by decide : (1 : Int) ≤ 2) d
      have : (2 : Int) ^ (2 : Nat) = 4 := rfl
      rw [this]; omega
    let M := K + 1
    have h2e_eq : (2 : Int) ^ e = 2 * (K * K) := by
      rw [hm]
      have hexp : 2 * m + 1 = (m + m) + 1 := by omega
      rw [hexp, Int.pow_succ, int_pow_add]
      dsimp [K]; grind
    have hMM_le : M * M ≤ (2 : Int) ^ e := by
      rw [h2e_eq]; dsimp [M]
      have hid : 2 * (K * K) - (K + 1) * (K + 1) = K * (K - 2) - 1 := by grind
      have hge := Int.mul_le_mul hK_ge4 (by omega : 2 ≤ K - 2) (by decide) (by omega)
      omega
    have hpred := pred_sq_le_norm_of_shifted_one (z := (pi2 ^ e) * τ) (M := M) (by omega) (by omega)
    have h2em1 : (2 : Int) ^ (e - 1) = K * K := by
      have hexp : e - 1 = m + m := by omega
      rw [hexp, int_pow_add]
    have hMm1 : (M - 1) * (M - 1) = K * K := by dsimp [M]; grind
    omega

/-! ### Modular Arithmetic `modG M z` in `GInt` -/

def modG (M : Int) (z : GInt) : GInt := ⟨z.re % M, z.im % M⟩

theorem ofInt_dvdG_iff (M : Int) (z : GInt) :
    (ofInt M ∣₉ z) ↔ (M ∣ z.re ∧ M ∣ z.im) := by
  constructor
  · rintro ⟨c, rfl⟩; exact ⟨⟨c.re, by simp⟩, ⟨c.im, by simp⟩⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    exact ⟨⟨a, b⟩, by apply ext <;> simp [ha, hb]⟩

theorem modG_congr_self (M : Int) (z : GInt) :
    ofInt M ∣₉ (z - modG M z) := by
  refine ⟨⟨z.re / M, z.im / M⟩, ?_⟩
  have hr := Int.mul_ediv_add_emod z.re M
  have hi := Int.mul_ediv_add_emod z.im M
  apply ext <;> simp [modG] <;> omega

theorem modG_eq_of_dvdG {M : Int} {x y : GInt} (_hM : 0 < M) (hd : ofInt M ∣₉ (x - y)) :
    modG M x = modG M y := by
  rcases (ofInt_dvdG_iff M (x - y)).mp hd with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  simp at ha hb
  have hx : x.re = y.re + a * M := by grind
  have hy : x.im = y.im + b * M := by grind
  unfold modG
  apply ext <;> simp [hx, hy, Int.add_mul_emod_self_right]

theorem dvdG_sub_add {d x1 x2 y1 y2 : GInt}
    (hx : d ∣₉ (x1 - x2)) (hy : d ∣₉ (y1 - y2)) :
    d ∣₉ ((x1 + y1) - (x2 + y2)) := by
  rcases hx with ⟨cx, hcx⟩
  rcases hy with ⟨cy, hcy⟩
  refine ⟨cx + cy, ?_⟩
  apply ext
  · have h1 := congrArg GInt.re hcx; have h2 := congrArg GInt.re hcy; simp at *; grind
  · have h1 := congrArg GInt.im hcx; have h2 := congrArg GInt.im hcy; simp at *; grind

theorem dvdG_sub_mul {d x1 x2 y1 y2 : GInt}
    (hx : d ∣₉ (x1 - x2)) (hy : d ∣₉ (y1 - y2)) :
    d ∣₉ ((x1 * y1) - (x2 * y2)) := by
  rcases hx with ⟨cx, hcx⟩
  rcases hy with ⟨cy, hcy⟩
  refine ⟨cx * y1 + x2 * cy, ?_⟩
  have hid : (x1 * y1) - (x2 * y2) = (x1 - x2) * y1 + x2 * (y1 - y2) := by
    apply ext <;> simp <;> grind
  rw [hid, hcx, hcy]
  apply ext <;> simp <;> grind

theorem dvdG_sub_pow {d x1 x2 : GInt} (hx : d ∣₉ (x1 - x2)) :
    ∀ k : Nat, d ∣₉ (x1 ^ k - x2 ^ k)
  | 0 => ⟨0, by rw [pow_zero, pow_zero, sub_self, mul_zero]⟩
  | k + 1 => by rw [pow_succ, pow_succ]; exact dvdG_sub_mul (dvdG_sub_pow hx k) hx

theorem modG_coords_nat {M : Nat} (hM : 0 < M) (z : GInt) :
    ∃ a b : Nat, a < M ∧ b < M ∧
      (z.re % (M : Int)).toNat = a ∧ (z.im % (M : Int)).toNat = b ∧
      modG (M : Int) z = ⟨(a : Int), (b : Int)⟩ := by
  have hMp : (0 : Int) < (M : Int) := by omega
  have hr0 : 0 ≤ z.re % (M : Int) := Int.emod_nonneg z.re (by omega)
  have hr1 : z.re % (M : Int) < (M : Int) := Int.emod_lt_of_pos z.re hMp
  have hi0 : 0 ≤ z.im % (M : Int) := Int.emod_nonneg z.im (by omega)
  have hi1 : z.im % (M : Int) < (M : Int) := Int.emod_lt_of_pos z.im hMp
  refine ⟨(z.re % (M : Int)).toNat, (z.im % (M : Int)).toNat, by omega, by omega, rfl, rfl, ?_⟩
  unfold modG; apply ext <;> simp <;> omega

/-! ### Exact `π₂`-Adic and `3`-Adic Power Extraction & Unique Valuation -/

theorem extract_prime_pow {ϖ : GInt} (hϖ : PrimeG ϖ) {z : GInt} (hz : z ≠ 0) :
    ∃ (k : Nat) (c : GInt), z = (ϖ ^ k) * c ∧ ¬(ϖ ∣₉ c) := by
  have hnorm_ge2 : 2 ≤ norm ϖ := norm_ge_two_of_nonunit hϖ.1 hϖ.2.1
  have wf : ∀ n : Nat, ∀ w : GInt, (norm w).toNat = n → w ≠ 0 →
      ∃ (k : Nat) (c : GInt), w = (ϖ ^ k) * c ∧ ¬(ϖ ∣₉ c) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro w hwn hw0
      by_cases hd : ϖ ∣₉ w
      · rcases hd with ⟨w1, hw1⟩
        have hw1_0 : w1 ≠ 0 := fun h0 => hw0 (by rw [hw1, h0, mul_zero])
        have hnw : norm w = norm ϖ * norm w1 := by rw [hw1, norm_mul]
        have hnw1_pos : 1 ≤ norm w1 := norm_pos hw1_0
        have h2mul : 2 * norm w1 ≤ norm ϖ * norm w1 :=
          Int.mul_le_mul_of_nonneg_right hnorm_ge2 (by omega)
        have hlt : (norm w1).toNat < n := by rw [← hwn]; omega
        obtain ⟨k, c, hkc, hnd⟩ := ih (norm w1).toNat hlt w1 rfl hw1_0
        refine ⟨k + 1, c, ?_, hnd⟩
        rw [hw1, hkc, pow_succ]
        apply ext <;> simp <;> grind
      · exact ⟨0, w, by rw [pow_zero, one_mul], hd⟩
  exact wf (norm z).toNat z rfl hz

theorem not_prime_dvd_mul {ϖ a b : GInt} (hϖ : PrimeG ϖ)
    (ha : ¬(ϖ ∣₉ a)) (hb : ¬(ϖ ∣₉ b)) : ¬(ϖ ∣₉ (a * b)) := by
  intro hd
  rcases hϖ.2.2 a b hd with h | h
  · exact ha h
  · exact hb h

theorem not_prime_dvd_pow {ϖ a : GInt} (hϖ : PrimeG ϖ) (ha : ¬(ϖ ∣₉ a)) :
    ∀ k : Nat, ¬(ϖ ∣₉ (a ^ k))
  | 0 => fun ⟨c, hc⟩ => hϖ.2.1 ⟨c, hc.symm⟩
  | k + 1 => by rw [pow_succ]; exact not_prime_dvd_mul hϖ (not_prime_dvd_pow hϖ ha k) ha

theorem prime_pow_valuation_unique {ϖ : GInt} (hϖ0 : ϖ ≠ 0) :
    ∀ (e1 e2 : Nat) {c1 c2 : GInt},
      ¬(ϖ ∣₉ c1) → ¬(ϖ ∣₉ c2) →
      (ϖ ^ e1) * c1 = (ϖ ^ e2) * c2 →
      e1 = e2 ∧ c1 = c2
  | 0, 0, _, _, _, _, heq => by rw [pow_zero, one_mul, one_mul] at heq; exact ⟨rfl, heq⟩
  | 0, e2 + 1, c1, c2, hc1, _, heq => by
    exfalso
    rw [pow_zero, one_mul, pow_succ] at heq
    exact hc1 ⟨(ϖ ^ e2) * c2, by rw [heq]; apply ext <;> simp <;> grind⟩
  | e1 + 1, 0, c1, c2, _, hc2, heq => by
    exfalso
    rw [pow_zero, one_mul, pow_succ] at heq
    exact hc2 ⟨(ϖ ^ e1) * c1, by rw [← heq]; apply ext <;> simp <;> grind⟩
  | e1 + 1, e2 + 1, c1, c2, hc1, hc2, heq => by
    have hrew : ϖ * ((ϖ ^ e1) * c1) = ϖ * ((ϖ ^ e2) * c2) := by
      rw [pow_succ, pow_succ] at heq
      have h1 : (ϖ ^ e1) * ϖ * c1 = ϖ * ((ϖ ^ e1) * c1) := by apply ext <;> simp <;> grind
      have h2 : (ϖ ^ e2) * ϖ * c2 = ϖ * ((ϖ ^ e2) * c2) := by apply ext <;> simp <;> grind
      rw [← h1, ← h2]; exact heq
    have hcancel := mul_left_cancel hϖ0 hrew
    have ⟨he, hc⟩ := prime_pow_valuation_unique hϖ0 e1 e2 hc1 hc2 hcancel
    exact ⟨by omega, hc⟩

/-! ### `CoverXGaussianSpec` Specialization Helpers -/

theorem primitiveSumG_of_eq_one {T1 T2 : GInt}
    (h1 : T1 ≠ 0) (h2 : T2 ≠ 0) (heq : T1 + T2 = 1) :
    PrimitiveSumG T1 T2 (-1) := by
  refine ⟨h1, h2, by decide, ?_, ?_, ?_, ?_⟩
  · exact ⟨1, 1, by rw [one_mul, one_mul, heq]⟩
  · exact ⟨0, -1, by rw [zero_mul, zero_add]; decide⟩
  · exact ⟨0, -1, by rw [zero_mul, zero_add]; decide⟩
  · rw [heq]; decide

theorem full3G_of_unit_mul_pow {u z : GInt} {m : Nat}
    (hu : IsUnitG u) (hz : z ≠ 0) (hm : 3 ≤ m) :
    Full3G (u * (z ^ m)) := by
  have hnu : norm u = 1 := (isUnitG_iff_norm_eq_one u).mp hu
  refine ⟨?_, ?_⟩
  · intro h0
    have : (norm z) ^ m = 0 := by
      have hn := congrArg norm h0; rw [norm_mul, hnu, Int.one_mul, norm_pow] at hn; exact hn
    have := int_pow_pos (norm_pos hz) m; omega
  · intro p hp hpd
    rcases hp.2.2 u (z ^ m) hpd with hpu | hpzm
    · exfalso
      rcases hpu with ⟨c, huc⟩
      exact hp.2.1 (isUnitG_of_mul_isUnitG_left (by rw [← huc]; exact hu))
    · obtain ⟨c, rfl⟩ := primeG_dvd_pow hp m hpzm
      obtain ⟨d, rfl⟩ : ∃ d, m = 3 + d := ⟨m - 3, by omega⟩
      refine ⟨u * ((p ^ d) * (c ^ (3 + d))), ?_⟩
      rw [mul_pow, pow_add p 3 d]
      apply ext <;> simp <;> grind

theorem full4G_of_unit_mul_pow {u z : GInt} {m : Nat}
    (hu : IsUnitG u) (hz : z ≠ 0) (hm : 4 ≤ m) :
    Full4G (u * (z ^ m)) := by
  have hnu : norm u = 1 := (isUnitG_iff_norm_eq_one u).mp hu
  refine ⟨?_, ?_⟩
  · intro h0
    have : (norm z) ^ m = 0 := by
      have hn := congrArg norm h0; rw [norm_mul, hnu, Int.one_mul, norm_pow] at hn; exact hn
    have := int_pow_pos (norm_pos hz) m; omega
  · intro p hp hpd
    rcases hp.2.2 u (z ^ m) hpd with hpu | hpzm
    · exfalso
      rcases hpu with ⟨c, huc⟩
      exact hp.2.1 (isUnitG_of_mul_isUnitG_left (by rw [← huc]; exact hu))
    · obtain ⟨c, rfl⟩ := primeG_dvd_pow hp m hpzm
      obtain ⟨d, rfl⟩ : ∃ d, m = 4 + d := ⟨m - 4, by omega⟩
      refine ⟨u * ((p ^ d) * (c ^ (4 + d))), ?_⟩
      rw [mul_pow, pow_add p 4 d]
      apply ext <;> simp <;> grind

theorem full4G_neg_one : Full4G (-1) := by
  refine ⟨by decide, ?_⟩
  intro p hp ⟨c, hc⟩
  exfalso
  exact hp.2.1 ⟨-c, by rw [mul_neg, ← hc]; decide⟩

theorem full3G_neg_one : Full3G (-1) := by
  refine ⟨by decide, ?_⟩
  intro p hp ⟨c, hc⟩
  exfalso
  exact hp.2.1 ⟨-c, by rw [mul_neg, ← hc]; decide⟩

theorem full4AwayPi2G_neg_one : Full4AwayPi2G (-1) := by
  refine ⟨by decide, ?_⟩
  intro p hp _ ⟨c, hc⟩
  exfalso
  exact hp.2.1 ⟨-c, by rw [mul_neg, ← hc]; decide⟩

theorem full4AwayPi2G_of_full4G {T : GInt} (h : Full4G T) : Full4AwayPi2G T :=
  ⟨h.1, fun p hp _ hpd => h.2 p hp hpd⟩

theorem full4AwayPi2G_of_neg_pi2_pow_mul_pow {e m : Nat} {z : GInt}
    (hz : z ≠ 0) (hm : 4 ≤ m) :
    Full4AwayPi2G (-((pi2 ^ e) * (z ^ m))) := by
  refine ⟨?_, ?_⟩
  · intro h0
    have : ((2 : Int) ^ e) * ((norm z) ^ m) = 0 := by
      have hn := congrArg norm h0
      rw [norm_neg, norm_mul, norm_pi2_pow, norm_pow] at hn; exact hn
    have h1 := int_pow_pos (by decide : (0 : Int) < 2) e
    have h2 := int_pow_pos (norm_pos hz) m
    rcases Int.mul_eq_zero.mp this with h | h <;> omega
  · intro p hp hnot_pi2 hpd
    have hpd' : p ∣₉ ((pi2 ^ e) * (z ^ m)) := by
      rcases hpd with ⟨c, hc⟩
      exact ⟨-c, by rw [mul_neg, ← hc, neg_neg]⟩
    rcases hp.2.2 (pi2 ^ e) (z ^ m) hpd' with hppi | hpzm
    · exfalso; exact hnot_pi2 (primeG_dvd_pow hp e hppi)
    · obtain ⟨c, rfl⟩ := primeG_dvd_pow hp m hpzm
      obtain ⟨d, rfl⟩ : ∃ d, m = 4 + d := ⟨m - 4, by omega⟩
      refine ⟨-((pi2 ^ e) * (p ^ d) * (c ^ (4 + d))), ?_⟩
      rw [mul_pow, pow_add p 4 d]
      apply ext <;> simp <;> grind

theorem full4G_of_neg_pi2_pow_mul_pow {e m : Nat} {z : GInt}
    (he : 4 ≤ e) (hz : z ≠ 0) (hm : 4 ≤ m) :
    Full4G (-((pi2 ^ e) * (z ^ m))) := by
  refine ⟨(full4AwayPi2G_of_neg_pi2_pow_mul_pow (e := e) hz hm).1, ?_⟩
  intro p hp hpd
  by_cases hppi2 : p ∣₉ pi2
  · rcases hppi2 with ⟨u, hpi2⟩
    rcases irreducibleG_pi2.2.2 p u hpi2 with hpu | hu
    · exfalso; exact hp.2.1 hpu
    · obtain ⟨d, rfl⟩ : ∃ d, e = 4 + d := ⟨e - 4, by omega⟩
      refine ⟨-((u ^ (4 : Nat)) * (pi2 ^ d) * (z ^ m)), ?_⟩
      rw [pow_add pi2 4 d, hpi2, mul_pow p u 4]
      apply ext <;> simp <;> grind
  · exact (full4AwayPi2G_of_neg_pi2_pow_mul_pow (e := e) hz hm).2 p hp hppi2 hpd

/-! ## Section 3: `{2, 5}` Solution Predicate, `FiniteGaussianSearchSpec` & Four Box Certificates -/

/-- Exact predicate characterizing the `16` signed solutions `(α, β) ∈ (Z[i] \ {0})²` to
    `ε α² + δ β⁵ = 1` arising from the ramification `2 = -i (1 + i)²` in `Z[i]`:
    - For `ε = +1`: `(±(1 + 2i))² + δ(δ(-1 + i))⁵ = (-3 + 4i) + (4 - 4i) = 1` and conjugate (`8` solutions).
    - For `ε = -1`: `-(±(2 - i))² + δ(δ(-1 + i))⁵ = (-3 + 4i) + (4 - 4i) = 1` and conjugate (`8` solutions). -/
def IsSigned25Sol (ε δ : Int) (α β : GInt) : Prop :=
  (ε = 1 ∧
   (((α = ⟨1, 2⟩ ∨ α = ⟨-1, -2⟩) ∧ β = ofInt δ * ⟨-1, 1⟩) ∨
    ((α = ⟨1, -2⟩ ∨ α = ⟨-1, 2⟩) ∧ β = ofInt δ * ⟨-1, -1⟩))) ∨
  (ε = -1 ∧
   (((α = ⟨2, -1⟩ ∨ α = ⟨-2, 1⟩) ∧ β = ofInt δ * ⟨-1, 1⟩) ∨
    ((α = ⟨2, 1⟩ ∨ α = ⟨-2, -1⟩) ∧ β = ofInt δ * ⟨-1, -1⟩)))

theorem isSigned25Sol_gives_eq {ε δ : Int} {α β : GInt}
    (hδ : IsSign δ) (h : IsSigned25Sol ε δ α β) :
    ofInt ε * (α ^ (2 : Nat)) + ofInt δ * (β ^ (5 : Nat)) = 1 := by
  rcases h with ⟨rfl, ⟨rfl | rfl, rfl⟩ | ⟨rfl | rfl, rfl⟩⟩ |
                ⟨rfl, ⟨rfl | rfl, rfl⟩ | ⟨rfl | rfl, rfl⟩⟩ <;>
    rcases hδ with rfl | rfl <;> decide

/-- Pure-`Prop` mathematical specification of the four bounded finite Gaussian lattice boxes
    to which all height-bounded branches reduce under `CoverXGaussianSpec`.
    Discharged via `native_decide` in `GaussianCatalan/VerifiedCertificates.lean`, and kept
    as an explicit parameter for `Solution.lean` so pure-kernel verification uses zero `Lean.ofReduceBool`. -/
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

/-! ### Prime Table `5 .. 103` & Sieve Verification -/

def primes5To103 : List Nat :=
  [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103]

private theorem primes_up_to_106_sieve :
    allBelow 106 (fun n =>
      decide (n < 5 ∨ 2 ∣ n ∨ 3 ∣ n ∨ 5 ∣ n ∨ 7 ∣ n ∨ n ∈ primes5To103)) = true := by
  decide

theorem prime_in_primes5To103_of_le105 {p : Nat}
    (hp : IsNatPrime p) (h5 : 5 ≤ p) (hle : p ≤ 105) : p ∈ primes5To103 := by
  have hsieve := of_decide_eq_true (allBelow_sound primes_up_to_106_sieve p (by omega))
  rcases hsieve with hlt5 | h2 | h3 | h5d | h7d | hmem
  · omega
  · exfalso; rcases hp.2 2 h2 with h | h <;> omega
  · exfalso; rcases hp.2 3 h3 with h | h <;> omega
  · rcases hp.2 5 h5d with h | h
    · omega
    · subst h; decide
  · rcases hp.2 7 h7d with h | h
    · omega
    · subst h; decide
  · exact hmem

private theorem primes5To103_le103_spec :
    primes5To103.all (fun p => decide (p ≤ 103)) = true := by decide

private theorem primes5To103_le13_spec :
    primes5To103.all (fun p => decide (17 ≤ p ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13)) = true := by decide

private theorem primes5To103_le22_spec :
    primes5To103.all (fun p =>
      decide (23 ≤ p ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19)) = true := by decide

/-! ### Box 1A Certificate: `{2, p}` with `e = k * p - 4 ≥ 3` -/

/-- `(p, k, e, maxG1, S, maxTau, L)` rows for `{2, p}` (`e = k * p - 4 ≥ 3`). -/
def box1aTable : List (Nat × Nat × Nat × Int × Int × Int × Nat) :=
  [(5, 2, 6, 2408995, 1553, 37733, 194),
   (5, 3, 11, 2408995, 1553, 1179, 34),
   (5, 4, 16, 2408995, 1553, 36, 6),
   (5, 5, 21, 2408995, 1553, 1, 1),
   (7, 1, 3, 289430, 538, 36315, 190),
   (7, 2, 10, 36178, 191, 36, 6),
   (11, 1, 7, 795, 29, 7, 2)]

private theorem box1aTable_spec :
    box1aTable.all (fun row =>
      let (p, k, e, maxG1, S, maxTau, L) := row
      let lim : Int := if e == 3 then (2 : Int) ^ (127 : Nat) else (2 : Int) ^ (106 : Nat)
      decide (p < 256 ∧ e < 256 ∧ e = k * p - 4 ∧ 0 ≤ S ∧ 0 ≤ maxG1 ∧ 0 ≤ maxTau ∧
              lim ≤ (maxG1 + 1) ^ p ∧ maxG1 ≤ S * S ∧
              (S + 1) * (S + 1) < ((2 : Int) ^ e) * (maxTau + 1) ∧
              maxTau < ((L : Int) + 1) * ((L : Int) + 1))) = true := by
  decide

def checkBox_2_p_ge3 : Bool :=
  box1aTable.all fun row =>
    let (p, _, e, maxG1, _, maxTau, L) := row
    let LI : Int := (L : Int)
    let pe := fastPowG pi2 e
    let twoE : Nat := 2 ^ e
    forAllInt (-LI) LI fun a =>
      forAllInt (-LI) LI fun b =>
        let nt := a * a + b * b
        if nt < 1 || nt > maxTau then true
        else
          let g1 : GInt := 1 + pe * ⟨a, b⟩
          if norm g1 > maxG1 then true
          else
            let diff := fastPowG g1 p - 1
            let nd := (norm diff).toNat
            if nd % twoE != 0 then true
            else notNatPowCert (nd / twoE) p

theorem box_2_p_ge3_of_cert (hCert : checkBox_2_p_ge3 = true) :
    ∀ (p k e : Nat) (τ γ2 : GInt),
      IsNatPrime p → 5 ≤ p → 1 ≤ k → e = k * p - 4 → 3 ≤ e →
      1 ≤ norm τ → γ2 ≠ 0 →
      (e = 3 → (norm ((1 : GInt) + (pi2 ^ e) * τ)) ^ p < (2 : Int) ^ (127 : Nat)) →
      (4 ≤ e → (norm ((1 : GInt) + (pi2 ^ e) * τ)) ^ p < (2 : Int) ^ (106 : Nat)) →
      ((1 : GInt) + (pi2 ^ e) * τ) ^ p - (pi2 ^ e) * (γ2 ^ p) ≠ 1 := by
  intro p k e τ γ2 hp h5 hk1 he_def he3 hτ1 _hγ2 hlim3 hlim4 heq
  let g1 : GInt := (1 : GInt) + (pi2 ^ e) * τ
  change e = 3 → (norm g1) ^ p < (2 : Int) ^ (127 : Nat) at hlim3
  change 4 ≤ e → (norm g1) ^ p < (2 : Int) ^ (106 : Nat) at hlim4
  -- Classify `(p, k)` into `box1aTable` (or kill `(13, 1)` directly):
  have hrow_or_13 :
      (p = 13 ∧ k = 1 ∧ e = 9) ∨
      ∃ (maxG1 S maxTau : Int) (L : Nat),
        (p, k, e, maxG1, S, maxTau, L) ∈ box1aTable := by
    by_cases he_eq3 : e = 3
    · have hkp7 : k * p = 7 := by omega
      have hk_eq1 : k = 1 := by
        by_cases hk2 : 2 ≤ k
        · have := Nat.mul_le_mul hk2 h5; omega
        · omega
      subst hk_eq1
      have hp7 : p = 7 := by omega
      subst hp7; subst he_eq3
      exact .inr ⟨289430, 538, 36315, 190, by decide⟩
    · have he4 : 4 ≤ e := by omega
      have hlt106 : (norm g1) ^ p < (2 : Int) ^ (106 : Nat) := hlim4 he4
      have hg1_ge : (2 : Int) ^ (e - 1) ≤ norm g1 := pow2_pred_le_shifted_pi2 he4 hτ1
      have h2pow_le : ((2 : Int) ^ (e - 1)) ^ p ≤ (norm g1) ^ p :=
        int_pow_ge_of_ge (by have := int_pow_ge_one (by decide : (1 : Int) ≤ 2) (e - 1); omega) hg1_ge p
      have hmul_pow : ∀ (a b : Nat), ((2 : Int) ^ a) ^ b = (2 : Int) ^ (a * b) := by
        intro a b; induction b with
        | zero => simp
        | succ j ih => rw [Int.pow_succ, ih, ← int_pow_add, Nat.mul_succ]
      rw [hmul_pow (e - 1) p] at h2pow_le
      have hexp_le105 : (e - 1) * p ≤ 105 := by
        by_contra hgt
        have h106 : 106 ≤ (e - 1) * p := by omega
        have h2_lt : (2 : Int) ^ ((e - 1) * p) < (2 : Int) ^ (106 : Nat) := by omega
        obtain ⟨d, hd⟩ : ∃ d, (e - 1) * p = 106 + d := ⟨(e - 1) * p - 106, by omega⟩
        rw [hd, int_pow_add] at h2_lt
        have hd1 := int_pow_ge_one (by decide : (1 : Int) ≤ 2) d
        have hpos106 := int_pow_pos (by decide : (0 : Int) < 2) 106
        have := Int.mul_le_mul_of_nonneg_left hd1 (by omega : 0 ≤ (2 : Int) ^ (106 : Nat))
        omega
      have hp_le13 : p ≤ 13 := by
        by_contra hgt13
        have hp14 : 14 ≤ p := by omega
        have he1_ge9 : 9 ≤ e - 1 := by
          have := Nat.mul_le_mul hk1 hp14; omega
        have := Nat.mul_le_mul he1_ge9 hp14; omega
      have hp_mem : p ∈ primes5To103 := prime_in_primes5To103_of_le105 hp h5 (by omega)
      have hp_4cases : p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 := by
        rcases of_decide_eq_true (list_all_mem (x := p) primes5To103_le13_spec hp_mem) with h17 | hc
        · omega
        · exact hc
      rcases hp_4cases with rfl | rfl | rfl | rfl
      · -- p = 5: e = 5k - 4 ≥ 4 ⇒ k ≥ 2, (5k - 5)*5 ≤ 105 ⇒ k ≤ 5
        have hk_cases : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
        rcases hk_cases with rfl | rfl | rfl | rfl
        · have he6 : e = 6 := (by omega); subst he6; exact .inr ⟨2408995, 1553, 37733, 194, by decide⟩
        · have he11 : e = 11 := (by omega); subst he11; exact .inr ⟨2408995, 1553, 1179, 34, by decide⟩
        · have he16 : e = 16 := (by omega); subst he16; exact .inr ⟨2408995, 1553, 36, 6, by decide⟩
        · have he21 : e = 21 := (by omega); subst he21; exact .inr ⟨2408995, 1553, 1, 1, by decide⟩
      · -- p = 7: e = 7k - 4 ≥ 4 ⇒ k = 2
        have hk2 : k = 2 := (by omega)
        subst hk2; have he10 : e = 10 := (by omega); subst he10
        exact .inr ⟨36178, 191, 36, 6, by decide⟩
      · -- p = 11: k = 1, e = 7
        have hk_eq1 : k = 1 := (by omega)
        subst hk_eq1; have he7 : e = 7 := (by omega); subst he7
        exact .inr ⟨795, 29, 7, 2, by decide⟩
      · -- p = 13: k = 1, e = 9
        have hk_eq1 : k = 1 := by omega
        have he9 : e = 9 := by omega
        exact .inl ⟨rfl, hk_eq1, he9⟩
  rcases hrow_or_13 with ⟨rfl, rfl, rfl⟩ | ⟨maxG1, S, maxTau, L, hmem⟩
  · -- (13, 1, 9): (norm g1)^13 < 2^106 ⇒ norm g1 ≤ 284 ≤ 17², while 2^9 * norm τ ≥ 512 > 18²!
    have hlt106 : (norm g1) ^ (13 : Nat) < (2 : Int) ^ (106 : Nat) := hlim4 (by decide)
    have hg1_le284 : norm g1 ≤ 284 := by
      by_contra hgt
      have hge := int_pow_ge_of_ge (by decide : (0 : Int) ≤ 285) (by omega : 285 ≤ norm g1) 13
      have h285 : (2 : Int) ^ (106 : Nat) ≤ (285 : Int) ^ (13 : Nat) := by decide
      omega
    have hle18 := norm_le_succ_sq_of_shifted_one (z := (pi2 ^ (9 : Nat)) * τ) (S := 17)
      (by decide) (by change norm g1 ≤ 17 * 17; omega)
    rw [norm_mul, norm_pi2_pow] at hle18
    have h29 : (2 : Int) ^ (9 : Nat) = 512 := by decide
    rw [h29] at hle18
    omega
  · -- Lookup row in `box1aTable`:
    have hspec := of_decide_eq_true (list_all_mem (x := (p, k, e, maxG1, S, maxTau, L)) box1aTable_spec hmem)
    rcases hspec with ⟨hp256, he256, _, hS0, hmaxG1_0, hmaxTau_0, hlim_maxG1, hmaxG1_S2, hS1_tau, htau_L⟩
    have hg1_pow_lt : (norm g1) ^ p < (if (e == 3) = true then (2 : Int) ^ (127 : Nat) else (2 : Int) ^ (106 : Nat)) := by
      by_cases he_is3 : e = 3
      · have hb3 : (e == 3) = true := beq_iff_eq.mpr he_is3
        rw [hb3]; simp only [↓reduceIte]; exact hlim3 he_is3
      · have hb3 : (e == 3) = false := beq_false_of_ne he_is3
        rw [hb3]; simp only [Bool.false_eq_true, ↓reduceIte]; exact hlim4 (by omega)
    have hg1_le_max : norm g1 ≤ maxG1 := by
      by_contra hgt
      have hge := int_pow_ge_of_ge (by omega : 0 ≤ maxG1 + 1) (by omega : maxG1 + 1 ≤ norm g1) p
      omega
    have hshift := norm_le_succ_sq_of_shifted_one (z := (pi2 ^ e) * τ) (S := S) hS0
      (by change norm g1 ≤ S * S; omega)
    rw [norm_mul, norm_pi2_pow] at hshift
    have hτ_le_max : norm τ ≤ maxTau := by
      by_contra hgt
      have h2e_nn : 0 ≤ (2 : Int) ^ e := by
        have := int_pow_pos (by decide : (0 : Int) < 2) e; omega
      have hmul := Int.mul_le_mul_of_nonneg_left (by omega : maxTau + 1 ≤ norm τ) h2e_nn
      omega
    have hbox := gint_box_of_norm_le hτ_le_max htau_L
    have hrow_ok := list_all_mem (x := (p, k, e, maxG1, S, maxTau, L)) hCert hmem
    have ha_ok := forAllInt_sound hrow_ok hbox.1 hbox.2.1
    have hb_ok := forAllInt_sound ha_ok hbox.2.2.1 hbox.2.2.2
    dsimp only at hb_ok
    have hnt_def : τ.re * τ.re + τ.im * τ.im = norm τ := rfl
    have hτ_eta : (⟨τ.re, τ.im⟩ : GInt) = τ := by apply ext <;> rfl
    have hc_tau : (decide (norm τ < 1) || decide (norm τ > maxTau)) = false := by
      cases c1 : decide (norm τ < 1) with
      | true => exfalso; have := of_decide_eq_true c1; omega
      | false =>
        cases c2 : decide (norm τ > maxTau) with
        | true => exfalso; have := of_decide_eq_true c2; omega
        | false => rfl
    rw [hnt_def, hc_tau] at hb_ok
    simp only [Bool.false_eq_true, ↓reduceIte] at hb_ok
    rw [hτ_eta, fastPowG_eq he256] at hb_ok
    change (if norm g1 > maxG1 then true else _) = true at hb_ok
    have hng1_not : ¬(norm g1 > maxG1) := by omega
    simp only [hng1_not, ↓reduceIte] at hb_ok
    rw [fastPowG_eq hp256] at hb_ok
    -- From `g1^p - pi2^e * γ2^p = 1`, we have `g1^p - 1 = pi2^e * γ2^p`:
    have hdiff_eq : g1 ^ p - 1 = (pi2 ^ e) * (γ2 ^ p) := by
      apply ext
      · have := congrArg GInt.re heq; simp [g1] at this ⊢; omega
      · have := congrArg GInt.im heq; simp [g1] at this ⊢; omega
    have hnorm_diff : (norm (g1 ^ p - 1)).toNat = (2 ^ e) * ((norm γ2).toNat ^ p) := by
      have hn := congrArg norm hdiff_eq
      rw [norm_mul, norm_pi2_pow, norm_pow] at hn
      have h1_cast : ((norm (g1 ^ p - 1)).toNat : Int) = norm (g1 ^ p - 1) :=
        Int.toNat_of_nonneg (norm_nonneg _)
      have h2_cast : ((norm γ2).toNat : Int) = norm γ2 :=
        Int.toNat_of_nonneg (norm_nonneg _)
      have h2e_cast : (((2 ^ e : Nat) : Int)) = (2 : Int) ^ e := by
        rw [nat_cast_pow_fe 2 e]; rfl
      have hp_cast : ((((norm γ2).toNat ^ p : Nat) : Int)) = (norm γ2) ^ p := by
        rw [nat_cast_pow_fe (norm γ2).toNat p, h2_cast]
      have hprod_cast : ((((2 ^ e) * ((norm γ2).toNat ^ p) : Nat) : Int)) =
          ((2 : Int) ^ e) * ((norm γ2) ^ p) := by
        change (((2 ^ e : Nat) : Int)) * ((((norm γ2).toNat ^ p : Nat) : Int)) = _
        rw [h2e_cast, hp_cast]
      omega
    have hmod0 : ((norm (g1 ^ p - 1)).toNat % (2 ^ e) != 0) = false := by
      rw [hnorm_diff, Nat.mul_mod_right]; rfl
    rw [hmod0] at hb_ok
    simp only [Bool.false_eq_true, ↓reduceIte] at hb_ok
    have hdiv_eq : (norm (g1 ^ p - 1)).toNat / (2 ^ e) = (norm γ2).toNat ^ p := by
      rw [hnorm_diff, Nat.mul_div_right _ (Nat.pow_pos (n := e) (by decide : 0 < 2))]
    exact notNatPowCert_sound (by omega : 1 ≤ p) hb_ok (norm γ2).toNat hdiv_eq.symm

/-! ### Box 1B Certificate: `(2, 5)` (`k = 1`, `Y⁵ + 1 = -π₂ γ₂⁵`) via `O(q²)` `F_{q²}` Bitsets -/

def nthU64 : List UInt64 → Nat → UInt64
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, n + 1 => nthU64 xs n

@[inline] def testBitSet (words : List UInt64) (idx : Nat) : Bool :=
  ((nthU64 words (idx / 64)) >>> (idx % 64).toUInt64) &&& 1 != 0

def pow5Set11 : List UInt64 := [0x840908c400084c03, 0x42400462120420]
def pow5Set19 : List UInt64 :=
  [0x12800160001fffff, 0x8104201088011200, 0x4030080901021020,
   0x2081081012020180, 0x9100221008410, 0x10000d00029]
def pow5Set31 : List UInt64 :=
  [0x93000032c6000063, 0x8102010210240240, 0x8e1100221980e701, 0x402cb4d01102040,
   0xa800900240201008, 0x506123121815000, 0x404048000480a024, 0x880022011002020,
   0x24040408080110, 0x1890c140480a0240, 0x8012002a00150309, 0x65a6804020100804,
   0x880110e204081181, 0x8100810301ce0310, 0x9800019604804810, 0x0]

def mask11_25 : List UInt64 :=
  [0x5c4, 0x109, 0x61, 0x205, 0x403, 0x91, 0x91, 0x403, 0x205, 0x61, 0x109]
def mask19_25 : List UInt64 :=
  [0x7ffff, 0x8611, 0x48992, 0x1da0, 0x3200c, 0x4108a, 0x14078, 0x32648, 0xa150, 0x2402c,
   0x2402c, 0xa150, 0x32648, 0x14078, 0x4108a, 0x3200c, 0x1da0, 0x48992, 0x8611]
def mask31_25 : List UInt64 :=
  [0x68808000, 0x5220101d, 0x23080951, 0x36812a0, 0x84b1181, 0x40002800, 0x10e6c80, 0x12206648,
   0x181608b, 0x4800800, 0x24400000, 0x8202000, 0x145240a8, 0x608000, 0x161c1840, 0x1402c047,
   0x1402c047, 0x161c1840, 0x608000, 0x145240a8, 0x8202000, 0x24400000, 0x4800800, 0x181608b,
   0x12206648, 0x10e6c80, 0x40002800, 0x84b1181, 0x36812a0, 0x23080951, 0x5220101d]

@[inline] def inFq2Set (q : Nat) (words : List UInt64) (z : GInt) : Bool :=
  testBitSet words (z.re.toNat * q + z.im.toNat)

@[inline] def badModFq2 (masks : List UInt64) (am bm : Nat) : Bool :=
  ((nthU64 masks bm) >>> am.toUInt64) &&& 1 == 0

private theorem pow5Set11_cover :
    allBelow 11 (fun x => allBelow 11 (fun y =>
      inFq2Set 11 pow5Set11 (modG 11 ((⟨(x : Int), (y : Int)⟩ : GInt) ^ (5 : Nat))))) = true := by decide

private theorem mask11_25_valid :
    allBelow 11 (fun b => allBelow 11 (fun a =>
      !(badModFq2 mask11_25 a b &&
        inFq2Set 11 pow5Set11 (modG 11 (ofInt 4 * ((⟨(a : Int), (b : Int)⟩ : GInt) ^ (5 : Nat) + 1)))))) = true := by decide

private theorem pow5Set19_cover :
    allBelow 19 (fun x => allBelow 19 (fun y =>
      inFq2Set 19 pow5Set19 (modG 19 ((⟨(x : Int), (y : Int)⟩ : GInt) ^ (5 : Nat))))) = true := by decide

private theorem mask19_25_valid :
    allBelow 19 (fun b => allBelow 19 (fun a =>
      !(badModFq2 mask19_25 a b &&
        inFq2Set 19 pow5Set19 (modG 19 (ofInt 4 * ((⟨(a : Int), (b : Int)⟩ : GInt) ^ (5 : Nat) + 1)))))) = true := by decide

private theorem pow5Set31_cover :
    allBelow 31 (fun x => allBelow 31 (fun y =>
      inFq2Set 31 pow5Set31 (modG 31 ((⟨(x : Int), (y : Int)⟩ : GInt) ^ (5 : Nat))))) = true := by decide

private theorem mask31_25_valid :
    allBelow 31 (fun b => allBelow 31 (fun a =>
      !(badModFq2 mask31_25 a b &&
        inFq2Set 31 pow5Set31 (modG 31 (ofInt 4 * ((⟨(a : Int), (b : Int)⟩ : GInt) ^ (5 : Nat) + 1)))))) = true := by decide

private theorem fq2_reject_25_sound {q : Nat} {powSet masks : List UInt64}
    (hq : 0 < q)
    (hcover : allBelow q (fun x => allBelow q (fun y =>
      inFq2Set q powSet (modG (q : Int) ((⟨(x : Int), (y : Int)⟩ : GInt) ^ (5 : Nat))))) = true)
    (hvalid : allBelow q (fun b => allBelow q (fun a =>
      !(badModFq2 masks a b &&
        inFq2Set q powSet (modG (q : Int) (ofInt 4 * ((⟨(a : Int), (b : Int)⟩ : GInt) ^ (5 : Nat) + 1)))))) = true)
    {Y X : GInt}
    (hbad : badModFq2 masks (Y.re % (q : Int)).toNat (Y.im % (q : Int)).toNat = true) :
    ofInt 4 * (Y ^ (5 : Nat) + 1) ≠ X ^ (5 : Nat) := by
  intro heq
  obtain ⟨am, bm, ham, hbm, hre_a, him_b, hY_mod⟩ := modG_coords_nat hq Y
  obtain ⟨xm, ym, hxm, hym, _, _, hX_mod⟩ := modG_coords_nat hq X
  rw [hre_a, him_b] at hbad
  have hdY : ofInt (q : Int) ∣₉ (Y - ⟨(am : Int), (bm : Int)⟩) := by
    rw [← hY_mod]; exact modG_congr_self (q : Int) Y
  have hdX : ofInt (q : Int) ∣₉ (X - ⟨(xm : Int), (ym : Int)⟩) := by
    rw [← hX_mod]; exact modG_congr_self (q : Int) X
  have hd_lhs : ofInt (q : Int) ∣₉
      (ofInt 4 * (Y ^ (5 : Nat) + 1) - ofInt 4 * ((⟨(am : Int), (bm : Int)⟩ : GInt) ^ (5 : Nat) + 1)) := by
    have h1 := dvdG_sub_pow hdY 5
    have h2 : ofInt (q : Int) ∣₉ ((Y ^ (5 : Nat) + 1) - ((⟨(am : Int), (bm : Int)⟩ : GInt) ^ (5 : Nat) + 1)) :=
      dvdG_sub_add h1 ⟨0, by rw [sub_self, mul_zero]⟩
    exact dvdG_sub_mul ⟨0, by rw [sub_self, mul_zero]⟩ h2
  have hd_rhs : ofInt (q : Int) ∣₉ (X ^ (5 : Nat) - (⟨(xm : Int), (ym : Int)⟩ : GInt) ^ (5 : Nat)) :=
    dvdG_sub_pow hdX 5
  have hmod_lhs := modG_eq_of_dvdG (by omega : (0 : Int) < (q : Int)) hd_lhs
  have hmod_rhs := modG_eq_of_dvdG (by omega : (0 : Int) < (q : Int)) hd_rhs
  rw [heq] at hmod_lhs
  have hmod_eq : modG (q : Int) (ofInt 4 * ((⟨(am : Int), (bm : Int)⟩ : GInt) ^ (5 : Nat) + 1)) =
      modG (q : Int) ((⟨(xm : Int), (ym : Int)⟩ : GInt) ^ (5 : Nat)) := by
    rw [← hmod_lhs, hmod_rhs]
  have hin : inFq2Set q powSet (modG (q : Int) ((⟨(xm : Int), (ym : Int)⟩ : GInt) ^ (5 : Nat))) = true :=
    allBelow_sound (allBelow_sound hcover xm hxm) ym hym
  rw [← hmod_eq] at hin
  have hnot := allBelow_sound (allBelow_sound hvalid bm hbm) am ham
  rw [hbad, hin] at hnot
  simp at hnot

def checkBox_2_5_k1 : Bool :=
  forAllInt 0 3326 fun jb =>
    let b : Int := 2 * jb + 1
    let rem : Nat := (44275338 - b * b).toNat
    let r : Nat := findRootFloor rem 2
    if decide (rem < (r + 1) * (r + 1)) then
      let jaMax : Int := ((r / 2 : Nat) : Int)
      let bm11 : Nat := (b % 11).toNat
      let bm19 : Nat := (b % 19).toNat
      let bm31 : Nat := (b % 31).toNat
      forAllInt (-jaMax) jaMax fun ja =>
        let a : Int := 2 * ja
        let ny : Int := a * a + b * b
        if ny < 2 || ny > 44275338 then true
        else
          let am11 : Nat := (a % 11).toNat
          if badModFq2 mask11_25 am11 bm11 then true
          else
            let am19 : Nat := (a % 19).toNat
            if badModFq2 mask19_25 am19 bm19 then true
            else
              let am31 : Nat := (a % 31).toNat
              if badModFq2 mask31_25 am31 bm31 then true
              else
                let y5 := fastPow5G ⟨a, b⟩
                let nt := (norm (y5 + 1)).toNat
                if nt % 2 != 0 then true
                else fastNotFifthPowNat (nt / 2)
    else false

theorem box_2_5_k1_of_cert (hCert : checkBox_2_5_k1 = true) :
    ∀ (Y γ2 : GInt),
      2 ≤ norm Y → norm Y ≤ 44275338 →
      Y.re % 2 = 0 → Y.im % 2 = 1 → 1 ≤ Y.im →
      γ2 ≠ 0 →
      Y ^ (5 : Nat) + 1 ≠ -(pi2 * (γ2 ^ (5 : Nat))) := by
  intro Y γ2 hny2 hny_max hre_ev him_odd him_ge1 _hγ2 heq
  have hbox := gint_box_of_norm_le hny_max (by decide : (44275338 : Int) < (6653 + 1) * (6653 + 1))
  have him_le6653 : Y.im ≤ 6653 := hbox.2.2.2
  let jb : Int := (Y.im - 1) / 2
  have hY_im : Y.im = 2 * jb + 1 := by dsimp [jb]; omega
  have hjb_lo : 0 ≤ jb := by dsimp [jb]; omega
  have hjb_hi : jb ≤ 3326 := by dsimp [jb]; omega
  have hjb_ok := forAllInt_sound hCert hjb_lo hjb_hi
  dsimp only at hjb_ok
  rw [← hY_im] at hjb_ok
  let rem : Nat := (44275338 - Y.im * Y.im).toNat
  let r : Nat := findRootFloor rem 2
  change (if decide (rem < (r + 1) * (r + 1)) = true then _ else false) = true at hjb_ok
  cases hrem_c : decide (rem < (r + 1) * (r + 1)) with
  | false => rw [hrem_c] at hjb_ok; simp at hjb_ok
  | true =>
    rw [hrem_c] at hjb_ok
    simp only [↓reduceIte] at hjb_ok
    have hrem_lt : rem < (r + 1) * (r + 1) := of_decide_eq_true hrem_c
    have hre2_le : Y.re * Y.re ≤ 44275338 - Y.im * Y.im := by
      unfold norm at hny_max; omega
    have hrem_cast : (rem : Int) = 44275338 - Y.im * Y.im := by
      dsimp [rem]; exact Int.toNat_of_nonneg (by have := int_sq_nonneg Y.re; omega)
    have hre2_lt : Y.re * Y.re < ((r : Int) + 1) * ((r : Int) + 1) := by
      have hc1 : (((r + 1) * (r + 1) : Nat) : Int) = ((r + 1 : Nat) : Int) * ((r + 1 : Nat) : Int) := rfl
      have hc2 : ((r + 1 : Nat) : Int) = (r : Int) + 1 := by omega
      have hlt_i : (rem : Int) < (((r + 1) * (r + 1) : Nat) : Int) := by omega
      rw [hc1, hc2] at hlt_i; omega
    have hre_hi : Y.re ≤ (r : Int) := by
      by_contra hgt
      have := int_sq_ge_of_ge (by omega : 0 ≤ (r : Int) + 1) (by omega : (r : Int) + 1 ≤ Y.re)
      omega
    have hre_lo : -(r : Int) ≤ Y.re := by
      by_contra hlt
      have := int_sq_ge_of_le_neg (a := (r : Int) + 1) (by omega) (by omega : Y.re ≤ -((r : Int) + 1))
      omega
    let ja : Int := Y.re / 2
    have hY_re : Y.re = 2 * ja := by dsimp [ja]; omega
    have hja_hi : ja ≤ ((r / 2 : Nat) : Int) := by dsimp [ja]; omega
    have hja_lo : -((r / 2 : Nat) : Int) ≤ ja := by dsimp [ja]; omega
    have hja_ok := forAllInt_sound hjb_ok hja_lo hja_hi
    rw [← hY_re] at hja_ok
    have hny_def : Y.re * Y.re + Y.im * Y.im = norm Y := rfl
    have hc_ny : (decide (norm Y < 2) || decide (norm Y > 44275338)) = false := by
      cases c1 : decide (norm Y < 2) with
      | true => exfalso; have := of_decide_eq_true c1; omega
      | false =>
        cases c2 : decide (norm Y > 44275338) with
        | true => exfalso; have := of_decide_eq_true c2; omega
        | false => rfl
    rw [hny_def, hc_ny] at hja_ok
    simp only [Bool.false_eq_true, ↓reduceIte] at hja_ok
    -- Multiply `Y^5 + 1 = -(pi2 * γ2^5)` by `4` to get `4 * (Y^5 + 1) = (pi2 * γ2)^5`:
    have h4eq : ofInt 4 * (Y ^ (5 : Nat) + 1) = (pi2 * γ2) ^ (5 : Nat) := by
      rw [heq, mul_pow]
      have hpi2_5 : pi2 ^ (5 : Nat) = ofInt 4 * (-pi2) := by decide
      rw [hpi2_5]
      apply ext <;> simp <;> grind
    cases hm11 : badModFq2 mask11_25 (Y.re % 11).toNat (Y.im % 11).toNat with
    | true => exact fq2_reject_25_sound (by decide) pow5Set11_cover mask11_25_valid hm11 h4eq
    | false =>
      rw [hm11] at hja_ok; simp only [Bool.false_eq_true, ↓reduceIte] at hja_ok
      cases hm19 : badModFq2 mask19_25 (Y.re % 19).toNat (Y.im % 19).toNat with
      | true => exact fq2_reject_25_sound (by decide) pow5Set19_cover mask19_25_valid hm19 h4eq
      | false =>
        rw [hm19] at hja_ok; simp only [Bool.false_eq_true, ↓reduceIte] at hja_ok
        cases hm31 : badModFq2 mask31_25 (Y.re % 31).toNat (Y.im % 31).toNat with
        | true => exact fq2_reject_25_sound (by decide) pow5Set31_cover mask31_25_valid hm31 h4eq
        | false =>
          rw [hm31] at hja_ok; simp only [Bool.false_eq_true, ↓reduceIte] at hja_ok
          have hY_eta : (⟨Y.re, Y.im⟩ : GInt) = Y := by apply ext <;> rfl
          rw [hY_eta, fastPow5G_eq] at hja_ok
          have hnt_eq : (norm (Y ^ (5 : Nat) + 1)).toNat = 2 * ((norm γ2).toNat ^ 5) := by
            have hn := congrArg norm heq
            rw [norm_neg, norm_mul, norm_pi2, norm_pow] at hn
            have h1_c : ((norm (Y ^ (5 : Nat) + 1)).toNat : Int) = norm (Y ^ (5 : Nat) + 1) :=
              Int.toNat_of_nonneg (norm_nonneg _)
            have h2_c : ((norm γ2).toNat : Int) = norm γ2 :=
              Int.toNat_of_nonneg (norm_nonneg _)
            have hp_c : ((((norm γ2).toNat ^ 5 : Nat) : Int)) = (norm γ2) ^ (5 : Nat) := by
              rw [nat_cast_pow_fe (norm γ2).toNat 5, h2_c]
            have hmul_c : (((2 * ((norm γ2).toNat ^ 5) : Nat) : Int)) = 2 * ((norm γ2) ^ (5 : Nat)) := by
              change (2 : Int) * ((((norm γ2).toNat ^ 5 : Nat) : Int)) = 2 * ((norm γ2) ^ (5 : Nat))
              rw [hp_c]
            omega
          have hmod2 : ((norm (Y ^ (5 : Nat) + 1)).toNat % 2 != 0) = false := by
            rw [hnt_eq, Nat.mul_mod_right]; rfl
          rw [hmod2] at hja_ok; simp only [Bool.false_eq_true, ↓reduceIte] at hja_ok
          have hdiv2 : (norm (Y ^ (5 : Nat) + 1)).toNat / 2 = (norm γ2).toNat ^ 5 := by
            rw [hnt_eq, Nat.mul_div_right _ (by decide : 0 < 2)]
          exact fastNotFifthPowNat_sound hja_ok (norm γ2).toNat hdiv2.symm

/-! ### Box 2 Certificate: `{3, p}` with `3 ∣₉ β` (`7,880` Lattice Points) -/

/-- `(p, k, e, maxG1, L)` rows for `{3, p}` (`e = k * p - 1 ≤ 21`). -/
def box2Table : List (Nat × Nat × Nat × Int × Nat) :=
  [(5, 1, 4, 2348, 48),
   (5, 2, 9, 260, 16),
   (5, 3, 14, 28, 5),
   (5, 4, 19, 3, 1),
   (7, 1, 6, 136, 11),
   (7, 2, 13, 15, 3),
   (7, 3, 20, 1, 1),
   (11, 1, 10, 10, 3),
   (11, 2, 21, 1, 1),
   (13, 1, 12, 5, 2),
   (17, 1, 16, 2, 1),
   (19, 1, 18, 1, 1)]

private theorem box2Table_spec :
    box2Table.all (fun row =>
      let (p, k, e, maxG1, L) := row
      decide (p < 256 ∧ e = k * p - 1 ∧ 0 ≤ maxG1 ∧
              21645278821 * 21645278821 < ((9 : Int) ^ e) * ((maxG1 + 1) ^ p) ∧
              maxG1 < ((L : Int) + 1) * ((L : Int) + 1))) = true := by
  decide

def checkBox_3_p_dvd3 : Bool :=
  box2Table.all fun row =>
    let (p, _, e, maxG1, L) := row
    let LI : Int := (L : Int)
    let scale : Int := (3 : Int) ^ (e - 1)
    forAllInt (-LI) LI fun a =>
      forAllInt (-LI) LI fun b =>
        let ng1 := a * a + b * b
        if ng1 < 1 || ng1 > maxG1 || (a % 3 == 0 && b % 3 == 0) then true
        else
          let g1p := fastPowG ⟨a, b⟩ p
          let q : GInt := ofInt scale * g1p
          let B : GInt := ofInt 3 * (q * q) + ofInt 3 * q + 1
          notNatPowCert (norm B).toNat p

theorem box_3_p_dvd3_of_cert (hCert : checkBox_3_p_dvd3 = true) :
    ∀ (p k e : Nat) (γ1 γ2 : GInt),
      IsNatPrime p → 5 ≤ p → 1 ≤ k → e = k * p - 1 → e ≤ 21 →
      ¬(ofInt 3 ∣₉ γ1) → γ1 ≠ 0 → γ2 ≠ 0 →
      ((9 : Int) ^ e) * ((norm γ1) ^ p) ≤ 21645278821 * 21645278821 →
      let q := ((ofInt 3) ^ (e - 1)) * (γ1 ^ p)
      ofInt 3 * (q ^ (2 : Nat)) + ofInt 3 * q + 1 ≠ γ2 ^ p := by
  intro p k e γ1 γ2 hp h5 hk1 he_def he21 hnot3 hγ1_nz _hγ2_nz hcap q heq
  have hkp22 : k * p ≤ 22 := by omega
  have hp_le22 : p ≤ 22 := by
    have := Nat.mul_le_mul hk1 (Nat.le_refl p); omega
  have hp_mem : p ∈ primes5To103 := prime_in_primes5To103_of_le105 hp h5 (by omega)
  have hrow : ∃ (maxG1 : Int) (L : Nat), (p, k, e, maxG1, L) ∈ box2Table := by
    have hp_cases : p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 := by
      rcases of_decide_eq_true (list_all_mem (x := p) primes5To103_le22_spec hp_mem) with h23 | hc
      · omega
      · exact hc
    rcases hp_cases with rfl | rfl | rfl | rfl | rfl | rfl
    · have hkc : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
      rcases hkc with rfl | rfl | rfl | rfl
      · have he : e = 4 := (by omega); subst he; exact ⟨2348, 48, by decide⟩
      · have he : e = 9 := (by omega); subst he; exact ⟨260, 16, by decide⟩
      · have he : e = 14 := (by omega); subst he; exact ⟨28, 5, by decide⟩
      · have he : e = 19 := (by omega); subst he; exact ⟨3, 1, by decide⟩
    · have hkc : k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases hkc with rfl | rfl | rfl
      · have he : e = 6 := (by omega); subst he; exact ⟨136, 11, by decide⟩
      · have he : e = 13 := (by omega); subst he; exact ⟨15, 3, by decide⟩
      · have he : e = 20 := (by omega); subst he; exact ⟨1, 1, by decide⟩
    · have hkc : k = 1 ∨ k = 2 := by omega
      rcases hkc with rfl | rfl
      · have he : e = 10 := (by omega); subst he; exact ⟨10, 3, by decide⟩
      · have he : e = 21 := (by omega); subst he; exact ⟨1, 1, by decide⟩
    · have hk_eq1 : k = 1 := (by omega)
      subst hk_eq1; have he : e = 12 := (by omega); subst he; exact ⟨5, 2, by decide⟩
    · have hk_eq1 : k = 1 := (by omega)
      subst hk_eq1; have he : e = 16 := (by omega); subst he; exact ⟨2, 1, by decide⟩
    · have hk_eq1 : k = 1 := (by omega)
      subst hk_eq1; have he : e = 18 := (by omega); subst he; exact ⟨1, 1, by decide⟩
  rcases hrow with ⟨maxG1, L, hmem⟩
  have hspec := of_decide_eq_true (list_all_mem (x := (p, k, e, maxG1, L)) box2Table_spec hmem)
  rcases hspec with ⟨hp256, _, hmax0, hcap_lt, hmax_L⟩
  have hng1_pos : 1 ≤ norm γ1 := norm_pos hγ1_nz
  have hng1_le : norm γ1 ≤ maxG1 := by
    by_contra hgt
    have hpow := int_pow_ge_of_ge (by omega : 0 ≤ maxG1 + 1) (by omega : maxG1 + 1 ≤ norm γ1) p
    have h9pos := int_pow_pos (by decide : (0 : Int) < 9) e
    have hmul := Int.mul_le_mul_of_nonneg_left hpow (by omega : 0 ≤ (9 : Int) ^ e)
    omega
  have hbox := gint_box_of_norm_le hng1_le hmax_L
  have hrow_ok := list_all_mem (x := (p, k, e, maxG1, L)) hCert hmem
  have ha_ok := forAllInt_sound hrow_ok hbox.1 hbox.2.1
  have hb_ok := forAllInt_sound ha_ok hbox.2.2.1 hbox.2.2.2
  dsimp only at hb_ok
  have hng1_def : γ1.re * γ1.re + γ1.im * γ1.im = norm γ1 := rfl
  have hnot3_b : ((γ1.re % 3 == 0) && (γ1.im % 3 == 0)) = false := by
    rw [three_dvd_iff] at hnot3
    cases c1 : (γ1.re % 3 == 0) with
    | false => rfl
    | true =>
      cases c2 : (γ1.im % 3 == 0) with
      | false => rfl
      | true =>
        exfalso; exact hnot3 ⟨beq_iff_eq.mp c1, beq_iff_eq.mp c2⟩
  have hc_g1 : ((decide (norm γ1 < 1) || decide (norm γ1 > maxG1)) ||
      ((γ1.re % 3 == 0) && (γ1.im % 3 == 0))) = false := by
    rw [hnot3_b]
    cases c1 : decide (norm γ1 < 1) with
    | true => exfalso; have := of_decide_eq_true c1; omega
    | false =>
      cases c2 : decide (norm γ1 > maxG1) with
      | true => exfalso; have := of_decide_eq_true c2; omega
      | false => rfl
  rw [hng1_def, hc_g1] at hb_ok
  simp only [Bool.false_eq_true, ↓reduceIte] at hb_ok
  have hγ1_eta : (⟨γ1.re, γ1.im⟩ : GInt) = γ1 := by apply ext <;> rfl
  rw [hγ1_eta, fastPowG_eq hp256, ofInt_pow 3 (e - 1)] at hb_ok
  have hq_sq : q * q = q ^ (2 : Nat) := (pow_two q).symm
  change notNatPowCert (norm (ofInt 3 * (q * q) + ofInt 3 * q + 1)).toNat p = true at hb_ok
  rw [hq_sq] at hb_ok
  have heq1 : ofInt 3 * (q ^ (2 : Nat)) + ofInt 3 * q + 1 = ofInt 1 * (γ2 ^ p) := by
    rw [show ofInt 1 = (1 : GInt) from rfl, one_mul]; exact heq
  exact gint_ne_signed_pow_of_norm_reject (notNatPowCert_sound (by omega) hb_ok) 1 γ2 (.inl rfl) heq1

/-! ### Box 3 Certificate: `{p, q}` with `5 ≤ p < q ≤ 103` (First-Quadrant Sieve) -/

def primeBox106Table : List (Nat × Int × Nat) :=
  [(7, 36178, 190), (11, 795, 28), (13, 284, 16), (17, 75, 8), (19, 47, 6),
   (23, 24, 4), (29, 12, 3), (31, 10, 3), (37, 7, 2), (41, 6, 2),
   (43, 5, 2), (47, 4, 2), (53, 3, 1), (59, 3, 1), (61, 3, 1),
   (67, 2, 1), (71, 2, 1), (73, 2, 1), (79, 2, 1), (83, 2, 1),
   (89, 2, 1), (97, 2, 1), (101, 2, 1), (103, 2, 1)]

private theorem primeBox106Table_spec :
    primeBox106Table.all (fun row =>
      let (q, maxN, L) := row
      decide (q < 256 ∧ 0 ≤ maxN ∧ (2 : Int) ^ (106 : Nat) ≤ (maxN + 1) ^ q ∧
              maxN < ((L : Int) + 1) * ((L : Int) + 1))) = true := by
  decide

private theorem lookup_primeBox106 {q : Nat} (hmem : q ∈ primes5To103) (hq7 : 7 ≤ q) :
    ∃ (maxN : Int) (L : Nat), (q, maxN, L) ∈ primeBox106Table := by
  unfold primes5To103 at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · omega
  · exact ⟨36178, 190, by decide⟩
  · exact ⟨795, 28, by decide⟩
  · exact ⟨284, 16, by decide⟩
  · exact ⟨75, 8, by decide⟩
  · exact ⟨47, 6, by decide⟩
  · exact ⟨24, 4, by decide⟩
  · exact ⟨12, 3, by decide⟩
  · exact ⟨10, 3, by decide⟩
  · exact ⟨7, 2, by decide⟩
  · exact ⟨6, 2, by decide⟩
  · exact ⟨5, 2, by decide⟩
  · exact ⟨4, 2, by decide⟩
  · exact ⟨3, 1, by decide⟩
  · exact ⟨3, 1, by decide⟩
  · exact ⟨3, 1, by decide⟩
  · exact ⟨2, 1, by decide⟩
  · exact ⟨2, 1, by decide⟩
  · exact ⟨2, 1, by decide⟩
  · exact ⟨2, 1, by decide⟩
  · exact ⟨2, 1, by decide⟩
  · exact ⟨2, 1, by decide⟩
  · exact ⟨2, 1, by decide⟩
  · exact ⟨2, 1, by decide⟩
  · exact ⟨2, 1, by decide⟩

def checkBox_q_p_lt : Bool :=
  primeBox106Table.all fun row =>
    let (q, maxN, L) := row
    let LI : Int := (L : Int)
    forAllInt 0 LI fun a =>
      forAllInt 0 LI fun b =>
        let na := a * a + b * b
        if na < 2 || na > maxN then true
        else
          let aq := fastPowG ⟨a, b⟩ q
          let nPlus := (norm (1 + aq)).toNat
          let nMinus := (norm (1 - aq)).toNat
          primes5To103.all fun p =>
            if p ≥ q then true
            else notNatPowCert nPlus p && notNatPowCert nMinus p

theorem box_q_p_lt_of_cert (hCert : checkBox_q_p_lt = true) :
    ∀ (p q : Nat) (ε δ : Int) (α β : GInt),
      IsNatPrime p → IsNatPrime q → 5 ≤ p → p < q → q ≤ 103 →
      IsSign ε → IsSign δ →
      2 ≤ norm α → (norm α) ^ q < (2 : Int) ^ (106 : Nat) →
      0 ≤ α.re → 0 ≤ α.im → β ≠ 0 →
      ofInt ε * (α ^ q) + ofInt δ * (β ^ p) ≠ 1 := by
  intro p q ε δ α β hp hq h5p hpq hq103 hε hδ hna2 hna106 hre0 him0 _hβ heq
  have hq7 : 7 ≤ q := by
    have : q ≠ 6 := fun h6 => by subst h6; rcases hq.2 2 ⟨3, rfl⟩ with h | h <;> omega
    omega
  have hq_mem : q ∈ primes5To103 := prime_in_primes5To103_of_le105 hq (by omega) (by omega)
  have hp_mem : p ∈ primes5To103 := prime_in_primes5To103_of_le105 hp h5p (by omega)
  obtain ⟨maxN, L, hmem⟩ := lookup_primeBox106 hq_mem hq7
  have hspec := of_decide_eq_true (list_all_mem (x := (q, maxN, L)) primeBox106Table_spec hmem)
  rcases hspec with ⟨hq256, hmax0, hmax_pow, hmax_L⟩
  have hna_le : norm α ≤ maxN := by
    by_contra hgt
    have := int_pow_ge_of_ge (by omega : 0 ≤ maxN + 1) (by omega : maxN + 1 ≤ norm α) q
    omega
  have hbox := gint_box_of_norm_le hna_le hmax_L
  have hrow_ok := list_all_mem (x := (q, maxN, L)) hCert hmem
  have ha_ok := forAllInt_sound hrow_ok hre0 hbox.2.1
  have hb_ok := forAllInt_sound ha_ok him0 hbox.2.2.2
  dsimp only at hb_ok
  have hna_def : α.re * α.re + α.im * α.im = norm α := rfl
  have hc_na : (decide (norm α < 2) || decide (norm α > maxN)) = false := by
    cases c1 : decide (norm α < 2) with
    | true => exfalso; have := of_decide_eq_true c1; omega
    | false =>
      cases c2 : decide (norm α > maxN) with
      | true => exfalso; have := of_decide_eq_true c2; omega
      | false => rfl
  rw [hna_def, hc_na] at hb_ok
  simp only [Bool.false_eq_true, ↓reduceIte] at hb_ok
  have hα_eta : (⟨α.re, α.im⟩ : GInt) = α := by apply ext <;> rfl
  rw [hα_eta, fastPowG_eq hq256] at hb_ok
  have hp_ok := list_all_mem hb_ok hp_mem
  have hnpge : ¬(p ≥ q) := by omega
  simp only [hnpge, ↓reduceIte] at hp_ok
  have hboth : notNatPowCert (norm (1 + α ^ q)).toNat p = true ∧
               notNatPowCert (norm (1 - α ^ q)).toNat p = true := by
    simpa [Bool.and_eq_true] using hp_ok
  have hw_cases : ofInt δ * (β ^ p) = 1 + α ^ q ∨
                  ofInt δ * (β ^ p) = 1 - α ^ q := by
    rcases hε with rfl | rfl
    · right
      apply ext
      · have := congrArg GInt.re heq; simp at this ⊢; omega
      · have := congrArg GInt.im heq; simp at this ⊢; omega
    · left
      apply ext
      · have := congrArg GInt.re heq; simp at this ⊢; omega
      · have := congrArg GInt.im heq; simp at this ⊢; omega
  rcases hw_cases with hw_p | hw_m
  · exact gint_ne_signed_pow_of_norm_reject (notNatPowCert_sound (by omega) hboth.1) δ β hδ hw_p.symm
  · exact gint_ne_signed_pow_of_norm_reject (notNatPowCert_sound (by omega) hboth.2) δ β hδ hw_m.symm

/-! ### Combined Executable Certificate Bundle -/

def checkAllFiniteGaussianBoxes : Bool :=
  checkBox_2_p_ge3 &&
  checkBox_2_5_k1 &&
  checkBox_3_p_dvd3 &&
  checkBox_q_p_lt

def FiniteGaussianSearchCert : Prop := checkAllFiniteGaussianBoxes = true

theorem finiteGaussianSearchSpec_of_cert (h : FiniteGaussianSearchCert) :
    FiniteGaussianSearchSpec := by
  unfold FiniteGaussianSearchCert checkAllFiniteGaussianBoxes at h
  have h' : ((checkBox_2_p_ge3 = true ∧ checkBox_2_5_k1 = true) ∧
      checkBox_3_p_dvd3 = true) ∧ checkBox_q_p_lt = true := by
    simpa [Bool.and_eq_true] using h
  rcases h' with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
  exact ⟨box_2_p_ge3_of_cert h1, box_2_5_k1_of_cert h2,
         box_3_p_dvd3_of_cert h3, box_q_p_lt_of_cert h4⟩

/-! ## Section 4: Complete Prime-Exponent Branch Theorems under `CoverXGaussianSpec` -/

theorem neg_isSign {s : Int} (hs : IsSign s) : IsSign (-s) := by
  rcases hs with rfl | rfl
  · exact .inr rfl
  · exact .inl rfl

/-! ### 4.1 Complete `{3, p}` Impossibility (`p ≥ 5` Prime) -/

/-- **Complete `{3, p}` Theorem**: Under `CoverXGaussianSpec` and `FiniteGaussianSearchSpec`,
    for every prime `p ≥ 5` and signs `ε, δ ∈ {±1}`, `ε α³ + δ β^p ≠ 1` in `Z[i] \ {0}`
    (`3 ∤ β` is proved unconditionally in `no_mixed_3_p_not_dvd3`, and `3 ∣ β` reduces to the
    `7,880`-point finite box `box_3_p_dvd3`). -/
theorem prop_no_mixed_3_p_spec
    (hATG : CoverXGaussianSpec) (hSpec : FiniteGaussianSearchSpec)
    {p : Nat} {ε δ : Int} {α β : GInt}
    (hp : IsNatPrime p) (h5 : 5 ≤ p) (hε : IsSign ε) (hδ : IsSign δ)
    (hα : α ≠ 0) (hβ : β ≠ 0) :
    ofInt ε * (α ^ (3 : Nat)) + ofInt δ * (β ^ p) ≠ 1 := by
  by_cases hd3 : ofInt 3 ∣₉ β
  · intro heq
    have hp_odd : p % 2 = 1 := prime_ge_five_odd hp h5
    -- Apply `CoverXGaussianSpec.bound_full3` to `(ε α³, δ β^p, -1)`:
    let T1 := ofInt ε * (α ^ (3 : Nat))
    let T2 := ofInt δ * (β ^ p)
    have hf1 : Full3G T1 := full3G_of_unit_mul_pow (isUnitG_ofInt_sign hε) hα (by decide)
    have hf2 : Full3G T2 := full3G_of_unit_mul_pow (isUnitG_ofInt_sign hδ) hβ (by omega)
    have hprim : PrimitiveSumG T1 T2 (-1) := primitiveSumG_of_eq_one hf1.1 hf2.1 heq
    have hb206 := (hATG.bound_full3 T1 T2 (-1) hprim hf1 hf2 full3G_neg_one ⟨-1, by decide⟩).1
    have hnorm_T1 : norm T1 = (norm α) ^ (3 : Nat) := by
      change norm (ofInt ε * (α ^ (3 : Nat))) = (norm α) ^ (3 : Nat)
      rw [norm_mul, (isUnitG_iff_norm_eq_one _).mp (isUnitG_ofInt_sign hε), Int.one_mul, norm_pow]
    rw [hnorm_T1] at hb206
    let ξ := ofInt ε * α
    let η := ofInt (-δ) * β
    have hnorm_ξ : norm ξ = norm α := by
      dsimp [ξ]; rw [norm_mul, (isUnitG_iff_norm_eq_one _).mp (isUnitG_ofInt_sign hε), Int.one_mul]
    have hξ_nz : ξ ≠ 0 := fun h0 => hα (by
      have := congrArg norm h0; rw [hnorm_ξ] at this; exact (norm_eq_zero_iff α).mp this)
    have hη_nz : η ≠ 0 := by
      intro h0
      rcases mul_eq_zero h0 with h1 | h2
      · rcases hδ with rfl | rfl <;> revert h1 <;> decide
      · exact hβ h2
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
    -- Extract exact 3-adic valuation `η = 3^k * η0` (`k ≥ 1`, `3 ∤ η0`):
    obtain ⟨k, η0, hη_eq, hnot3_η0⟩ := extract_prime_pow primeG_three hη_nz
    have hk1 : 1 ≤ k := by
      by_cases hk0 : k = 0
      · subst hk0; rw [pow_zero, one_mul] at hη_eq
        exfalso; apply hnot3_η0
        rcases hd3 with ⟨c, rfl⟩
        exact ⟨ofInt (-δ) * c, by rw [← hη_eq]; dsimp [η]; apply ext <;> simp <;> grind⟩
      · omega
    have hη_pow : η ^ p = ((ofInt 3) ^ (k * p)) * (η0 ^ p) := by
      rw [hη_eq, mul_pow, ← pow_mul]
    have h3_dvd_prod : ofInt 3 ∣₉ ((ξ - 1) * (ξ ^ (2 : Nat) + ξ + 1)) := by
      rw [hfac, hη_pow]
      obtain ⟨e, he⟩ : ∃ e, k * p = 1 + e := ⟨k * p - 1, by have := Nat.mul_le_mul hk1 h5; omega⟩
      rw [he, pow_add, pow_one]
      exact ⟨((ofInt 3) ^ e) * (η0 ^ p), by apply ext <;> simp <;> grind⟩
    have h3_dvd_A : ofInt 3 ∣₉ (ξ - 1) := by
      rcases primeG_three.2.2 (ξ - 1) (ξ ^ (2 : Nat) + ξ + 1) h3_dvd_prod with hA | hB
      · exact hA
      · have hid : (ξ - 1) ^ (2 : Nat) =
            (ξ ^ (2 : Nat) + ξ + 1) - ofInt 3 * ξ := by
          rw [pow_two, pow_two]; apply ext <;> simp <;> grind
        have hsq : ofInt 3 ∣₉ ((ξ - 1) ^ (2 : Nat)) := by
          rw [hid]; exact dvdG_sub hB ⟨ξ, rfl⟩
        exact primeG_dvd_pow primeG_three 2 hsq
    rcases h3_dvd_A with ⟨q0, hA_3q⟩
    have hξ_eq : ξ = 1 + ofInt 3 * q0 := by
      apply ext
      · have := congrArg GInt.re hA_3q; simp at this ⊢; omega
      · have := congrArg GInt.im hA_3q; simp at this ⊢; omega
    let B' : GInt := ofInt 3 * (q0 ^ (2 : Nat)) + ofInt 3 * q0 + 1
    have hB_eq : ξ ^ (2 : Nat) + ξ + 1 = ofInt 3 * B' := by
      change ξ ^ (2 : Nat) + ξ + 1 = ofInt 3 * (ofInt 3 * (q0 ^ (2 : Nat)) + ofInt 3 * q0 + 1)
      rw [hξ_eq, pow_two, pow_two]; apply ext <;> simp <;> grind
    have hnot3_B' : ¬(ofInt 3 ∣₉ B') := by
      intro hd
      have h31 : ofInt 3 ∣₉ (1 : GInt) := by
        have hid : (1 : GInt) = B' - ofInt 3 * (q0 ^ (2 : Nat) + q0) := by
          dsimp [B']; apply ext <;> simp <;> grind
        rw [hid]; exact dvdG_sub hd ⟨q0 ^ (2 : Nat) + q0, rfl⟩
      rw [three_dvd_iff] at h31; revert h31; decide
    let e : Nat := k * p - 1
    have he4 : 4 ≤ e := by have := Nat.mul_le_mul hk1 h5; omega
    have hkp_eq : k * p = e + 1 := by omega
    have hcancel_3 : (ξ - 1) * B' = ((ofInt 3) ^ e) * (η0 ^ p) := by
      apply mul_left_cancel (by decide : ofInt 3 ≠ 0)
      have hl : ofInt 3 * ((ξ - 1) * B') = (ξ - 1) * (ξ ^ (2 : Nat) + ξ + 1) := by
        rw [hB_eq]; apply ext <;> simp <;> grind
      have hr : ofInt 3 * (((ofInt 3) ^ e) * (η0 ^ p)) = ((ofInt 3) ^ (k * p)) * (η0 ^ p) := by
        rw [hkp_eq, pow_succ]; apply ext <;> simp <;> grind
      rw [hl, hr, ← hη_pow, hfac]
    have hηp_nz : η ^ p ≠ 0 := by
      intro h0; have : (norm η) ^ p = 0 := by rw [← norm_pow, h0]; rfl
      have := int_pow_pos (norm_pos hη_nz) p; omega
    have hA_nz : ξ - 1 ≠ 0 := fun h0 => hηp_nz (by rw [← hfac, h0, zero_mul])
    obtain ⟨e1, c1, hA_val, hnot3_c1⟩ := extract_prime_pow primeG_three hA_nz
    have hval_eq : ((ofInt 3) ^ e1) * (c1 * B') = ((ofInt 3) ^ e) * (η0 ^ p) := by
      have : ((ofInt 3) ^ e1) * (c1 * B') = (((ofInt 3) ^ e1) * c1) * B' := by
        apply ext <;> simp <;> grind
      rw [this, ← hA_val, hcancel_3]
    have ⟨he1_eq, hc1B⟩ := prime_pow_valuation_unique (by decide : ofInt 3 ≠ 0) e1 e
      (not_prime_dvd_mul primeG_three hnot3_c1 hnot3_B')
      (not_prime_dvd_pow primeG_three hnot3_η0 p) hval_eq
    subst he1_eq
    -- Bézout coprimality of `c1` and `B'` via `B' = (ξ - 1) * (q0 + 1) + 1`:
    have hcop_AB' : IsCoprimeG (ξ - 1) B' := by
      refine ⟨-(q0 + 1), 1, ?_⟩
      change -(q0 + 1) * (ξ - 1) + 1 * (ofInt 3 * (q0 ^ (2 : Nat)) + ofInt 3 * q0 + 1) = 1
      rw [hA_3q, pow_two]; apply ext <;> simp <;> grind
    have hcop_c1B' : IsCoprimeG c1 B' := by
      rw [isCoprimeG_iff_no_common_nonunit]
      intro d hdc1 hdB'
      exact (isCoprimeG_iff_no_common_nonunit _ _).mp hcop_AB' d
        (by rw [hA_val]; exact dvdG_mul_left _ hdc1) hdB'
    obtain ⟨u1, a1, u2, b1, hu1, hu2, hc1_pow, hB'_pow⟩ :=
      coprimeG_mul_eq_unit_mul_pow (by omega : 1 ≤ p) hcop_c1B' ⟨1, one_mul 1⟩ (by rw [one_mul]; exact hc1B)
    obtain ⟨v1, _, rfl⟩ := unit_is_odd_pow hu1 hp_odd
    obtain ⟨v2, _, rfl⟩ := unit_is_odd_pow hu2 hp_odd
    rw [← mul_pow] at hc1_pow hB'_pow
    let γ1 := v1 * a1
    let γ2 := v2 * b1
    change c1 = γ1 ^ p at hc1_pow
    change B' = γ2 ^ p at hB'_pow
    have hnot3_γ1 : ¬(ofInt 3 ∣₉ γ1) := fun hd =>
      hnot3_c1 (by rw [hc1_pow]; rcases hd with ⟨c, hc⟩; rw [hc, mul_pow]
                   obtain ⟨d, hd'⟩ : ∃ d, p = 1 + d := ⟨p - 1, by omega⟩
                   rw [hd', pow_add, pow_one]; exact ⟨(ofInt 3 ^ d) * (c ^ p), by apply ext <;> simp <;> grind⟩)
    have hγ1_nz : γ1 ≠ 0 := fun h0 => hnot3_γ1 ⟨0, by rw [h0, mul_zero]⟩
    have hγ2_nz : γ2 ≠ 0 := fun h0 => hnot3_B' (by
      rw [hB'_pow, h0]; cases p with | zero => omega | succ j => rw [pow_succ, mul_zero]; exact ⟨0, (mul_zero _).symm⟩)
    have hq0_eq : q0 = ((ofInt 3) ^ (e - 1)) * (γ1 ^ p) := by
      apply mul_left_cancel (by decide : ofInt 3 ≠ 0)
      rw [← hA_3q, hA_val, hc1_pow]
      have he_succ : e = (e - 1) + 1 := by omega
      conv => lhs; rw [he_succ, pow_succ]
      apply ext <;> simp <;> grind
    -- Deduce `(9^e) * N(γ1)^p ≤ 21645278821²` and `e ≤ 21` from `N(ξ)³ < 2^206`:
    have hξ_le_S2 : norm ξ ≤ 21645278820 * 21645278820 := by
      rw [hnorm_ξ]
      by_contra hgt
      have hge1 : 21645278820 * 21645278820 + 1 ≤ norm α := by omega
      have hcube := int_pow_ge_of_ge (by decide : (0 : Int) ≤ 21645278820 * 21645278820 + 1) hge1 3
      have h206 : (2 : Int) ^ (206 : Nat) ≤ (21645278820 * 21645278820 + 1) ^ (3 : Nat) := by decide
      omega
    have hξ_shift : ξ = 1 + ((ofInt 3) ^ e) * (γ1 ^ p) := by
      rw [← hc1_pow, ← hA_val]
      apply ext <;> simp <;> omega
    have hcap := norm_le_succ_sq_of_shifted_one (z := ((ofInt 3) ^ e) * (γ1 ^ p))
      (S := 21645278820) (by decide) (by rwa [← hξ_shift])
    have hnorm_3e : norm ((ofInt 3) ^ e) = (9 : Int) ^ e := by
      rw [norm_pow]; rfl
    rw [norm_mul, hnorm_3e, norm_pow] at hcap
    have h21_eq : (21645278820 : Int) + 1 = 21645278821 := rfl
    rw [h21_eq] at hcap
    have he_le21 : e ≤ 21 := by
      by_contra hgt21
      obtain ⟨d, hd⟩ : ∃ d, e = 22 + d := ⟨e - 22, by omega⟩
      have h9_22 : (9 : Int) ^ (22 : Nat) ≤ (9 : Int) ^ e := by
        rw [hd, int_pow_add]
        have hd1 := int_pow_ge_one (by decide : (1 : Int) ≤ 9) d
        have hp22 := int_pow_pos (by decide : (0 : Int) < 9) 22
        have := Int.mul_le_mul_of_nonneg_left hd1 (by omega : 0 ≤ (9 : Int) ^ (22 : Nat))
        omega
      have hg1p_1 : 1 ≤ (norm γ1) ^ p := int_pow_ge_one (norm_pos hγ1_nz) p
      have hmul := Int.mul_le_mul h9_22 hg1p_1 (by decide) (by have := int_pow_pos (by decide : (0 : Int) < 9) e; omega)
      have hbig : 21645278821 * 21645278821 < (9 : Int) ^ (22 : Nat) * 1 := by decide
      omega
    have hB'_form : ofInt 3 * ((q0) ^ (2 : Nat)) + ofInt 3 * q0 + 1 = γ2 ^ p := hB'_pow
    rw [hq0_eq] at hB'_form
    exact hSpec.box_3_p_dvd3 p k e γ1 γ2 hp h5 hk1 rfl he_le21 hnot3_γ1 hγ1_nz hγ2_nz hcap hB'_form
  · exact no_mixed_3_p_not_dvd3 hp h5 hε hδ hα hβ hd3

/-! ### 4.2 Complete `{2, p}` Classification (`p ≥ 5` Prime) -/

/-- Geometric sum `∑_{j=0}^{n-1} x^j` satisfying `(x - 1) * geomSumOneG x n = x^n - 1`. -/
def geomSumOneG (x : GInt) : Nat → GInt
  | 0 => 0
  | n + 1 => geomSumOneG x n + (x ^ n)

private theorem mul_geomSumOneG (x : GInt) :
    ∀ n : Nat, (x - 1) * geomSumOneG x n = x ^ n - 1
  | 0 => by simp [geomSumOneG, mul_zero, sub_self]
  | n + 1 => by
    unfold geomSumOneG
    rw [left_distrib, mul_geomSumOneG x n, pow_succ]
    apply ext <;> simp <;> grind

private theorem pi2_dvd_geomSumOneG_sub_nat {x : GInt} (hx : pi2 ∣₉ (x - 1)) :
    ∀ n : Nat, pi2 ∣₉ (geomSumOneG x n - ofInt (n : Int))
  | 0 => ⟨0, by apply ext <;> simp [geomSumOneG]⟩
  | n + 1 => by
    unfold geomSumOneG
    have ih := pi2_dvd_geomSumOneG_sub_nat hx n
    have hpow : pi2 ∣₉ (x ^ n - 1) := by
      have h1 : (1 : GInt) = (1 : GInt) ^ n := (one_pow n).symm
      rw [h1]; exact dvdG_sub_pow hx n
    have hsum := dvdG_sub_add ih hpow
    have hcast : ofInt ((n + 1 : Nat) : Int) = ofInt (n : Int) + 1 := by
      apply ext <;> simp <;> omega
    rw [hcast]
    exact hsum

/-- Modulo 4 parity lemma for Subbox 1B: if `¬(π₂ ∣₉ Y)` and `Y.re` is odd (`Y.im` even),
    then `4 ∣ norm (Y⁵ + 1)`. -/
private theorem mod4_odd_re_fifth_plus_one_spec :
    allBelow 4 (fun a => allBelow 4 (fun b =>
      decide (!(a % 2 == 1 && b % 2 == 0) ||
              (norm (((⟨(a : Int), (b : Int)⟩ : GInt) ^ (5 : Nat)) + 1)) % 4 == 0))) = true := by
  decide

private theorem even_re_odd_im_of_fifth_plus_one_eq_neg_pi2 {Y γ2 : GInt}
    (hoddY : ¬(pi2 ∣₉ Y)) (hodd2 : ¬(pi2 ∣₉ γ2))
    (heq : Y ^ (5 : Nat) + 1 = -(pi2 * (γ2 ^ (5 : Nat)))) :
    Y.re % 2 = 0 ∧ Y.im % 2 = 1 := by
  rw [pi2_dvd_iff] at hoddY hodd2
  have hnorm_γ2_odd : (norm γ2) % 2 = 1 := by
    unfold norm
    have hpar : γ2.re % 2 = 0 ∨ γ2.im % 2 = 0 := by omega
    rcases hpar with hr | hi
    · have hi1 : γ2.im % 2 = 1 ∨ γ2.im % 2 = -1 := by omega
      have h1 : (γ2.re * γ2.re) % 2 = 0 := by rw [Int.mul_emod, hr]; rfl
      have h2 : (γ2.im * γ2.im) % 2 = 1 := by
        rw [Int.mul_emod]; rcases hi1 with h | h <;> rw [h] <;> rfl
      omega
    · have hr1 : γ2.re % 2 = 1 ∨ γ2.re % 2 = -1 := by omega
      have h1 : (γ2.re * γ2.re) % 2 = 1 := by
        rw [Int.mul_emod]; rcases hr1 with h | h <;> rw [h] <;> rfl
      have h2 : (γ2.im * γ2.im) % 2 = 0 := by rw [Int.mul_emod, hi]; rfl
      omega
  have hpow5_odd : ((norm γ2) ^ (5 : Nat)) % 2 = 1 := by
    have : (norm γ2) ^ (5 : Nat) = (norm γ2) * ((norm γ2) * (norm γ2)) * ((norm γ2) * (norm γ2)) := by
      simp [Int.pow_succ]; grind
    rw [this]
    have hsq : ((norm γ2) * (norm γ2)) % 2 = 1 := by
      rw [Int.mul_emod, hnorm_γ2_odd]; rfl
    rw [Int.mul_emod, Int.mul_emod (norm γ2), hnorm_γ2_odd, hsq]; rfl
  have hnorm_mod4 : (norm (Y ^ (5 : Nat) + 1)) % 4 = 2 := by
    have hn := congrArg norm heq
    rw [norm_neg, norm_mul, norm_pi2, norm_pow] at hn
    generalize (norm γ2) ^ (5 : Nat) = P at hpow5_odd hn
    rw [hn]; omega
  by_cases hre_ev : Y.re % 2 = 0
  · exact ⟨hre_ev, by omega⟩
  · exfalso
    have him_ev : Y.im % 2 = 0 := by omega
    obtain ⟨a, b, ha4, hb4, _, _, hY4⟩ := modG_coords_nat (M := 4) (by decide) Y
    have hd4 : ofInt 4 ∣₉ (Y - ⟨(a : Int), (b : Int)⟩) := by
      rw [← hY4]; exact modG_congr_self 4 Y
    have hd4_5 : ofInt 4 ∣₉ ((Y ^ (5 : Nat) + 1) - ((⟨(a : Int), (b : Int)⟩ : GInt) ^ (5 : Nat) + 1)) :=
      dvdG_sub_add (dvdG_sub_pow hd4 5) ⟨0, by rw [sub_self, mul_zero]⟩
    rcases (ofInt_dvdG_iff 4 _).mp hd4_5 with ⟨⟨ca, hca⟩, ⟨cb, hcb⟩⟩
    rw [sub_re] at hca; rw [sub_im] at hcb
    have hre_diff : (Y ^ (5 : Nat) + 1).re = ((⟨(a : Int), (b : Int)⟩ : GInt) ^ (5 : Nat) + 1).re + 4 * ca := by omega
    have him_diff : (Y ^ (5 : Nat) + 1).im = ((⟨(a : Int), (b : Int)⟩ : GInt) ^ (5 : Nat) + 1).im + 4 * cb := by omega
    have hnorm_congr : (norm (Y ^ (5 : Nat) + 1)) % 4 =
        (norm (((⟨(a : Int), (b : Int)⟩ : GInt) ^ (5 : Nat)) + 1)) % 4 := by
      unfold norm
      rw [hre_diff, him_diff]
      generalize ((⟨(a : Int), (b : Int)⟩ : GInt) ^ (5 : Nat) + 1).re = R0
      generalize ((⟨(a : Int), (b : Int)⟩ : GInt) ^ (5 : Nat) + 1).im = I0
      have : (R0 + 4 * ca) * (R0 + 4 * ca) + (I0 + 4 * cb) * (I0 + 4 * cb) =
          (R0 * R0 + I0 * I0) + 4 * (2 * R0 * ca + 4 * ca * ca + 2 * I0 * cb + 4 * cb * cb) := by grind
      rw [this, Int.add_mul_emod_self_left]
    rcases (ofInt_dvdG_iff 4 _).mp hd4 with ⟨⟨qa, hqa⟩, ⟨qb, hqb⟩⟩
    rw [sub_re] at hqa; rw [sub_im] at hqb
    have hqa' : Y.re - (a : Int) = 4 * qa := hqa
    have hqb' : Y.im - (b : Int) = 4 * qb := hqb
    have ha_odd : (a % 2 == 1) = true := beq_iff_eq.mpr (by omega)
    have hb_even : (b % 2 == 0) = true := beq_iff_eq.mpr (by omega)
    have hok := of_decide_eq_true (allBelow_sound (allBelow_sound mod4_odd_re_fifth_plus_one_spec a ha4) b hb4)
    simp only [ha_odd, hb_even, Bool.and_self, Bool.not_true, Bool.false_or, beq_iff_eq] at hok
    rw [hnorm_mod4, hok] at hnorm_congr
    omega

/-- **Complete `{2, p}` Classification Theorem (`p ≥ 5` Prime)**:
    Under `CoverXGaussianSpec` and `FiniteGaussianSearchSpec`, for every prime `p ≥ 5`
    and signs `ε, δ ∈ {±1}`, `ε α² + δ β^p = 1` in `Z[i] \ {0}` holds if and only if
    `p = 5` and `IsSigned25Sol ε δ α β` (`16` signed solutions). -/
theorem prop_signed_2_p_spec
    (hATG : CoverXGaussianSpec) (hSpec : FiniteGaussianSearchSpec)
    {p : Nat} {ε δ : Int} {α β : GInt}
    (hp : IsNatPrime p) (h5 : 5 ≤ p) (hε : IsSign ε) (hδ : IsSign δ)
    (hα : α ≠ 0) (hβ : β ≠ 0) :
    ofInt ε * (α ^ (2 : Nat)) + ofInt δ * (β ^ p) = 1 ↔
      (p = 5 ∧ IsSigned25Sol ε δ α β) := by
  constructor
  · intro heq
    have hp_odd : p % 2 = 1 := prime_ge_five_odd hp h5
    let A : GInt := if ε = 1 then α else iu * α
    have hA_sq : A ^ (2 : Nat) = ofInt ε * (α ^ (2 : Nat)) := by
      rcases hε with rfl | rfl <;> (dsimp [A]; apply ext <;> simp [iu] <;> grind)
    have hA_nz : A ≠ 0 := by
      rcases hε with rfl | rfl
      · dsimp [A]; exact hα
      · dsimp [A]; intro h0; rcases mul_eq_zero h0 with h1 | h2
        · revert h1; decide
        · exact hα h2
    let η : GInt := ofInt (-δ) * β
    have hη_nz : η ≠ 0 := by
      dsimp [η]; intro h0; rcases mul_eq_zero h0 with h1 | h2
      · rcases hδ with rfl | rfl <;> revert h1 <;> decide
      · exact hβ h2
    have hβ_from_η : β = ofInt (-δ) * η := by
      dsimp [η]; rw [← mul_assoc, ← ofInt_mul]
      rcases hδ with rfl | rfl <;> exact (one_mul β).symm
    have hfac : (A - 1) * (A + 1) = η ^ p := by
      have h1 : (A - 1) * (A + 1) = A ^ (2 : Nat) - 1 := by
        rw [pow_two]; apply ext <;> simp <;> grind
      have hηp : η ^ p = -(ofInt δ * (β ^ p)) := by
        dsimp [η]
        obtain ⟨m, rfl⟩ : ∃ m, p = 2 * m + 1 := ⟨p / 2, by omega⟩
        rcases hδ with rfl | rfl
        · change (ofInt (-1) * β) ^ (2 * m + 1) = -(ofInt 1 * (β ^ (2 * m + 1)))
          rw [neg_one_mul, neg_pow_odd, show ofInt 1 = 1 from rfl, one_mul]
        · change (ofInt 1 * β) ^ (2 * m + 1) = -(ofInt (-1) * (β ^ (2 * m + 1)))
          rw [show ofInt 1 = 1 from rfl, one_mul, neg_one_mul, neg_neg]
      rw [h1, hA_sq, hηp]
      apply ext
      · have := congrArg GInt.re heq; simp at this ⊢; omega
      · have := congrArg GInt.im heq; simp at this ⊢; omega
    have hηp_nz : η ^ p ≠ 0 := by
      intro h0; have : (norm η) ^ p = 0 := by rw [← norm_pow, h0]; rfl
      have := int_pow_pos (norm_pos hη_nz) p; omega
    have hAm1_nz : A - 1 ≠ 0 := fun h0 => hηp_nz (by rw [← hfac, h0, zero_mul])
    have hAp1_nz : A + 1 ≠ 0 := fun h0 => hηp_nz (by rw [← hfac, h0, mul_zero])
    -- Split on `π₂ ∣₉ η` vs `¬(π₂ ∣₉ η)`:
    by_cases hpi2_η : pi2 ∣₉ η
    · -- `π₂ ∣₉ η`: extract `η = π₂^k * η0` (`k ≥ 1`, `π₂ ∤ η0`):
      obtain ⟨k, η0, hη_eq, hnot_pi2_η0⟩ := extract_prime_pow primeG_pi2 hη_nz
      have hk1 : 1 ≤ k := by
        by_cases hk0 : k = 0
        · subst hk0; rw [pow_zero, one_mul] at hη_eq; exact absurd hpi2_η (by rwa [hη_eq])
        · omega
      have hη_pow : η ^ p = (pi2 ^ (k * p)) * (η0 ^ p) := by
        rw [hη_eq, mul_pow, ← pow_mul]
      -- Show `2 ∣₉ (A - 1)` and `2 ∣₉ (A + 1)` since `v_{π₂}((A-1)(A+1)) = k*p ≥ 5`:
      obtain ⟨a1, c1, hAm1_v, hnd1⟩ := extract_prime_pow primeG_pi2 hAm1_nz
      obtain ⟨a2, c2, hAp1_v, hnd2⟩ := extract_prime_pow primeG_pi2 hAp1_nz
      have hprod_v : (pi2 ^ (a1 + a2)) * (c1 * c2) = (pi2 ^ (k * p)) * (η0 ^ p) := by
        rw [pow_add]
        have : (pi2 ^ a1) * (pi2 ^ a2) * (c1 * c2) = ((pi2 ^ a1) * c1) * ((pi2 ^ a2) * c2) := by
          apply ext <;> simp <;> grind
        rw [this, ← hAm1_v, ← hAp1_v, hfac, hη_pow]
      have ⟨ha_sum, _⟩ := prime_pow_valuation_unique (by decide : pi2 ≠ 0) (a1 + a2) (k * p)
        (not_prime_dvd_mul primeG_pi2 hnd1 hnd2)
        (not_prime_dvd_pow primeG_pi2 hnot_pi2_η0 p) hprod_v
      have hkp5 : 5 ≤ k * p := Nat.mul_le_mul hk1 h5
      have h2_dvd_Am1 : ofInt 2 ∣₉ (A - 1) := by
        have hpi2_2 : (pi2 ^ (2 : Nat)) ∣₉ (A - 1) := by
          by_cases ha1_2 : 2 ≤ a1
          · obtain ⟨d, rfl⟩ : ∃ d, a1 = 2 + d := ⟨a1 - 2, by omega⟩
            rw [hAm1_v, pow_add]; exact ⟨(pi2 ^ d) * c1, by apply ext <;> simp <;> grind⟩
          · have ha2_2 : 2 ≤ a2 := by omega
            obtain ⟨d, rfl⟩ : ∃ d, a2 = 2 + d := ⟨a2 - 2, by omega⟩
            have hp2_Ap1 : (pi2 ^ (2 : Nat)) ∣₉ (A + 1) := by
              rw [hAp1_v, pow_add]; exact ⟨(pi2 ^ d) * c2, by apply ext <;> simp <;> grind⟩
            have hid : A - 1 = (A + 1) - (pi2 ^ (2 : Nat)) * (-iu) := by
              apply ext <;> simp [pi2, iu] <;> omega
            rw [hid]; exact dvdG_sub hp2_Ap1 ⟨-iu, rfl⟩
        exact dvdG_trans ⟨iu, by decide⟩ hpi2_2
      rcases h2_dvd_Am1 with ⟨B1, hAm1_2B1⟩
      let B2 : GInt := B1 + 1
      have hAp1_2B2 : A + 1 = ofInt 2 * B2 := by
        dsimp [B2]
        apply ext
        · have := congrArg GInt.re hAm1_2B1; simp at this ⊢; omega
        · have := congrArg GInt.im hAm1_2B1; simp at this ⊢; omega
      let e : Nat := k * p - 4
      have he1 : 1 ≤ e := by omega
      have hB1B2 : B1 * B2 = (-(pi2 ^ e)) * (η0 ^ p) := by
        apply mul_left_cancel (by decide : ofInt 4 ≠ 0)
        have hl : ofInt 4 * (B1 * B2) = (A - 1) * (A + 1) := by
          rw [hAm1_2B1, hAp1_2B2]; apply ext <;> simp <;> grind
        have hkp4 : k * p = 4 + e := by omega
        have hr : ofInt 4 * ((-(pi2 ^ e)) * (η0 ^ p)) = (pi2 ^ (k * p)) * (η0 ^ p) := by
          rw [hkp4, pow_add, pi2_pow_four]; apply ext <;> simp <;> grind
        rw [hl, hr, ← hη_pow, hfac]
      have hB1_nz : B1 ≠ 0 := fun h0 => hAm1_nz (by rw [hAm1_2B1, h0, mul_zero])
      have hB2_nz : B2 ≠ 0 := fun h0 => hAp1_nz (by rw [hAp1_2B2, h0, mul_zero])
      -- Unify `π₂ ∣₉ B1` and `π₂ ∣₉ B2` into `γ1^p - π₂^e * γ2^p = 1`:
      have hunify : ∃ γ1 γ2 : GInt,
          ¬(pi2 ∣₉ γ1) ∧ ¬(pi2 ∣₉ γ2) ∧ γ1 ≠ 0 ∧ γ2 ≠ 0 ∧
          γ1 ^ p - (pi2 ^ e) * (γ2 ^ p) = 1 ∧
          (A = ofInt 2 * (γ1 ^ p) - 1 ∨ A = -(ofInt 2 * (γ1 ^ p) - 1)) ∧
          η0 = -(γ1 * γ2) := by
        have hpi2_B1B2 : pi2 ∣₉ (B1 * B2) := by
          rw [hB1B2]
          obtain ⟨d, hd⟩ : ∃ d, e = 1 + d := ⟨e - 1, by omega⟩
          rw [hd, pow_add, pow_one]
          exact ⟨-((pi2 ^ d) * (η0 ^ p)), by apply ext <;> simp <;> grind⟩
        rcases primeG_pi2.2.2 B1 B2 hpi2_B1B2 with hpi_B1 | hpi_B2
        · -- Subcase 2a: `π₂ ∣₉ B1`, so `¬(π₂ ∣₉ B2)`
          have hnot_B2 : ¬(pi2 ∣₉ B2) := fun hd =>
            primeG_pi2.2.1 (by
              have h1 : pi2 ∣₉ (1 : GInt) := by
                have hid : (1 : GInt) = B2 - B1 := by dsimp [B2]; apply ext <;> simp <;> omega
                rw [hid]; exact dvdG_sub hd hpi_B1
              rcases h1 with ⟨v, hv⟩; exact ⟨v, hv.symm⟩)
          obtain ⟨e1, d1, hB1_v, hnd_d1⟩ := extract_prime_pow primeG_pi2 hB1_nz
          have hv : (pi2 ^ e1) * (d1 * B2) = (pi2 ^ e) * (-(η0 ^ p)) := by
            have hl : (pi2 ^ e1) * (d1 * B2) = ((pi2 ^ e1) * d1) * B2 := by apply ext <;> simp <;> grind
            have hr : (pi2 ^ e) * (-(η0 ^ p)) = (-(pi2 ^ e)) * (η0 ^ p) := by apply ext <;> simp <;> grind
            rw [hl, hr, ← hB1_v, hB1B2]
          have hnot_neg_η0p : ¬(pi2 ∣₉ (-(η0 ^ p))) := fun hd =>
            not_prime_dvd_pow primeG_pi2 hnot_pi2_η0 p (by
              rcases hd with ⟨c, hc⟩; exact ⟨-c, by rw [mul_neg, ← hc, neg_neg]⟩)
          have ⟨he1_eq, hd1B2⟩ := prime_pow_valuation_unique (by decide : pi2 ≠ 0) e1 e
            (not_prime_dvd_mul primeG_pi2 hnd_d1 hnot_B2) hnot_neg_η0p hv
          subst he1_eq
          have hcop : IsCoprimeG d1 B2 := by
            refine ⟨-(pi2 ^ e), 1, ?_⟩
            dsimp [B2]; rw [hB1_v]; apply ext <;> simp <;> grind
          obtain ⟨u1, x1, u2, x2, hu1, hu2, hd1_p, hB2_p⟩ :=
            coprimeG_mul_eq_unit_mul_pow (by omega : 1 ≤ p) hcop
              ⟨(-1 : GInt), (by decide : (-1 : GInt) * (-1 : GInt) = 1)⟩
              (by rw [show (-1 : GInt) = ofInt (-1) from rfl, neg_one_mul]; exact hd1B2)
          obtain ⟨v1, _, rfl⟩ := unit_is_odd_pow hu1 hp_odd
          obtain ⟨v2, _, rfl⟩ := unit_is_odd_pow hu2 hp_odd
          rw [← mul_pow] at hd1_p hB2_p
          let γ2 := v1 * x1
          let γ1 := v2 * x2
          change d1 = γ2 ^ p at hd1_p
          change B2 = γ1 ^ p at hB2_p
          have hnd_γ1 : ¬(pi2 ∣₉ γ1) := fun hd => hnot_B2 (by
            rw [hB2_p]; rcases hd with ⟨c, hc⟩; rw [hc, mul_pow]
            obtain ⟨d, hd'⟩ : ∃ d, p = 1 + d := ⟨p - 1, by omega⟩
            rw [hd', pow_add, pow_one]; exact ⟨(pi2 ^ d) * (c ^ p), by apply ext <;> simp <;> grind⟩)
          have hnd_γ2 : ¬(pi2 ∣₉ γ2) := fun hd => hnd_d1 (by
            rw [hd1_p]; rcases hd with ⟨c, hc⟩; rw [hc, mul_pow]
            obtain ⟨d, hd'⟩ : ∃ d, p = 1 + d := ⟨p - 1, by omega⟩
            rw [hd', pow_add, pow_one]; exact ⟨(pi2 ^ d) * (c ^ p), by apply ext <;> simp <;> grind⟩)
          have hγ1_nz : γ1 ≠ 0 := fun h0 => hnd_γ1 ⟨0, by rw [h0, mul_zero]⟩
          have hγ2_nz : γ2 ≠ 0 := fun h0 => hnd_γ2 ⟨0, by rw [h0, mul_zero]⟩
          refine ⟨γ1, γ2, hnd_γ1, hnd_γ2, hγ1_nz, hγ2_nz, ?_, .inl ?_, ?_⟩
          · rw [← hB2_p, ← hd1_p, ← hB1_v]; dsimp [B2]; apply ext <;> simp <;> omega
          · rw [← hB2_p]
            apply ext
            · have := congrArg GInt.re hAp1_2B2; simp at this ⊢; omega
            · have := congrArg GInt.im hAp1_2B2; simp at this ⊢; omega
          · apply (pow_inj_odd hp_odd ?_).symm
            obtain ⟨m, rfl⟩ : ∃ m, p = 2 * m + 1 := ⟨p / 2, by omega⟩
            rw [neg_pow_odd (γ1 * γ2) m, mul_pow, mul_comm (γ1 ^ (2 * m + 1)), ← hd1_p, ← hB2_p, hd1B2, neg_neg]
        · -- Subcase 2b: `π₂ ∣₉ B2`, so `¬(π₂ ∣₉ B1)`
          have hnot_B1 : ¬(pi2 ∣₉ B1) := fun hd =>
            primeG_pi2.2.1 (by
              have h1 : pi2 ∣₉ (1 : GInt) := by
                have hid : (1 : GInt) = B2 - B1 := by dsimp [B2]; apply ext <;> simp <;> omega
                rw [hid]; exact dvdG_sub hpi_B2 hd
              rcases h1 with ⟨v, hv⟩; exact ⟨v, hv.symm⟩)
          obtain ⟨e2, d2, hB2_v, hnd_d2⟩ := extract_prime_pow primeG_pi2 hB2_nz
          have hv : (pi2 ^ e2) * (B1 * d2) = (pi2 ^ e) * (-(η0 ^ p)) := by
            have hl : (pi2 ^ e2) * (B1 * d2) = B1 * ((pi2 ^ e2) * d2) := by apply ext <;> simp <;> grind
            have hr : (pi2 ^ e) * (-(η0 ^ p)) = (-(pi2 ^ e)) * (η0 ^ p) := by apply ext <;> simp <;> grind
            rw [hl, hr, ← hB2_v, hB1B2]
          have hnot_neg_η0p : ¬(pi2 ∣₉ (-(η0 ^ p))) := fun hd =>
            not_prime_dvd_pow primeG_pi2 hnot_pi2_η0 p (by
              rcases hd with ⟨c, hc⟩; exact ⟨-c, by rw [mul_neg, ← hc, neg_neg]⟩)
          have ⟨he2_eq, hB1d2⟩ := prime_pow_valuation_unique (by decide : pi2 ≠ 0) e2 e
            (not_prime_dvd_mul primeG_pi2 hnot_B1 hnd_d2) hnot_neg_η0p hv
          subst he2_eq
          have hcop : IsCoprimeG B1 d2 := by
            refine ⟨-1, pi2 ^ e, ?_⟩
            have hB2_def : B1 + 1 = (pi2 ^ e) * d2 := hB2_v
            apply ext
            · have := congrArg GInt.re hB2_def; have := congrArg GInt.im hB2_def; simp at *; grind
            · have := congrArg GInt.re hB2_def; have := congrArg GInt.im hB2_def; simp at *; grind
          obtain ⟨u1, x1, u2, x2, hu1, hu2, hB1_p, hd2_p⟩ :=
            coprimeG_mul_eq_unit_mul_pow (by omega : 1 ≤ p) hcop
              ⟨(-1 : GInt), (by decide : (-1 : GInt) * (-1 : GInt) = 1)⟩
              (by rw [show (-1 : GInt) = ofInt (-1) from rfl, neg_one_mul]; exact hB1d2)
          obtain ⟨v1, _, rfl⟩ := unit_is_odd_pow hu1 hp_odd
          obtain ⟨v2, _, rfl⟩ := unit_is_odd_pow hu2 hp_odd
          rw [← mul_pow] at hB1_p hd2_p
          let γ1 := -(v1 * x1)
          let γ2 := -(v2 * x2)
          have hB1_γ1 : B1 = -(γ1 ^ p) := by
            obtain ⟨m, rfl⟩ : ∃ m, p = 2 * m + 1 := ⟨p / 2, by omega⟩
            change B1 = -((-(v1 * x1)) ^ (2 * m + 1))
            rw [neg_pow_odd, neg_neg]; exact hB1_p
          have hd2_γ2 : d2 = -(γ2 ^ p) := by
            obtain ⟨m, rfl⟩ : ∃ m, p = 2 * m + 1 := ⟨p / 2, by omega⟩
            change d2 = -((-(v2 * x2)) ^ (2 * m + 1))
            rw [neg_pow_odd, neg_neg]; exact hd2_p
          have hnd_γ1 : ¬(pi2 ∣₉ γ1) := fun hd => hnot_B1 (by
            rw [hB1_γ1]; apply dvdG_neg
            rcases hd with ⟨c, hc⟩; rw [hc, mul_pow]
            obtain ⟨d, hd'⟩ : ∃ d, p = 1 + d := ⟨p - 1, by omega⟩
            rw [hd', pow_add, pow_one]; exact ⟨(pi2 ^ d) * (c ^ p), by apply ext <;> simp <;> grind⟩)
          have hnd_γ2 : ¬(pi2 ∣₉ γ2) := fun hd => hnd_d2 (by
            rw [hd2_γ2]; apply dvdG_neg
            rcases hd with ⟨c, hc⟩; rw [hc, mul_pow]
            obtain ⟨d, hd'⟩ : ∃ d, p = 1 + d := ⟨p - 1, by omega⟩
            rw [hd', pow_add, pow_one]; exact ⟨(pi2 ^ d) * (c ^ p), by apply ext <;> simp <;> grind⟩)
          have hγ1_nz : γ1 ≠ 0 := fun h0 => hnd_γ1 ⟨0, by rw [h0, mul_zero]⟩
          have hγ2_nz : γ2 ≠ 0 := fun h0 => hnd_γ2 ⟨0, by rw [h0, mul_zero]⟩
          refine ⟨γ1, γ2, hnd_γ1, hnd_γ2, hγ1_nz, hγ2_nz, ?_, .inr ?_, ?_⟩
          · have hB2_def : B1 + 1 = (pi2 ^ e) * d2 := hB2_v
            rw [hB1_γ1, hd2_γ2] at hB2_def
            apply ext
            · have := congrArg GInt.re hB2_def; simp at this ⊢; grind
            · have := congrArg GInt.im hB2_def; simp at this ⊢; grind
          · rw [hB1_γ1] at hAm1_2B1
            apply ext
            · have := congrArg GInt.re hAm1_2B1; simp at this ⊢; omega
            · have := congrArg GInt.im hAm1_2B1; simp at this ⊢; omega
          · apply (pow_inj_odd hp_odd ?_).symm
            obtain ⟨m, rfl⟩ : ∃ m, p = 2 * m + 1 := ⟨p / 2, by omega⟩
            have hprod : (γ1 ^ (2 * m + 1)) * (γ2 ^ (2 * m + 1)) = B1 * d2 := by
              rw [hB1_γ1, hd2_γ2]; apply ext <;> simp <;> grind
            rw [neg_pow_odd (γ1 * γ2) m, mul_pow, hprod, hB1d2, neg_neg]
      rcases hunify with ⟨γ1, γ2, hnd_γ1, hnd_γ2, hγ1_nz, hγ2_nz, hfc, hA_rec, hη0_rec⟩
      -- Apply Cover-X to `(γ1^p, -(π₂^e * γ2^p), -1)`:
      let T1 := γ1 ^ p
      let T2 := -((pi2 ^ e) * (γ2 ^ p))
      have hT1_1 : T1 = (1 : GInt) * (γ1 ^ p) := (one_mul _).symm
      have hf1_4 : Full4G T1 := by
        rw [hT1_1]; exact full4G_of_unit_mul_pow ⟨1, one_mul 1⟩ hγ1_nz (by omega)
      have hf1_away : Full4AwayPi2G T1 := full4AwayPi2G_of_full4G hf1_4
      have hf2_away : Full4AwayPi2G T2 := full4AwayPi2G_of_neg_pi2_pow_mul_pow hγ2_nz (by omega)
      have hsum1 : T1 + T2 = 1 := by
        dsimp [T1, T2]; rw [← sub_eq_add_neg]; exact hfc
      have hprim : PrimitiveSumG T1 T2 (-1) := primitiveSumG_of_eq_one hf1_away.1 hf2_away.1 hsum1
      have hb127 : (norm γ1) ^ p < (2 : Int) ^ (127 : Nat) := by
        have hb := (hATG.bound_full4_away_pi2 T1 T2 (-1) hprim hf1_away hf2_away
          full4AwayPi2G_neg_one ⟨-1, by decide⟩).1
        rwa [show norm T1 = (norm γ1) ^ p from norm_pow γ1 p] at hb
      -- Split on `e = 1` (`(p, k) = (5, 1)`) vs `e ≥ 3`:
      by_cases he_ge3 : 3 ≤ e
      · exfalso
        -- Prove `γ1 = 1 + π₂^e * τ` (`τ ≠ 0`) for `e ≥ 3`:
        have h2_pow_diff : ofInt 2 ∣₉ (γ1 ^ p - 1) := by
          have hd : e = 2 + (e - 2) := by omega
          have h1 : γ1 ^ p - 1 = (pi2 ^ e) * (γ2 ^ p) := by
            apply ext
            · have := congrArg GInt.re hfc; simp at this ⊢; omega
            · have := congrArg GInt.im hfc; simp at this ⊢; omega
          rw [h1, hd, pow_add, pi2_sq]
          exact ⟨iu * (pi2 ^ (e - 2)) * (γ2 ^ p), by apply ext <;> simp <;> grind⟩
        have h2_sq1 : ofInt 2 ∣₉ (γ1 ^ (2 : Nat) - 1) := by
          rw [pi2_dvd_iff] at hnd_γ1
          rw [ofInt_dvdG_iff]
          rw [pow_two]; simp
          have hre_par : (γ1.re * γ1.re - γ1.im * γ1.im - 1) % 2 = 0 := by
            by_cases hr : γ1.re % 2 = 0
            · have hi : γ1.im % 2 = 1 ∨ γ1.im % 2 = -1 := by omega
              have h1 : (γ1.re * γ1.re) % 2 = 0 := by rw [Int.mul_emod, hr]; rfl
              have h2 : (γ1.im * γ1.im) % 2 = 1 := by
                rw [Int.mul_emod]; rcases hi with h | h <;> rw [h] <;> rfl
              omega
            · have hi : γ1.im % 2 = 0 := by omega
              have h1 : (γ1.re * γ1.re) % 2 = 1 := by
                have hr1 : γ1.re % 2 = 1 ∨ γ1.re % 2 = -1 := by omega
                rw [Int.mul_emod]; rcases hr1 with h | h <;> rw [h] <;> rfl
              have h2 : (γ1.im * γ1.im) % 2 = 0 := by rw [Int.mul_emod, hi]; rfl
              omega
          exact ⟨⟨(γ1.re * γ1.re - γ1.im * γ1.im - 1) / 2, by omega⟩, ⟨γ1.re * γ1.im, by grind⟩⟩
        have h2_p_sub : ofInt 2 ∣₉ (γ1 ^ p - γ1) := by
          obtain ⟨m, hm⟩ : ∃ m, p = 2 * m + 1 := ⟨p / 2, by omega⟩
          have hid : γ1 ^ p - γ1 = γ1 * (((γ1 ^ (2 : Nat)) ^ m) - (1 : GInt) ^ m) := by
            rw [one_pow, ← pow_mul, hm, pow_succ, mul_sub, mul_one, mul_comm]
          rw [hid]
          exact dvdG_mul_left γ1 (dvdG_sub_pow h2_sq1 m)
        have h2_γ1m1 : ofInt 2 ∣₉ (γ1 - 1) := by
          have hid : γ1 - 1 = (γ1 ^ p - 1) - (γ1 ^ p - γ1) := by apply ext <;> simp <;> omega
          rw [hid]; exact dvdG_sub h2_pow_diff h2_p_sub
        have hpi2_γ1m1 : pi2 ∣₉ (γ1 - 1) :=
          dvdG_trans ⟨⟨1, -1⟩, by decide⟩ h2_γ1m1
        have hnot_pi2_geom : ¬(pi2 ∣₉ geomSumOneG γ1 p) := by
          intro hd
          have hsub := pi2_dvd_geomSumOneG_sub_nat hpi2_γ1m1 p
          have hpi2_p : pi2 ∣₉ ofInt (p : Int) := by
            have hid : ofInt (p : Int) = geomSumOneG γ1 p - (geomSumOneG γ1 p - ofInt (p : Int)) := by
              apply ext <;> simp <;> omega
            rw [hid]; exact dvdG_sub hd hsub
          rw [pi2_dvd_iff] at hpi2_p; simp at hpi2_p; omega
        have hcop_geom : IsCoprimeG (pi2 ^ e) (geomSumOneG γ1 p) :=
          isCoprimeG_pow_left (isCoprimeG_symm (isCoprimeG_of_irreducible_not_dvd irreducibleG_pi2 hnot_pi2_geom)) e
        have hdvd_prod : (pi2 ^ e) ∣₉ ((geomSumOneG γ1 p) * (γ1 - 1)) := by
          rw [mul_comm, mul_geomSumOneG]
          refine ⟨γ2 ^ p, ?_⟩
          apply ext
          · have := congrArg GInt.re hfc; simp at this ⊢; omega
          · have := congrArg GInt.im hfc; simp at this ⊢; omega
        obtain ⟨τ, hτ_eq⟩ := euclid_dvdG hcop_geom hdvd_prod
        have hγ1_form : γ1 = 1 + (pi2 ^ e) * τ := by
          apply ext
          · have := congrArg GInt.re hτ_eq; simp at this ⊢; omega
          · have := congrArg GInt.im hτ_eq; simp at this ⊢; omega
        have hτ_nz : τ ≠ 0 := by
          intro h0; rw [h0, mul_zero, add_zero] at hγ1_form
          rw [hγ1_form, one_pow] at hfc
          have hprod0 : (pi2 ^ e) * (γ2 ^ p) = 0 := by
            apply ext
            · have := congrArg GInt.re hfc; simp at this ⊢; omega
            · have := congrArg GInt.im hfc; simp at this ⊢; omega
          exact hf2_away.1 (by dsimp [T2]; rw [hprod0]; decide)
        have hlim4 : 4 ≤ e → (norm ((1 : GInt) + (pi2 ^ e) * τ)) ^ p < (2 : Int) ^ (106 : Nat) := by
          intro he4
          have hf2_4 : Full4G T2 := full4G_of_neg_pi2_pow_mul_pow he4 hγ2_nz (by omega)
          have hb106 := (hATG.bound_full4 T1 T2 (-1) hprim hf1_4 hf2_4 full4G_neg_one ⟨-1, by decide⟩).1
          rw [show norm T1 = (norm γ1) ^ p from norm_pow γ1 p, hγ1_form] at hb106
          exact hb106
        rw [hγ1_form] at hfc hb127
        exact hSpec.box_2_p_ge3 p k e τ γ2 hp h5 hk1 rfl he_ge3 (norm_pos hτ_nz) hγ2_nz
          (fun _ => hb127) hlim4 hfc
      · -- `e < 3` with `e = k * p - 4 ≥ 1`, `k ≥ 1`, `p ≥ 5` prime ⇒ `p = 5 ∧ k = 1 ∧ e = 1`!
        dsimp [e] at he1 he_ge3
        have hp5 : p = 5 := by
          by_cases hp7 : 7 ≤ p
          · have := Nat.mul_le_mul hk1 hp7; omega
          · have hp_ne6 : p ≠ 6 := fun h6 => by
              subst h6; rcases hp.2 2 ⟨3, rfl⟩ with h | h <;> omega
            omega
        have hk_eq1 : k = 1 := by
          by_cases hk2 : 2 ≤ k
          · have := Nat.mul_le_mul hk2 h5; omega
          · omega
        subst hp5; subst hk_eq1
        have he_eq1 : e = 1 := rfl
        rw [he_eq1, pow_one] at hfc
        -- Split on `norm γ1 = 1` (unit sentinel yielding all 16 solutions) vs `2 ≤ norm γ1` (Subbox 1B):
        by_cases hnγ1_1 : norm γ1 = 1
        · refine ⟨rfl, ?_⟩
          have huγ1 : IsUnitG γ1 := (isUnitG_iff_norm_eq_one γ1).mpr hnγ1_1
          rcases unit_cases huγ1 with h1 | hm1 | hi | hmi
          · -- γ1 = 1: impossible (`γ2 ≠ 0`)
            exfalso
            rw [h1, one_pow] at hfc
            have h0 : pi2 * (γ2 ^ (5 : Nat)) = 0 := by
              apply ext
              · have := congrArg GInt.re hfc; simp at this ⊢; omega
              · have := congrArg GInt.im hfc; simp at this ⊢; omega
            rcases mul_eq_zero h0 with hbad | hbad2
            · revert hbad; decide
            · have : (norm γ2) ^ (5 : Nat) = 0 := by rw [← norm_pow, hbad2]; rfl
              have := int_pow_pos (norm_pos hγ2_nz) 5; omega
          · -- γ1 = -1: `-1 - pi2 * γ2^5 = 1 ⇒ 2 * N(γ2)^5 = 4`, impossible!
            exfalso
            rw [hm1] at hfc
            have h2 : pi2 * (γ2 ^ (5 : Nat)) = ofInt (-2) := by
              apply ext
              · have := congrArg GInt.re hfc; simp at this ⊢; omega
              · have := congrArg GInt.im hfc; simp at this ⊢; omega
            have hn4 : 2 * ((norm γ2) ^ (5 : Nat)) = 4 := by
              have hn := congrArg norm h2; rw [norm_mul, norm_pi2, norm_pow] at hn; exact hn
            by_cases hg2_ge2 : 2 ≤ norm γ2
            · have := int_pow_ge_of_ge (by decide : (0 : Int) ≤ 2) hg2_ge2 5
              have h32 : (2 : Int) ^ (5 : Nat) = 32 := by decide
              omega
            · have hg2_1 : norm γ2 = 1 := by have := norm_pos hγ2_nz; omega
              rw [hg2_1, int_one_pow] at hn4; omega
          · -- γ1 = i: `γ2 = i`, `η = 1 + i`, `A = ±(-1 + 2i)`!
            have hγ2_i : γ2 = iu := by
              rw [hi] at hfc
              have hpi_eq : pi2 * (γ2 ^ (5 : Nat)) = pi2 * (iu ^ (5 : Nat)) := by
                apply ext
                · have := congrArg GInt.re hfc; simp [pi2, iu] at this ⊢; omega
                · have := congrArg GInt.im hfc; simp [pi2, iu] at this ⊢; omega
              exact pow_inj_odd (by decide : 5 % 2 = 1) (mul_left_cancel (by decide : pi2 ≠ 0) hpi_eq)
            have hη_val : η = ⟨1, 1⟩ := by
              rw [hη_eq, pow_one, hη0_rec, hi, hγ2_i]; decide
            have hβ_val : β = ofInt δ * ⟨-1, -1⟩ := by
              rw [hβ_from_η, hη_val]; rcases hδ with rfl | rfl <;> decide
            rw [hi] at hA_rec
            have hA_two : A = ⟨-1, 2⟩ ∨ A = ⟨1, -2⟩ := by
              rcases hA_rec with hA1 | hA2
              · exact .inl (by rw [hA1]; decide)
              · exact .inr (by rw [hA2]; decide)
            rcases hε with rfl | rfl
            · have hαA : α = A := rfl
              rw [← hαA] at hA_two
              exact .inl ⟨rfl, .inr ⟨hA_two.symm, hβ_val⟩⟩
            · have hα_iA : α = (-iu) * A := by
                dsimp [A]; rw [← mul_assoc]; have : (-iu) * iu = (1 : GInt) := by decide
                rw [this, one_mul]
              rcases hA_two with hA1 | hA2
              · exact .inr ⟨rfl, .inr ⟨.inl (by rw [hα_iA, hA1]; decide), hβ_val⟩⟩
              · exact .inr ⟨rfl, .inr ⟨.inr (by rw [hα_iA, hA2]; decide), hβ_val⟩⟩
          · -- γ1 = -i: `γ2 = -1`, `η = 1 - i`, `A = ±(-1 - 2i)`!
            have hγ2_m1 : γ2 = -1 := by
              rw [hmi] at hfc
              have hpi_eq : pi2 * (γ2 ^ (5 : Nat)) = pi2 * ((-1 : GInt) ^ (5 : Nat)) := by
                apply ext
                · have := congrArg GInt.re hfc; simp [pi2, iu] at this ⊢; omega
                · have := congrArg GInt.im hfc; simp [pi2, iu] at this ⊢; omega
              exact pow_inj_odd (by decide : 5 % 2 = 1) (mul_left_cancel (by decide : pi2 ≠ 0) hpi_eq)
            have hη_val : η = ⟨1, -1⟩ := by
              rw [hη_eq, pow_one, hη0_rec, hmi, hγ2_m1]; decide
            have hβ_val : β = ofInt δ * ⟨-1, 1⟩ := by
              rw [hβ_from_η, hη_val]; rcases hδ with rfl | rfl <;> decide
            rw [hmi] at hA_rec
            have hA_two : A = ⟨-1, -2⟩ ∨ A = ⟨1, 2⟩ := by
              rcases hA_rec with hA1 | hA2
              · exact .inl (by rw [hA1]; decide)
              · exact .inr (by rw [hA2]; decide)
            rcases hε with rfl | rfl
            · have hαA : α = A := rfl
              rw [← hαA] at hA_two
              exact .inl ⟨rfl, .inl ⟨hA_two.symm, hβ_val⟩⟩
            · have hα_iA : α = (-iu) * A := by
                dsimp [A]; rw [← mul_assoc]; have : (-iu) * iu = (1 : GInt) := by decide
                rw [this, one_mul]
              rcases hA_two with hA1 | hA2
              · exact .inr ⟨rfl, .inl ⟨.inr (by rw [hα_iA, hA1]; decide), hβ_val⟩⟩
              · exact .inr ⟨rfl, .inl ⟨.inl (by rw [hα_iA, hA2]; decide), hβ_val⟩⟩
        · -- `2 ≤ norm γ1`: reduce to Subbox 1B (`box_2_5_k1`)!
          exfalso
          have hnγ1_ge2 : 2 ≤ norm γ1 := by have := norm_pos hγ1_nz; omega
          let Y0 : GInt := -γ1
          have hY0_5 : Y0 ^ (5 : Nat) + 1 = -(pi2 * (γ2 ^ (5 : Nat))) := by
            change (-γ1) ^ (5 : Nat) + 1 = -(pi2 * (γ2 ^ (5 : Nat)))
            have hneg5 : (-γ1) ^ (5 : Nat) = -(γ1 ^ (5 : Nat)) := neg_pow_odd γ1 2
            rw [hneg5]
            apply ext
            · have := congrArg GInt.re hfc; simp at this ⊢; omega
            · have := congrArg GInt.im hfc; simp at this ⊢; omega
          have hnd_Y0 : ¬(pi2 ∣₉ Y0) := fun hd => hnd_γ1 (by
            rcases hd with ⟨c, hc⟩; exact ⟨-c, by rw [mul_neg, ← hc]; dsimp [Y0]; rw [neg_neg]⟩)
          have ⟨hY0_re_ev, hY0_im_odd⟩ := even_re_odd_im_of_fifth_plus_one_eq_neg_pi2 hnd_Y0 hnd_γ2 hY0_5
          have hY0_norm : norm Y0 = norm γ1 := norm_neg γ1
          have hY0_le : norm Y0 ≤ 44275338 := by
            rw [hY0_norm]
            by_contra hgt
            have hge := int_pow_ge_of_ge (by decide : (0 : Int) ≤ 44275339) (by omega : 44275339 ≤ norm γ1) 5
            have h127 : (2 : Int) ^ (127 : Nat) ≤ (44275339 : Int) ^ (5 : Nat) := by decide
            omega
          by_cases him_pos : 1 ≤ Y0.im
          · exact hSpec.box_2_5_k1 Y0 γ2 (by rw [hY0_norm]; exact hnγ1_ge2) hY0_le
              hY0_re_ev hY0_im_odd him_pos hγ2_nz hY0_5
          · -- Conjugate `Y0` so `1 ≤ (conj Y0).im`:
            let Y1 : GInt := conj Y0
            let γ2' : GInt := (-iu) * conj γ2
            have hY1_im_pos : 1 ≤ Y1.im := by
              have him_ne0 : Y0.im ≠ 0 := by omega
              dsimp [Y1]; simp; omega
            have hY1_im_odd : Y1.im % 2 = 1 := by dsimp [Y1]; simp; omega
            have hY1_re_ev : Y1.re % 2 = 0 := hY0_re_ev
            have hγ2'_nz : γ2' ≠ 0 := by
              dsimp [γ2']; intro h0; rcases mul_eq_zero h0 with h1 | h2
              · revert h1; decide
              · exact hγ2_nz (by
                  have := congrArg conj h2; rw [conj_conj] at this; exact this)
            have hY1_5 : Y1 ^ (5 : Nat) + 1 = -(pi2 * (γ2' ^ (5 : Nat))) := by
              have hc := congrArg conj hY0_5
              rw [conj_add, conj_pow, show conj (1 : GInt) = 1 from rfl] at hc
              have hrhs_c : conj (-(pi2 * (γ2 ^ (5 : Nat)))) = -(conj pi2 * ((conj γ2) ^ (5 : Nat))) := by
                rw [conj_neg, conj_mul, conj_pow]
              rw [hrhs_c] at hc
              change (conj Y0) ^ (5 : Nat) + 1 = -(pi2 * (((-iu) * conj γ2) ^ (5 : Nat)))
              rw [hc, mul_pow]
              have hiu5 : (-iu) ^ (5 : Nat) = -iu := by decide
              have hpi_c : conj pi2 = pi2 * (-iu) := by decide
              rw [hiu5, hpi_c]
              apply ext <;> simp <;> grind
            exact hSpec.box_2_5_k1 Y1 γ2' (by dsimp [Y1]; rw [norm_conj, hY0_norm]; exact hnγ1_ge2)
              (by dsimp [Y1]; rw [norm_conj]; exact hY0_le)
              hY1_re_ev hY1_im_odd hY1_im_pos hγ2'_nz hY1_5
    · -- `¬(π₂ ∣₉ η)`: 100% Unconditional via `prop_same_odd_prime_diff_two`!
      exfalso
      have hnot_pi2_Am1 : ¬(pi2 ∣₉ (A - 1)) := fun hd =>
        hpi2_η (primeG_dvd_pow primeG_pi2 p (by rw [← hfac]; exact dvdG_mul_right _ hd))
      have hcop_pi2 : IsCoprimeG (A - 1) pi2 :=
        isCoprimeG_of_irreducible_not_dvd irreducibleG_pi2 hnot_pi2_Am1
      have hcop_2 : IsCoprimeG (A - 1) (ofInt 2) := by
        have h2_eq : ofInt 2 = (-iu) * (pi2 ^ (2 : Nat)) := by decide
        rw [h2_eq]
        have hcop_u : IsCoprimeG (A - 1) (-iu) := ⟨0, iu, by rw [zero_mul, zero_add]; decide⟩
        exact isCoprimeG_mul_right hcop_u (isCoprimeG_pow_right hcop_pi2 2)
      have hcop_AA : IsCoprimeG (A - 1) (A + 1) := by
        rw [isCoprimeG_iff_no_common_nonunit]
        intro d hd1 hd2
        have hd_two : d ∣₉ ofInt 2 := by
          have hid : ofInt 2 = (A + 1) - (A - 1) := by apply ext <;> simp <;> omega
          rw [hid]; exact dvdG_sub hd2 hd1
        exact (isCoprimeG_iff_no_common_nonunit _ _).mp hcop_2 d hd1 hd_two
      obtain ⟨u1, x1, u2, x2, hu1, hu2, h1_p, h2_p⟩ :=
        coprimeG_mul_eq_unit_mul_pow (by omega : 1 ≤ p) hcop_AA ⟨1, one_mul 1⟩ (by rw [one_mul]; exact hfac)
      obtain ⟨v1, _, rfl⟩ := unit_is_odd_pow hu1 hp_odd
      obtain ⟨v2, _, rfl⟩ := unit_is_odd_pow hu2 hp_odd
      rw [← mul_pow] at h1_p h2_p
      let γ1 := v1 * x1
      let γ2 := v2 * x2
      change A - 1 = γ1 ^ p at h1_p
      change A + 1 = γ2 ^ p at h2_p
      have hγ1_nz : γ1 ≠ 0 := fun h0 => hAm1_nz (by
        rw [h1_p, h0]; cases p with | zero => omega | succ j => rw [pow_succ, mul_zero])
      have hγ2_nz : γ2 ≠ 0 := fun h0 => hAp1_nz (by
        rw [h2_p, h0]; cases p with | zero => omega | succ j => rw [pow_succ, mul_zero])
      have hdiff2 : γ2 ^ p - γ1 ^ p = ofInt 2 := by
        rw [← h1_p, ← h2_p]; apply ext <;> simp <;> omega
      have ⟨_, hγ2_1⟩ := (prop_same_odd_prime_diff_two hp h5 hγ1_nz hγ2_nz).mp hdiff2
      rw [hγ2_1, one_pow] at h2_p
      apply hA_nz
      apply ext
      · have := congrArg GInt.re h2_p; simp at this ⊢; omega
      · have := congrArg GInt.im h2_p; simp at this ⊢; omega
  · rintro ⟨rfl, hsol⟩
    exact isSigned25Sol_gives_eq hδ hsol

/-! ### 4.3 Complete `{p, q}` Impossibility (`p, q ≥ 5` Primes) -/

private theorem no_odd_primes_q_p_lt_spec
    (hATG : CoverXGaussianSpec) (hSpec : FiniteGaussianSearchSpec)
    {p q : Nat} {ε δ : Int} {α β : GInt}
    (hp : IsNatPrime p) (hq : IsNatPrime q) (h5p : 5 ≤ p) (hpq : p < q)
    (hε : IsSign ε) (hδ : IsSign δ)
    (hα : α ≠ 0) (hβ : β ≠ 0) :
    ofInt ε * (α ^ q) + ofInt δ * (β ^ p) ≠ 1 := by
  intro heq
  have h5q : 5 ≤ q := by omega
  have hq_odd : q % 2 = 1 := prime_ge_five_odd hq h5q
  have ⟨_, _, hna2, _⟩ := lemma1_no_unit_or_mixed_solution (by omega) (by omega) hε hδ hα hβ heq
  let T1 := ofInt ε * (α ^ q)
  let T2 := ofInt δ * (β ^ p)
  have hf1 : Full4G T1 := full4G_of_unit_mul_pow (isUnitG_ofInt_sign hε) hα (by omega)
  have hf2 : Full4G T2 := full4G_of_unit_mul_pow (isUnitG_ofInt_sign hδ) hβ (by omega)
  have hprim : PrimitiveSumG T1 T2 (-1) := primitiveSumG_of_eq_one hf1.1 hf2.1 heq
  have hb106 := (hATG.bound_full4 T1 T2 (-1) hprim hf1 hf2 full4G_neg_one ⟨-1, by decide⟩).1
  have hnorm_T1 : norm T1 = (norm α) ^ q := by
    change norm (ofInt ε * (α ^ q)) = (norm α) ^ q
    rw [norm_mul, (isUnitG_iff_norm_eq_one _).mp (isUnitG_ofInt_sign hε), Int.one_mul, norm_pow]
  rw [hnorm_T1] at hb106
  have hq103 : q ≤ 103 := by
    have hq105 : q ≤ 105 := by
      by_contra hgt
      have h2q : (2 : Int) ^ q ≤ (norm α) ^ q := int_pow_ge_of_ge (by decide) hna2 q
      have h2_lt : (2 : Int) ^ q < (2 : Int) ^ (106 : Nat) := by omega
      obtain ⟨d, hd⟩ : ∃ d, q = 106 + d := ⟨q - 106, by omega⟩
      rw [hd, int_pow_add] at h2_lt
      have hd1 := int_pow_ge_one (by decide : (1 : Int) ≤ 2) d
      have hp106 := int_pow_pos (by decide : (0 : Int) < 2) 106
      have := Int.mul_le_mul_of_nonneg_left hd1 (by omega : 0 ≤ (2 : Int) ^ (106 : Nat))
      omega
    have hmem := prime_in_primes5To103_of_le105 hq h5q hq105
    exact of_decide_eq_true (list_all_mem (x := q) primes5To103_le103_spec hmem)
  -- 4-fold first-quadrant normalization (`0 ≤ α'.re` via `-α`, then `0 ≤ α''.im` via `conj`):
  have hstep1 : ∃ (ε1 : Int) (α1 : GInt),
      IsSign ε1 ∧ norm α1 = norm α ∧ 0 ≤ α1.re ∧
      ofInt ε1 * (α1 ^ q) + ofInt δ * (β ^ p) = 1 := by
    by_cases hre : 0 ≤ α.re
    · exact ⟨ε, α, hε, rfl, hre, heq⟩
    · refine ⟨-ε, -α, neg_isSign hε, norm_neg α, by simp; omega, ?_⟩
      obtain ⟨m, rfl⟩ : ∃ m, q = 2 * m + 1 := ⟨q / 2, by omega⟩
      rw [neg_pow_odd]
      apply ext
      · have := congrArg GInt.re heq; simp at this ⊢; grind
      · have := congrArg GInt.im heq; simp at this ⊢; grind
  rcases hstep1 with ⟨ε1, α1, hε1, hn1, hre1, heq1⟩
  by_cases him1 : 0 ≤ α1.im
  · exact hSpec.box_q_p_lt p q ε1 δ α1 β hp hq h5p hpq hq103 hε1 hδ
      (by rw [hn1]; exact hna2) (by rw [hn1]; exact hb106) hre1 him1 hβ heq1
  · have hc := congrArg conj heq1
    rw [conj_add, conj_mul, conj_mul, conj_ofInt, conj_ofInt,
        conj_pow, conj_pow, show conj (1 : GInt) = 1 from rfl] at hc
    have hconjβ_nz : conj β ≠ 0 := fun h0 => hβ (by
      have := congrArg conj h0; rw [conj_conj] at this; exact this)
    exact hSpec.box_q_p_lt p q ε1 δ (conj α1) (conj β) hp hq h5p hpq hq103 hε1 hδ
      (by rw [norm_conj, hn1]; exact hna2) (by rw [norm_conj, hn1]; exact hb106)
      (by simp; exact hre1) (by simp; omega) hconjβ_nz hc

/-- **Complete `{p, q}` Odd-Prime Theorem**: Under `CoverXGaussianSpec` and `FiniteGaussianSearchSpec`,
    for all primes `p, q ≥ 5` (equal or distinct) and signs `ε, δ ∈ {±1}`,
    `ε α^q + δ β^p ≠ 1` in `Z[i] \ {0}` (`q = p` is proved unconditionally in
    `no_equal_odd_signed_catalan`, and `q ≠ p` reduces to the first-quadrant finite box `box_q_p_lt`). -/
theorem prop_no_odd_primes_p_q_spec
    (hATG : CoverXGaussianSpec) (hSpec : FiniteGaussianSearchSpec)
    {p q : Nat} {ε δ : Int} {α β : GInt}
    (hp : IsNatPrime p) (hq : IsNatPrime q) (h5p : 5 ≤ p) (h5q : 5 ≤ q)
    (hε : IsSign ε) (hδ : IsSign δ)
    (hα : α ≠ 0) (hβ : β ≠ 0) :
    ofInt ε * (α ^ q) + ofInt δ * (β ^ p) ≠ 1 := by
  by_cases heq_pq : q = p
  · subst heq_pq
    have hq_odd : q % 2 = 1 := prime_ge_five_odd hq h5q
    obtain ⟨r, rfl⟩ : ∃ r, q = 2 * r + 1 := ⟨q / 2, by omega⟩
    exact no_equal_odd_signed_catalan (by omega : 1 ≤ r) hε hδ hα hβ
  · by_cases hlt : p < q
    · exact no_odd_primes_q_p_lt_spec hATG hSpec hp hq h5p hlt hε hδ hα hβ
    · intro heq
      have hgt : q < p := by omega
      have heq_swap : ofInt δ * (β ^ p) + ofInt ε * (α ^ q) = 1 := by rw [add_comm]; exact heq
      exact no_odd_primes_q_p_lt_spec hATG hSpec hq hp h5q hgt hδ hε hβ hα heq_swap

end GaussianCatalan
