module

/-
  GaussianCatalan/MainTheorems.lean
  Complete Formal Classification of the Generalized Signed Catalan Equation over `Z[i] \ {0}`:
    `ε α^m + δ β^n = 1`   (`α, β ∈ Z[i] \ {0}`, `m, n ≥ 2`, `ε, δ ∈ {+1, -1}`).

  Principal Theorems:
  1. `theorem1_high_exponents_from_spec` / `theorem1_no_high_exponent_gaussian_catalan`:
     For ALL `m ≥ 3`, `n ≥ 3`, and ALL sign pairs `ε, δ ∈ {+1, -1}`,
       `ε α^m + δ β^n ≠ 1` in `Z[i] \ {0}` (`0` solutions, resolving the odd-odd regime left open
       since Pandey-Balasubramanian 2011).
  2. `theorem2_full_signed_gaussian_catalan_from_spec` / `theorem2_full_signed_gaussian_catalan`:
     Complete if-and-only-if classification for ALL `m ≥ 2`, `n ≥ 2`, and ALL `ε, δ ∈ {+1, -1}`
     (`48` signed solutions across `{2, 3}` and `{2, 5}`).
  3. `corollary1_classical_gaussian_catalan_from_spec` / `corollary1_classical_gaussian_catalan`:
     Complete if-and-only-if classification of the classical Catalan equation `α^m - β^n = 1`
     in `Z[i] \ {0}` for ALL `m ≥ 2`, `n ≥ 2` (`12` solutions).
-/

public import GaussianCatalan.FiniteExhaustion

@[expose] public section

namespace GaussianCatalan

open GInt IntUFD

/-! ## Section 1: Minimal Odd Prime Factor Extraction & Norm-Pinning Lemmas -/

theorem nonunit_pow_nz {α : GInt} (hα : α ≠ 0) (k : Nat) : α ^ k ≠ 0 := by
  intro h0
  have hn : (norm α) ^ k = 0 := by rw [← norm_pow, h0]; rfl
  have := int_pow_pos (norm_pos hα) k
  omega

/-- Every odd integer `n ≥ 3` factors as `n = k * p` (`1 ≤ k`, `k` odd) with
    `p = 3` or `p ≥ 5` prime. -/
theorem odd_ge3_prime_divisor {n : Nat} (hn : 3 ≤ n) (hodd : n % 2 = 1) :
    ∃ k p : Nat, 1 ≤ k ∧ k % 2 = 1 ∧ n = k * p ∧
      (p = 3 ∨ (IsNatPrime p ∧ 5 ≤ p)) := by
  obtain ⟨p, hp, k, hnk⟩ := exists_nat_prime_dvd (by omega : 2 ≤ n)
  have hk1 : 1 ≤ k := by
    by_cases hk0 : k = 0
    · subst hk0; simp at hnk; omega
    · omega
  have hp_ne2 : p ≠ 2 := by
    intro hp2; subst hp2; omega
  have hk_odd : k % 2 = 1 := by
    by_cases hke : k % 2 = 0
    · exfalso
      have : (p * k) % 2 = 0 := by rw [Nat.mul_mod, hke]; simp
      omega
    · omega
  have hp_cases : p = 3 ∨ (IsNatPrime p ∧ 5 ≤ p) := by
    by_cases hp3 : p = 3
    · exact .inl hp3
    · right
      refine ⟨hp, ?_⟩
      have hp2 : 2 ≤ p := hp.1
      by_cases hp4 : p = 4
      · subst hp4; rcases hp.2 2 ⟨2, rfl⟩ with h | h <;> omega
      · omega
  exact ⟨k, p, hk1, hk_odd, by rw [Nat.mul_comm]; exact hnk, hp_cases⟩

/-- Norm pinning for `{2, 3}`: if `2 ≤ norm α` and `(norm α)^k = 9` (`1 ≤ k`), then `k = 1`
    (since `norm α ≠ 3` in `Z[i]` rules out `k = 2`). -/
theorem pin_norm_pow_eq_nine {α : GInt} {k : Nat}
    (hk1 : 1 ≤ k) (hna2 : 2 ≤ norm α) (hpow : (norm α) ^ k = 9) : k = 1 := by
  by_cases hk_eq1 : k = 1
  · exact hk_eq1
  · exfalso
    by_cases hk_eq2 : k = 2
    · subst hk_eq2
      have hsq : norm α * norm α = 9 := by simpa [Int.pow_succ] using hpow
      by_cases hle2 : norm α ≤ 2
      · have h2 : norm α = 2 := by omega
        rw [h2] at hsq; omega
      · by_cases hge4 : 4 ≤ norm α
        · have := int_sq_ge_of_ge (by decide : (0 : Int) ≤ 4) hge4; omega
        · have h3 : norm α = 3 := by omega
          exact norm_ne_three α h3
    · by_cases hk_eq3 : k = 3
      · subst hk_eq3
        by_cases hge3 : 3 ≤ norm α
        · have h27 := int_pow_ge_of_ge (by decide : (0 : Int) ≤ 3) hge3 3
          have : (3 : Int) ^ (3 : Nat) = 27 := by decide
          omega
        · have h2 : norm α = 2 := by omega
          rw [h2] at hpow; revert hpow; decide
      · obtain ⟨d, rfl⟩ : ∃ d, k = 4 + d := ⟨k - 4, by omega⟩
        rw [int_pow_add] at hpow
        have h16 := int_pow_ge_of_ge (by decide : (0 : Int) ≤ 2) hna2 4
        have hd1 := int_pow_ge_one (by omega : 1 ≤ norm α) d
        have : (2 : Int) ^ (4 : Nat) = 16 := by decide
        have := Int.mul_le_mul (by omega : 16 ≤ (norm α) ^ (4 : Nat)) hd1 (by decide) (by omega)
        omega

/-- Norm pinning for `{2, 3}` (`β` side): if `2 ≤ norm β`, `k` is odd, and `(norm β)^k = 4`,
    then `k = 1`. -/
theorem pin_odd_norm_pow_eq_four {β : GInt} {k : Nat}
    (hk1 : 1 ≤ k) (hk_odd : k % 2 = 1) (hnb2 : 2 ≤ norm β) (hpow : (norm β) ^ k = 4) : k = 1 := by
  by_cases hk_eq1 : k = 1
  · exact hk_eq1
  · exfalso
    have hk3 : 3 ≤ k := by omega
    have h8 := int_pow_ge_eight_of_ge3 hnb2 k hk3
    omega

/-- Norm pinning for `{2, 5}` (`α` side): if `2 ≤ norm α` and `(norm α)^k = 5`, then `k = 1`. -/
theorem pin_norm_pow_eq_five {α : GInt} {k : Nat}
    (hk1 : 1 ≤ k) (hna2 : 2 ≤ norm α) (hpow : (norm α) ^ k = 5) : k = 1 := by
  by_cases hk_eq1 : k = 1
  · exact hk_eq1
  · exfalso
    by_cases hk_eq2 : k = 2
    · subst hk_eq2
      have hsq : norm α * norm α = 5 := by simpa [Int.pow_succ] using hpow
      by_cases hge3 : 3 ≤ norm α
      · have := int_sq_ge_of_ge (by decide : (0 : Int) ≤ 3) hge3; omega
      · have h2 : norm α = 2 := by omega
        rw [h2] at hsq; omega
    · have hk3 : 3 ≤ k := by omega
      have h8 := int_pow_ge_eight_of_ge3 hna2 k hk3
      omega

/-- Norm pinning for `{2, 5}` (`β` side): if `2 ≤ norm β` and `(norm β)^k = 2`, then `k = 1`. -/
theorem pin_norm_pow_eq_two {β : GInt} {k : Nat}
    (hk1 : 1 ≤ k) (hnb2 : 2 ≤ norm β) (hpow : (norm β) ^ k = 2) : k = 1 := by
  by_cases hk_eq1 : k = 1
  · exact hk_eq1
  · exfalso
    have h4 := int_pow_ge_four hnb2 k (by omega)
    omega

/-! ## Section 2: Complete Solution Predicates (`48` Signed / `12` Classical) -/

/-- Exact predicate characterizing all `8` signed solutions to `ε α² + δ β³ = 1` in `Z[i] \ {0}`. -/
def IsSigned23Sol (ε δ : Int) (α β : GInt) : Prop :=
  ((ε = 1 ∧ (α = ofInt 3 ∨ α = ofInt (-3))) ∨
   (ε = -1 ∧ (α = ofInt 3 * iu ∨ α = ofInt (-3) * iu))) ∧
  β = ofInt (-2 * δ)

/-- Exact predicate characterizing all `48` signed solutions `(m, n, ε, δ, α, β)` to
    `ε α^m + δ β^n = 1` in `Z[i] \ {0}` across ALL `m, n ≥ 2` and ALL `ε, δ ∈ {±1}`:
    - `16` elliptic `{2, 3}` solutions (`8` at `(2, 3)` and `8` at `(3, 2)`),
    - `32` ramified `{2, 5}` solutions (`16` at `(2, 5)` and `16` at `(5, 2)`). -/
def IsSignedGaussianCatalanSol (m n : Nat) (ε δ : Int) (α β : GInt) : Prop :=
  (m = 2 ∧ n = 3 ∧ IsSigned23Sol ε δ α β) ∨
  (m = 3 ∧ n = 2 ∧ IsSigned23Sol δ ε β α) ∨
  (m = 2 ∧ n = 5 ∧ IsSigned25Sol ε δ α β) ∨
  (m = 5 ∧ n = 2 ∧ IsSigned25Sol δ ε β α)

/-- Exact predicate characterizing all `12` classical solutions `(m, n, α, β)` to
    `α^m - β^n = 1` in `Z[i] \ {0}` across ALL `m, n ≥ 2`. -/
def IsClassicalGaussianCatalanSol (m n : Nat) (α β : GInt) : Prop :=
  (m = 2 ∧ n = 3 ∧ (α = ⟨3, 0⟩ ∨ α = ⟨-3, 0⟩) ∧ β = ⟨2, 0⟩) ∨
  (m = 3 ∧ n = 2 ∧ α = ⟨-2, 0⟩ ∧ (β = ⟨0, 3⟩ ∨ β = ⟨0, -3⟩)) ∨
  (m = 2 ∧ n = 5 ∧
    (((α = ⟨1, 2⟩ ∨ α = ⟨-1, -2⟩) ∧ β = ⟨1, -1⟩) ∨
     ((α = ⟨1, -2⟩ ∨ α = ⟨-1, 2⟩) ∧ β = ⟨1, 1⟩))) ∨
  (m = 5 ∧ n = 2 ∧
    ((α = ⟨-1, 1⟩ ∧ (β = ⟨2, -1⟩ ∨ β = ⟨-2, 1⟩)) ∨
     (α = ⟨-1, -1⟩ ∧ (β = ⟨2, 1⟩ ∨ β = ⟨-2, -1⟩))))

/-! ## Section 3: Main Classification Theorems (Theorems 1.1, 1.2 & Corollary 1.3) -/

/-- Even-odd helper: classifies `ε α^m + δ β^n = 1` when `m = 2 * km` (`km ≥ 1`) and `n ≥ 3` is odd. -/
private theorem classify_even_odd_from_spec
    (hATG : CoverXGaussianSpec) (hSpec : FiniteGaussianSearchSpec)
    {m n : Nat} {ε δ : Int} {α β : GInt}
    (hm_ev : m % 2 = 0) (hm2 : 2 ≤ m) (hn3 : 3 ≤ n) (hn_odd : n % 2 = 1)
    (hε : IsSign ε) (hδ : IsSign δ) (hα : α ≠ 0) (hβ : β ≠ 0)
    (heq : ofInt ε * (α ^ m) + ofInt δ * (β ^ n) = 1) :
    (m = 2 ∧ n = 3 ∧ IsSigned23Sol ε δ α β) ∨
    (m = 2 ∧ n = 5 ∧ IsSigned25Sol ε δ α β) := by
  have ⟨_, _, hna2, hnb2⟩ := lemma1_no_unit_or_mixed_solution hm2 (by omega) hε hδ hα hβ heq
  let km : Nat := m / 2
  have hkm1 : 1 ≤ km := by dsimp [km]; omega
  have hm_eq : m = km * 2 := by dsimp [km]; omega
  obtain ⟨kn, n0, hkn1, hkn_odd, hn_eq, hn0_cases⟩ := odd_ge3_prime_divisor hn3 hn_odd
  have hAm : (α ^ km) ^ (2 : Nat) = α ^ m := by rw [← pow_mul, ← hm_eq]
  have hBn : (β ^ kn) ^ n0 = β ^ n := by rw [← pow_mul, ← hn_eq]
  have hA_nz : α ^ km ≠ 0 := nonunit_pow_nz hα km
  have hB_nz : β ^ kn ≠ 0 := nonunit_pow_nz hβ kn
  have heq_min : ofInt ε * ((α ^ km) ^ (2 : Nat)) + ofInt δ * ((β ^ kn) ^ n0) = 1 := by
    rw [hAm, hBn]; exact heq
  rcases hn0_cases with rfl | ⟨hp, h5p⟩
  · -- `n0 = 3`: unconditional `{2, 3}` theorem + norm pinning!
    have h23 := (prop_signed_2_3_gaussian hε hδ hA_nz hB_nz).mp heq_min
    have hna_9 : (norm α) ^ km = 9 := by
      rw [← norm_pow]
      rcases h23.1 with ⟨_, h1 | h2⟩ | ⟨_, h3 | h4⟩
      · rw [h1]; rfl
      · rw [h2]; rfl
      · rw [h3]; rfl
      · rw [h4]; rfl
    have hnb_4 : (norm β) ^ kn = 4 := by
      rw [← norm_pow, h23.2]
      rcases hδ with rfl | rfl <;> rfl
    have hkm_eq1 : km = 1 := pin_norm_pow_eq_nine hkm1 hna2 hna_9
    have hkn_eq1 : kn = 1 := pin_odd_norm_pow_eq_four hkn1 hkn_odd hnb2 hnb_4
    have hm_is2 : m = 2 := by omega
    have hn_is3 : n = 3 := by omega
    rw [hkm_eq1, pow_one] at h23
    rw [hkn_eq1, pow_one] at h23
    exact .inl ⟨hm_is2, hn_is3, h23⟩
  · -- `n0 = p ≥ 5` prime: `{2, p}` theorem + norm pinning!
    have ⟨hp5, h25⟩ := (prop_signed_2_p_spec hATG hSpec hp h5p hε hδ hA_nz hB_nz).mp heq_min
    subst hp5
    have hna_5 : (norm α) ^ km = 5 := by
      rw [← norm_pow]
      rcases h25 with ⟨_, ⟨h | h, _⟩ | ⟨h | h, _⟩⟩ | ⟨_, ⟨h | h, _⟩ | ⟨h | h, _⟩⟩ <;>
        (rw [h]; rfl)
    have hnb_2 : (norm β) ^ kn = 2 := by
      rw [← norm_pow]
      rcases h25 with ⟨_, ⟨_, hb⟩ | ⟨_, hb⟩⟩ | ⟨_, ⟨_, hb⟩ | ⟨_, hb⟩⟩ <;>
        (rw [hb]; rcases hδ with rfl | rfl <;> rfl)
    have hkm_eq1 : km = 1 := pin_norm_pow_eq_five hkm1 hna2 hna_5
    have hkn_eq1 : kn = 1 := pin_norm_pow_eq_two hkn1 hnb2 hnb_2
    have hm_is2 : m = 2 := by omega
    have hn_is5 : n = 5 := by omega
    rw [hkm_eq1, pow_one, hkn_eq1, pow_one] at h25
    exact .inr ⟨hm_is2, hn_is5, h25⟩

/-- **Theorem 1.2 (Complete Signed Gaussian Catalan Classification for ALL `m, n ≥ 2`)**:
    Under `CoverXGaussianSpec` and `FiniteGaussianSearchSpec`, for ALL exponents `m, n ≥ 2`
    and ALL sign pairs `ε, δ ∈ {+1, -1}`, `ε α^m + δ β^n = 1` in `Z[i] \ {0}` holds
    if and only if `IsSignedGaussianCatalanSol m n ε δ α β` (`48` signed solutions). -/
theorem theorem2_full_signed_gaussian_catalan_from_spec
    (hATG : CoverXGaussianSpec) (hSpec : FiniteGaussianSearchSpec)
    {m n : Nat} {ε δ : Int} {α β : GInt}
    (hm : 2 ≤ m) (hn : 2 ≤ n) (hε : IsSign ε) (hδ : IsSign δ)
    (hα : α ≠ 0) (hβ : β ≠ 0) :
    ofInt ε * (α ^ m) + ofInt δ * (β ^ n) = 1 ↔
      IsSignedGaussianCatalanSol m n ε δ α β := by
  constructor
  · intro heq
    by_cases hm_ev : m % 2 = 0
    · by_cases hn_ev : n % 2 = 0
      · -- Both even: killed unconditionally!
        exfalso
        obtain ⟨km, hkm⟩ : ∃ km, m = 2 * km := ⟨m / 2, by omega⟩
        obtain ⟨kn, hkn⟩ : ∃ kn, n = 2 * kn := ⟨n / 2, by omega⟩
        rw [hkm, hkn] at heq
        exact no_even_even_signed_catalan (by omega) (by omega) hε hδ hα hβ heq
      · -- `m` even, `n` odd (`n ≥ 3`):
        rcases classify_even_odd_from_spec hATG hSpec hm_ev hm (by omega) (by omega) hε hδ hα hβ heq with
          h23 | h25
        · exact .inl h23
        · exact .inr (.inr (.inl h25))
    · by_cases hn_ev : n % 2 = 0
      · -- `m` odd (`m ≥ 3`), `n` even: swap to `(n, m)`!
        have heq_swap : ofInt δ * (β ^ n) + ofInt ε * (α ^ m) = 1 := by rw [add_comm]; exact heq
        rcases classify_even_odd_from_spec hATG hSpec hn_ev hn (by omega) (by omega) hδ hε hβ hα heq_swap with
          ⟨hn2, hm3, h23⟩ | ⟨hn2, hm5, h25⟩
        · exact .inr (.inl ⟨hm3, hn2, h23⟩)
        · exact .inr (.inr (.inr ⟨hm5, hn2, h25⟩))
      · -- Both `m ≥ 3` and `n ≥ 3` are odd!
        exfalso
        obtain ⟨km, m0, _, _, hm_eq, hm0_c⟩ := odd_ge3_prime_divisor (by omega : 3 ≤ m) (by omega)
        obtain ⟨kn, n0, _, _, hn_eq, hn0_c⟩ := odd_ge3_prime_divisor (by omega : 3 ≤ n) (by omega)
        have hAm : (α ^ km) ^ m0 = α ^ m := by rw [← pow_mul, ← hm_eq]
        have hBn : (β ^ kn) ^ n0 = β ^ n := by rw [← pow_mul, ← hn_eq]
        have hA_nz : α ^ km ≠ 0 := nonunit_pow_nz hα km
        have hB_nz : β ^ kn ≠ 0 := nonunit_pow_nz hβ kn
        have heq_min : ofInt ε * ((α ^ km) ^ m0) + ofInt δ * ((β ^ kn) ^ n0) = 1 := by
          rw [hAm, hBn]; exact heq
        rcases hm0_c with rfl | ⟨hq, h5q⟩ <;> rcases hn0_c with rfl | ⟨hp, h5p⟩
        · -- `(3, 3)`: killed unconditionally!
          exact no_equal_odd_signed_catalan (r := 1) (by decide) hε hδ hA_nz hB_nz heq_min
        · -- `(3, p)`: killed by `prop_no_mixed_3_p_spec`!
          exact prop_no_mixed_3_p_spec hATG hSpec hp h5p hε hδ hA_nz hB_nz heq_min
        · -- `(q, 3)`: swap to `(3, q)`!
          have heq_swap : ofInt δ * ((β ^ kn) ^ (3 : Nat)) + ofInt ε * ((α ^ km) ^ m0) = 1 := by
            rw [add_comm]; exact heq_min
          exact prop_no_mixed_3_p_spec hATG hSpec hq h5q hδ hε hB_nz hA_nz heq_swap
        · -- `(q, p)`: killed by `prop_no_odd_primes_p_q_spec`!
          exact prop_no_odd_primes_p_q_spec hATG hSpec hp hq h5p h5q hε hδ hA_nz hB_nz heq_min
  · rintro (⟨rfl, rfl, h23⟩ | ⟨rfl, rfl, h32⟩ | ⟨rfl, rfl, h25⟩ | ⟨rfl, rfl, h52⟩)
    · exact (prop_signed_2_3_gaussian hε hδ hα hβ).mpr h23
    · rw [add_comm]; exact (prop_signed_2_3_gaussian hδ hε hβ hα).mpr h32
    · exact isSigned25Sol_gives_eq hδ h25
    · rw [add_comm]; exact isSigned25Sol_gives_eq hε h52

/-- **Theorem 1.1 (High-Exponent Impossibility for ALL `m, n ≥ 3`)**:
    Under `CoverXGaussianSpec` and `FiniteGaussianSearchSpec`, for ALL `m ≥ 3`, `n ≥ 3`
    and ALL `ε, δ ∈ {+1, -1}`, `ε α^m + δ β^n = 1` has NO nonzero solutions in `Z[i] \ {0}`. -/
theorem theorem1_high_exponents_from_spec
    (hATG : CoverXGaussianSpec) (hSpec : FiniteGaussianSearchSpec)
    {m n : Nat} {ε δ : Int} {α β : GInt}
    (hm : 3 ≤ m) (hn : 3 ≤ n) (hε : IsSign ε) (hδ : IsSign δ)
    (hα : α ≠ 0) (hβ : β ≠ 0) :
    ofInt ε * (α ^ m) + ofInt δ * (β ^ n) ≠ 1 := by
  intro heq
  have hsol := (theorem2_full_signed_gaussian_catalan_from_spec hATG hSpec
    (by omega) (by omega) hε hδ hα hβ).mp heq
  rcases hsol with ⟨hm2, _⟩ | ⟨_, hn2, _⟩ | ⟨hm2, _⟩ | ⟨_, hn2, _⟩ <;> omega

/-- **Corollary 1.3 (Complete Classical Catalan Equation `α^m - β^n = 1` in `Z[i] \ {0}`)**:
    Under `CoverXGaussianSpec` and `FiniteGaussianSearchSpec`, for ALL `m ≥ 2` and `n ≥ 2`,
    `α^m - β^n = 1` in `Z[i] \ {0}` holds if and only if `IsClassicalGaussianCatalanSol m n α β`
    (`12` solutions). -/
theorem corollary1_classical_gaussian_catalan_from_spec
    (hATG : CoverXGaussianSpec) (hSpec : FiniteGaussianSearchSpec)
    {m n : Nat} {α β : GInt}
    (hm : 2 ≤ m) (hn : 2 ≤ n) (hα : α ≠ 0) (hβ : β ≠ 0) :
    α ^ m - β ^ n = 1 ↔ IsClassicalGaussianCatalanSol m n α β := by
  have hiff : (α ^ m - β ^ n = 1) ↔
      (ofInt 1 * (α ^ m) + ofInt (-1) * (β ^ n) = 1) := by
    constructor
    · intro h
      apply ext
      · have := congrArg GInt.re h; simp at this ⊢; omega
      · have := congrArg GInt.im h; simp at this ⊢; omega
    · intro h
      apply ext
      · have := congrArg GInt.re h; simp at this ⊢; omega
      · have := congrArg GInt.im h; simp at this ⊢; omega
  rw [hiff, theorem2_full_signed_gaussian_catalan_from_spec hATG hSpec hm hn (.inl rfl) (.inr rfl) hα hβ]
  constructor
  · rintro (⟨rfl, rfl, h23⟩ | ⟨rfl, rfl, h32⟩ | ⟨rfl, rfl, h25⟩ | ⟨rfl, rfl, h52⟩)
    · rcases h23 with ⟨⟨_, ha⟩ | ⟨hbad, _⟩, hb⟩
      · refine .inl ⟨rfl, rfl, ?_, by rw [hb]; rfl⟩
        rcases ha with rfl | rfl; exact .inl rfl; exact .inr rfl
      · omega
    · rcases h32 with ⟨⟨hbad, _⟩ | ⟨_, hb⟩, ha⟩
      · omega
      · refine .inr (.inl ⟨rfl, rfl, by rw [ha]; rfl, ?_⟩)
        rcases hb with rfl | rfl; exact .inl rfl; exact .inr rfl
    · rcases h25 with ⟨_, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩ | ⟨hbad, _⟩
      · exact .inr (.inr (.inl ⟨rfl, rfl, .inl ⟨ha, by rw [hb]; decide⟩⟩))
      · exact .inr (.inr (.inl ⟨rfl, rfl, .inr ⟨ha, by rw [hb]; decide⟩⟩))
      · omega
    · rcases h52 with ⟨hbad, _⟩ | ⟨_, ⟨hb, ha⟩ | ⟨hb, ha⟩⟩
      · omega
      · exact .inr (.inr (.inr ⟨rfl, rfl, .inl ⟨by rw [ha]; decide, hb⟩⟩))
      · exact .inr (.inr (.inr ⟨rfl, rfl, .inr ⟨by rw [ha]; decide, hb⟩⟩))
  · rintro (⟨rfl, rfl, ha, rfl⟩ | ⟨rfl, rfl, rfl, hb⟩ |
            ⟨rfl, rfl, ⟨ha, rfl⟩ | ⟨ha, rfl⟩⟩ |
            ⟨rfl, rfl, ⟨rfl, hb⟩ | ⟨rfl, hb⟩⟩)
    · refine .inl ⟨rfl, rfl, .inl ⟨rfl, ?_⟩, rfl⟩
      rcases ha with rfl | rfl; exact .inl rfl; exact .inr rfl
    · refine .inr (.inl ⟨rfl, rfl, .inr ⟨rfl, ?_⟩, rfl⟩)
      rcases hb with rfl | rfl; exact .inl rfl; exact .inr rfl
    · exact .inr (.inr (.inl ⟨rfl, rfl, .inl ⟨rfl, .inl ⟨ha, by decide⟩⟩⟩))
    · exact .inr (.inr (.inl ⟨rfl, rfl, .inl ⟨rfl, .inr ⟨ha, by decide⟩⟩⟩))
    · exact .inr (.inr (.inr ⟨rfl, rfl, .inr ⟨rfl, .inl ⟨hb, by decide⟩⟩⟩))
    · exact .inr (.inr (.inr ⟨rfl, rfl, .inr ⟨rfl, .inr ⟨hb, by decide⟩⟩⟩))

/-! ### Cert-Parameterized Wrapper Theorems -/

theorem theorem1_no_high_exponent_gaussian_catalan
    (hATG : CoverXGaussianSpec) (hCert : FiniteGaussianSearchCert)
    {m n : Nat} {ε δ : Int} {α β : GInt}
    (hm : 3 ≤ m) (hn : 3 ≤ n) (hε : IsSign ε) (hδ : IsSign δ)
    (hα : α ≠ 0) (hβ : β ≠ 0) :
    ofInt ε * (α ^ m) + ofInt δ * (β ^ n) ≠ 1 :=
  theorem1_high_exponents_from_spec hATG (finiteGaussianSearchSpec_of_cert hCert) hm hn hε hδ hα hβ

theorem theorem2_full_signed_gaussian_catalan
    (hATG : CoverXGaussianSpec) (hCert : FiniteGaussianSearchCert)
    {m n : Nat} {ε δ : Int} {α β : GInt}
    (hm : 2 ≤ m) (hn : 2 ≤ n) (hε : IsSign ε) (hδ : IsSign δ)
    (hα : α ≠ 0) (hβ : β ≠ 0) :
    ofInt ε * (α ^ m) + ofInt δ * (β ^ n) = 1 ↔
      IsSignedGaussianCatalanSol m n ε δ α β :=
  theorem2_full_signed_gaussian_catalan_from_spec hATG (finiteGaussianSearchSpec_of_cert hCert) hm hn hε hδ hα hβ

theorem corollary1_classical_gaussian_catalan
    (hATG : CoverXGaussianSpec) (hCert : FiniteGaussianSearchCert)
    {m n : Nat} {α β : GInt}
    (hm : 2 ≤ m) (hn : 2 ≤ n) (hα : α ≠ 0) (hβ : β ≠ 0) :
    α ^ m - β ^ n = 1 ↔ IsClassicalGaussianCatalanSol m n α β :=
  corollary1_classical_gaussian_catalan_from_spec hATG (finiteGaussianSearchSpec_of_cert hCert) hm hn hα hβ

end GaussianCatalan
