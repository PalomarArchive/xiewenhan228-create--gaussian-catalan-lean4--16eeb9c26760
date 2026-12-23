module

/-
  GaussianCatalan/UnconditionalFamilies.lean
  Unconditional elimination of infinite exponent families over `Z[i] \ {0}`
  (zero custom axioms, zero sorry, pure core Lean 4 Init):
  1. `no_even_even_signed_catalan`: `ε α^(2k) + δ β^(2ℓ) ≠ 1` for ALL `k, ℓ ≥ 1` and `ε, δ ∈ {±1}`
     (simultaneously eliminating `(2, 2)`, `(2, 4)`, `(4, 2)`, `(4, 4)` including `α⁴ + β⁴ + 1 = 0`).
  2. `no_equal_odd_signed_catalan`: `ε α^k + δ β^k ≠ 1` for ALL odd `k = 2r + 1 ≥ 3` and `ε, δ ∈ {±1}`
     (simultaneously eliminating `(3, 3)` and all `(p, p)` via mod-2 norm parity + triangle gap).
-/

public import GaussianCatalan.UnitsAndATGBound

@[expose] public section

namespace GaussianCatalan

open GInt

/-! ## Section 1: All Even-Even Exponents `(2k, 2ℓ)` — Unconditional Elimination -/

/-- Every signed square `ε · z²` (`ε ∈ {±1}`) in `Z[i]` is a pure square `w²` (`w = z` or `i · z`). -/
theorem signed_sq_eq_sq {ε : Int} {z : GInt} (hε : IsSign ε) (hz : z ≠ 0) :
    ∃ w : GInt, w ≠ 0 ∧ ofInt ε * (z ^ (2 : Nat)) = w ^ (2 : Nat) := by
  rcases hε with rfl | rfl
  · refine ⟨z, hz, ?_⟩
    rw [pow_two]; apply ext <;> simp
  · refine ⟨iu * z, ?_, ?_⟩
    · intro h0
      rcases mul_eq_zero h0 with hi | hz0
      · exact absurd hi (by decide)
      · exact hz hz0
    · rw [pow_two, pow_two]
      apply ext <;> simp [iu] <;> grind

/-- In `Z[i]`, `X² - Y² = 1` forces `X = 0` or `Y = 0`. -/
theorem diff_of_squares_eq_one_forces_zero {X Y : GInt}
    (heq : X ^ (2 : Nat) - Y ^ (2 : Nat) = 1) : X = 0 ∨ Y = 0 := by
  have hfac : (X - Y) * (X + Y) = 1 := by
    rw [← heq, pow_two, pow_two]
    apply ext <;> simp <;> grind
  have hu : IsUnitG (X - Y) := ⟨X + Y, hfac⟩
  rcases unit_cases hu with h1 | hm1 | hi | hmi
  · -- X - Y = 1 => X + Y = 1 => 2Y = 0 => Y = 0
    right
    rw [h1, one_mul] at hfac
    apply ext
    · have c1 := congrArg GInt.re h1; have c2 := congrArg GInt.re hfac; simp at c1 c2 ⊢; omega
    · have c1 := congrArg GInt.im h1; have c2 := congrArg GInt.im hfac; simp at c1 c2 ⊢; omega
  · -- X - Y = -1 => X + Y = -1 => 2Y = 0 => Y = 0
    right
    rw [hm1] at hfac
    have hsum : X + Y = -1 := by
      apply mul_left_cancel (by decide : (-1 : GInt) ≠ 0)
      rw [hfac]; decide
    apply ext
    · have c1 := congrArg GInt.re hm1; have c2 := congrArg GInt.re hsum; simp at c1 c2 ⊢; omega
    · have c1 := congrArg GInt.im hm1; have c2 := congrArg GInt.im hsum; simp at c1 c2 ⊢; omega
  · -- X - Y = i => X + Y = -i => 2X = 0 => X = 0
    left
    rw [hi] at hfac
    have hsum : X + Y = -iu := by
      apply mul_left_cancel (by decide : iu ≠ 0)
      rw [hfac]; decide
    apply ext
    · have c1 := congrArg GInt.re hi; have c2 := congrArg GInt.re hsum; simp [iu] at c1 c2 ⊢; omega
    · have c1 := congrArg GInt.im hi; have c2 := congrArg GInt.im hsum; simp [iu] at c1 c2 ⊢; omega
  · -- X - Y = -i => X + Y = i => 2X = 0 => X = 0
    left
    rw [hmi] at hfac
    have hsum : X + Y = iu := by
      apply mul_left_cancel (by decide : (-iu : GInt) ≠ 0)
      rw [hfac]; decide
    apply ext
    · have c1 := congrArg GInt.re hmi; have c2 := congrArg GInt.re hsum; simp [iu] at c1 c2 ⊢; omega
    · have c1 := congrArg GInt.im hmi; have c2 := congrArg GInt.im hsum; simp [iu] at c1 c2 ⊢; omega

/-- **Unconditional Even-Even Theorem**: For all `k, ℓ ≥ 1` and all signs `ε, δ ∈ {±1}`,
    `ε α^(2k) + δ β^(2ℓ) = 1` has NO solutions in `(Z[i] \ {0})²`. -/
theorem no_even_even_signed_catalan {k l : Nat} {ε δ : Int} {α β : GInt}
    (_hk : 1 ≤ k) (_hl : 1 ≤ l) (hε : IsSign ε) (hδ : IsSign δ)
    (hα : α ≠ 0) (hβ : β ≠ 0) :
    ofInt ε * (α ^ (2 * k)) + ofInt δ * (β ^ (2 * l)) ≠ 1 := by
  intro heq
  have hαk_nz : α ^ k ≠ 0 := by
    intro h0
    have hn : (norm α) ^ k = 0 := by rw [← norm_pow, h0]; rfl
    have := int_pow_pos (norm_pos hα) k; omega
  have hβl_nz : β ^ l ≠ 0 := by
    intro h0
    have hn : (norm β) ^ l = 0 := by rw [← norm_pow, h0]; rfl
    have := int_pow_pos (norm_pos hβ) l; omega
  have hpow1 : α ^ (2 * k) = (α ^ k) ^ (2 : Nat) := by
    rw [Nat.mul_comm, pow_mul]
  have hpow2 : β ^ (2 * l) = (β ^ l) ^ (2 : Nat) := by
    rw [Nat.mul_comm, pow_mul]
  have hnegδ : IsSign (-δ) := by
    rcases hδ with rfl | rfl
    · exact .inr rfl
    · exact .inl rfl
  obtain ⟨X, hX0, hX⟩ := signed_sq_eq_sq hε hαk_nz
  obtain ⟨Y, hY0, hY⟩ := signed_sq_eq_sq hnegδ hβl_nz
  have hdiff : X ^ (2 : Nat) - Y ^ (2 : Nat) = 1 := by
    rw [← hX, ← hY, ← hpow1, ← hpow2, ← heq]
    apply ext <;> simp <;> grind
  rcases diff_of_squares_eq_one_forces_zero hdiff with rfl | rfl
  · exact hX0 rfl
  · exact hY0 rfl

/-! ## Section 2: All Equal Odd Exponents `(2r + 1, 2r + 1)` (`k ≥ 3`) — Unconditional Elimination -/

/-- Exact algebraic Cauchy-Schwarz / reverse-triangle inequality for `GInt` norms:
    `(N(x) - N(y))² ≤ N(x - y) · (2 N(x) + 2 N(y) - N(x - y))`. -/
theorem norm_diff_sq_le (x y : GInt) :
    (norm x - norm y) * (norm x - norm y) ≤
      norm (x - y) * (2 * norm x + 2 * norm y - norm (x - y)) := by
  have hid : norm (x - y) * (2 * norm x + 2 * norm y - norm (x - y)) -
      (norm x - norm y) * (norm x - norm y) =
      4 * ((x.re * y.im - x.im * y.re) * (x.re * y.im - x.im * y.re)) := by
    unfold norm; simp; grind
  have hsq := int_sq_nonneg (x.re * y.im - x.im * y.re)
  omega

theorem int_pow_add (x : Int) (a : Nat) : ∀ b : Nat, x ^ (a + b) = (x ^ a) * (x ^ b)
  | 0 => by simp
  | b + 1 => by
    rw [Nat.add_succ, Int.pow_succ, Int.pow_succ, int_pow_add x a b]; grind

/-- For `1 ≤ n1 < n2` and `3 ≤ k`, `n2^k - n1^k ≥ 3 · n1^(k - 1) + 4`. -/
theorem pow_diff_ge_three_base {n1 n2 : Int} (hn1 : 1 ≤ n1) (hlt : n1 < n2) :
    ∀ k : Nat, 3 ≤ k → 3 * (n1 ^ (k - 1)) + 4 ≤ n2 ^ k - n1 ^ k
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, _ => by
    change 3 * (n1 ^ (2 : Nat)) + 4 ≤ n2 ^ (3 : Nat) - n1 ^ (3 : Nat)
    have hle : n1 + 1 ≤ n2 := by omega
    have hp3 : (n1 + 1) ^ (3 : Nat) ≤ n2 ^ (3 : Nat) :=
      int_pow_ge_of_ge (by omega) hle 3
    have hexp : (n1 + 1) ^ (3 : Nat) - n1 ^ (3 : Nat) - (3 * (n1 ^ (2 : Nat)) + 4) =
        3 * n1 - 3 := by
      simp [Int.pow_succ]; grind
    omega
  | m + 4, _ => by
    have ih := pow_diff_ge_three_base hn1 hlt (m + 3) (by omega)
    have hsub_ih : (m + 3) - 1 = m + 2 := by omega
    rw [hsub_ih] at ih
    have hdecomp : n2 ^ (m + 4) - n1 ^ (m + 4) =
        n2 * (n2 ^ (m + 3) - n1 ^ (m + 3)) + (n2 - n1) * (n1 ^ (m + 3)) := by
      rw [Int.pow_succ n2 (m + 3), Int.pow_succ n1 (m + 3)]; grind
    have hle : n1 + 1 ≤ n2 := by omega
    have h1 : 1 ≤ n1 ^ (m + 2) := int_pow_ge_one hn1 (m + 2)
    have h2 : 1 ≤ n1 ^ (m + 3) := int_pow_ge_one hn1 (m + 3)
    have hmul : (n1 + 1) * (3 * (n1 ^ (m + 2)) + 4) ≤ n2 * (n2 ^ (m + 3) - n1 ^ (m + 3)) :=
      Int.mul_le_mul hle ih (by omega) (by omega)
    have hexp : (n1 + 1) * (3 * (n1 ^ (m + 2)) + 4) =
        3 * (n1 ^ (m + 3)) + 3 * (n1 ^ (m + 2)) + 4 * n1 + 4 := by
      rw [Int.pow_succ n1 (m + 2)]; grind
    have hrem_nn : 0 ≤ (n2 - n1) * (n1 ^ (m + 3)) :=
      Int.mul_nonneg (by omega) (by omega)
    have hsub_idx : (m + 4) - 1 = m + 3 := by omega
    rw [hsub_idx, hdecomp]
    omega

/-- Strict norm-gap bound: for `1 ≤ n1 < n2` and `3 ≤ k`,
    `2 · (n2^k + n1^k) < (n2^k - n1^k)²`. -/
theorem pow_gap_gt_two_sum {n1 n2 : Int} {k : Nat}
    (hn1 : 1 ≤ n1) (hlt : n1 < n2) (hk : 3 ≤ k) :
    2 * (n2 ^ k + n1 ^ k) < (n2 ^ k - n1 ^ k) * (n2 ^ k - n1 ^ k) := by
  let D := n2 ^ k - n1 ^ k
  let M := n1 ^ (k - 1)
  change 2 * (n2 ^ k + n1 ^ k) < D * D
  have hD_ge : 3 * M + 4 ≤ D := pow_diff_ge_three_base hn1 hlt k hk
  have hM_ge1 : 1 ≤ M := int_pow_ge_one hn1 (k - 1)
  have h2k : M * M = (n1 ^ k) * (n1 ^ (k - 2)) := by
    dsimp [M]
    rw [← int_pow_add, ← int_pow_add]
    have hexp : (k - 1) + (k - 1) = k + (k - 2) := by omega
    rw [hexp]
  have hk2_ge1 : 1 ≤ n1 ^ (k - 2) := int_pow_ge_one hn1 (k - 2)
  have hnk_ge1 : 1 ≤ n1 ^ k := int_pow_ge_one hn1 k
  have hMM_ge : n1 ^ k ≤ M * M := by
    rw [h2k]
    have hmul1 := Int.mul_le_mul_of_nonneg_left hk2_ge1 (by omega : 0 ≤ n1 ^ k)
    rw [Int.mul_one] at hmul1
    exact hmul1
  have hD_prod : (3 * M + 4) * (3 * M + 2) ≤ D * (D - 2) :=
    Int.mul_le_mul hD_ge (by omega) (by omega) (by omega)
  have hexp_prod : (3 * M + 4) * (3 * M + 2) = 9 * (M * M) + 18 * M + 8 := by grind
  have hident : D * D - 2 * (n2 ^ k + n1 ^ k) = D * (D - 2) - 4 * (n1 ^ k) := by
    dsimp [D]; grind
  omega

/-- **Unconditional Equal-Odd-Exponent Theorem**: For EVERY odd integer `k = 2r + 1 ≥ 3`
    (including `(3, 3)` and all odd prime pairs `(p, p)`), `ε α^k + δ β^k = 1` has NO solutions
    in `(Z[i] \ {0})²`. -/
theorem no_equal_odd_signed_catalan {r : Nat} {ε δ : Int} {α β : GInt}
    (hr : 1 ≤ r) (hε : IsSign ε) (hδ : IsSign δ)
    (hα : α ≠ 0) (hβ : β ≠ 0) :
    ofInt ε * (α ^ (2 * r + 1)) + ofInt δ * (β ^ (2 * r + 1)) ≠ 1 := by
  intro heq
  let k := 2 * r + 1
  have hk3 : 3 ≤ k := by omega
  have hsign_pow : ∀ {s : Int} (hs : IsSign s) (z : GInt),
      (ofInt s * z) ^ (2 * r + 1) = ofInt s * (z ^ (2 * r + 1)) := by
    intro s hs z
    rcases hs with rfl | rfl
    · have h1 : ofInt 1 = (1 : GInt) := rfl
      rw [h1, one_mul, one_mul]
    · rw [neg_one_mul, neg_one_mul, neg_pow_odd]
  have hnegδ : IsSign (-δ) := by
    rcases hδ with rfl | rfl
    · exact .inr rfl
    · exact .inl rfl
  let γ2 := ofInt ε * α
  let γ1 := ofInt (-δ) * β
  have hdiff : (γ2 ^ k) - (γ1 ^ k) = 1 := by
    change (ofInt ε * α) ^ (2 * r + 1) - (ofInt (-δ) * β) ^ (2 * r + 1) = 1
    rw [hsign_pow hε α, hsign_pow hnegδ β]
    apply ext
    · have := congrArg GInt.re heq; simp at this ⊢; grind
    · have := congrArg GInt.im heq; simp at this ⊢; grind
  let x := γ2 ^ k
  let y := γ1 ^ k
  have hx_eq : x = y + 1 := by
    apply ext
    · have := congrArg GInt.re hdiff; simp [x, y] at this ⊢; omega
    · have := congrArg GInt.im hdiff; simp [x, y] at this ⊢; omega
  have hnorm_diff_odd : norm x - norm y = 2 * y.re + 1 := by
    rw [hx_eq]; unfold norm; simp; grind
  have hnorm_xy_ne : norm x ≠ norm y := by omega
  have hnx : norm x = (norm γ2) ^ k := norm_pow γ2 k
  have hny : norm y = (norm γ1) ^ k := norm_pow γ1 k
  have hnγ_ne : norm γ2 ≠ norm γ1 := by
    intro heqn; apply hnorm_xy_ne; rw [hnx, hny, heqn]
  have hnγ1_ge1 : 1 ≤ norm γ1 := by
    have : norm γ1 = norm β := by
      dsimp [γ1]; rw [norm_mul, norm_ofInt]; rcases hδ with rfl | rfl <;> simp
    rw [this]; exact norm_pos hβ
  have hnγ2_ge1 : 1 ≤ norm γ2 := by
    have : norm γ2 = norm α := by
      dsimp [γ2]; rw [norm_mul, norm_ofInt]; rcases hε with rfl | rfl <;> simp
    rw [this]; exact norm_pos hα
  have hcs := norm_diff_sq_le x y
  have hxy1 : norm (x - y) = 1 := by
    change norm ((γ2 ^ k) - (γ1 ^ k)) = 1; rw [hdiff]; rfl
  rw [hxy1, Int.one_mul] at hcs
  by_cases hlt : norm γ1 < norm γ2
  · have hgap := pow_gap_gt_two_sum hnγ1_ge1 hlt hk3
    rw [← hnx, ← hny] at hgap
    omega
  · have hlt2 : norm γ2 < norm γ1 := by omega
    have hgap := pow_gap_gt_two_sum hnγ2_ge1 hlt2 hk3
    rw [← hnx, ← hny] at hgap
    have hsym : (norm y - norm x) * (norm y - norm x) = (norm x - norm y) * (norm x - norm y) := by grind
    omega

end GaussianCatalan
