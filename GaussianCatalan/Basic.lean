module

@[expose] public section

/-
  GaussianCatalan/Basic.lean
  Exact arithmetic, centered Euclidean division, Bézout GCD, primality of
  π₂ = 1 + i and inert prime 3, and UFD coprime power splitting for the ring
  of Gaussian integers G = Z[i] (i² + 1 = 0) and for natural integers.
  100% self-contained in core Lean 4 (v4.37.1, Init only), zero external dependencies, zero sorry.
-/

macro "by_contra " h:ident : tactic => `(tactic| refine Classical.byContradiction (fun $h => ?_))

namespace GaussianCatalan

/-! ### Elementary Integer Order Helpers -/

theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -x := by omega
    have hm : (-x) * (-x) = x * x := by grind
    rw [← hm]; exact Int.mul_nonneg hn hn

theorem int_sq_eq_zero {x : Int} (h : x * x = 0) : x = 0 := by
  rcases Int.mul_eq_zero.mp h with h0 | h0 <;> exact h0

theorem int_sq_ge_of_ge {a x : Int} (ha : 0 ≤ a) (hx : a ≤ x) : a * a ≤ x * x :=
  Int.mul_le_mul hx hx ha (by omega)

theorem int_sq_ge_of_le_neg {a x : Int} (ha : 0 ≤ a) (hx : x ≤ -a) : a * a ≤ x * x := by
  have h1 : a ≤ -x := by omega
  have h2 : a * a ≤ (-x) * (-x) := Int.mul_le_mul h1 h1 ha (by omega)
  have hm : (-x) * (-x) = x * x := by grind
  rwa [hm] at h2

theorem int_sq_le_of_abs_le {x N : Int} (hN : 0 ≤ N) (hlo : -N ≤ x) (hhi : x ≤ N) :
    x * x ≤ N * N := by
  by_cases hx : 0 ≤ x
  · exact Int.mul_le_mul hhi hhi hx hN
  · have hnx : 0 ≤ -x := by omega
    have hnhi : -x ≤ N := by omega
    have hmul : (-x) * (-x) ≤ N * N := Int.mul_le_mul hnhi hnhi hnx hN
    have hm : (-x) * (-x) = x * x := by grind
    rwa [hm] at hmul

theorem int_pow_pos {x : Int} (hx : 0 < x) : ∀ k : Nat, 0 < x ^ k
  | 0 => by simp
  | k + 1 => by
    rw [Int.pow_succ]
    exact Int.mul_pos (int_pow_pos hx k) hx

theorem int_pow_ge_one {x : Int} (hx : 1 ≤ x) : ∀ k : Nat, 1 ≤ x ^ k
  | 0 => by simp
  | k + 1 => by
    rw [Int.pow_succ]
    have ih := int_pow_ge_one hx k
    have := Int.mul_le_mul ih hx (by decide) (by omega)
    omega

theorem int_pow_ge_of_ge {a b : Int} (ha : 0 ≤ a) (hab : a ≤ b) : ∀ k : Nat, a ^ k ≤ b ^ k
  | 0 => by simp
  | k + 1 => by
    rw [Int.pow_succ, Int.pow_succ]
    have hpow_nn : 0 ≤ a ^ k := by
      induction k with
      | zero => simp
      | succ m ih => rw [Int.pow_succ]; exact Int.mul_nonneg ih ha
    exact Int.mul_le_mul (int_pow_ge_of_ge ha hab k) hab ha (by
      have := int_pow_ge_of_ge ha hab k; omega)

/-- A Gaussian integer `re + im * i`, where `i² = -1`. -/
structure GInt where
  re : Int
  im : Int
  deriving DecidableEq, Repr

namespace GInt

def ofInt (n : Int) : GInt := ⟨n, 0⟩

instance : OfNat GInt n := ⟨⟨Int.ofNat n, 0⟩⟩

def zero : GInt := ⟨0, 0⟩
def one  : GInt := ⟨1, 0⟩
/-- The imaginary unit `i`, satisfying `i² = -1`. -/
def iu   : GInt := ⟨0, 1⟩
/-- The ramified prime `π₂ = 1 + i` above `2`, satisfying `2 = -i · π₂²` and `N(π₂) = 2`. -/
def pi2  : GInt := ⟨1, 1⟩

def add (x y : GInt) : GInt := ⟨x.re + y.re, x.im + y.im⟩
def neg (x : GInt) : GInt := ⟨-x.re, -x.im⟩
def sub (x y : GInt) : GInt := ⟨x.re - y.re, x.im - y.im⟩
def mul (x y : GInt) : GInt :=
  ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re⟩

/-- Complex conjugation `conj(a + bi) = a - bi`. -/
def conj (x : GInt) : GInt := ⟨x.re, -x.im⟩

/-- Algebraic norm `N(a + bi) = |a + bi|² = a² + b²`. -/
def norm (x : GInt) : Int := x.re * x.re + x.im * x.im

def gpow (x : GInt) : Nat → GInt
  | 0 => 1
  | k + 1 => mul (gpow x k) x

instance : Add GInt := ⟨add⟩
instance : Neg GInt := ⟨neg⟩
instance : Sub GInt := ⟨sub⟩
instance : Mul GInt := ⟨mul⟩
instance : Pow GInt Nat := ⟨gpow⟩

@[ext]
theorem ext {x y : GInt} (hre : x.re = y.re) (him : x.im = y.im) : x = y := by
  cases x; cases y; simp_all

@[simp] theorem ofNat_re (n : Nat) : (OfNat.ofNat n : GInt).re = Int.ofNat n := rfl
@[simp] theorem ofNat_im (n : Nat) : (OfNat.ofNat n : GInt).im = 0 := rfl
@[simp] theorem zero_re : (0 : GInt).re = 0 := rfl
@[simp] theorem zero_im : (0 : GInt).im = 0 := rfl
@[simp] theorem one_re  : (1 : GInt).re = 1 := rfl
@[simp] theorem one_im  : (1 : GInt).im = 0 := rfl
@[simp] theorem ofInt_re (n : Int) : (ofInt n).re = n := rfl
@[simp] theorem ofInt_im (n : Int) : (ofInt n).im = 0 := rfl
@[simp] theorem add_re (x y : GInt) : (x + y).re = x.re + y.re := rfl
@[simp] theorem add_im (x y : GInt) : (x + y).im = x.im + y.im := rfl
@[simp] theorem neg_re (x : GInt) : (-x).re = -x.re := rfl
@[simp] theorem neg_im (x : GInt) : (-x).im = -x.im := rfl
@[simp] theorem sub_re (x y : GInt) : (x - y).re = x.re - y.re := rfl
@[simp] theorem sub_im (x y : GInt) : (x - y).im = x.im - y.im := rfl
@[simp] theorem mul_re (x y : GInt) : (x * y).re = x.re * y.re - x.im * y.im := rfl
@[simp] theorem mul_im (x y : GInt) : (x * y).im = x.re * y.im + x.im * y.re := rfl
@[simp] theorem conj_re (x : GInt) : (conj x).re = x.re := rfl
@[simp] theorem conj_im (x : GInt) : (conj x).im = -x.im := rfl

@[simp] theorem pow_zero (x : GInt) : x ^ (0 : Nat) = 1 := rfl
@[simp] theorem pow_succ (x : GInt) (k : Nat) : x ^ (k + 1) = (x ^ k) * x := rfl

theorem one_mul (x : GInt) : 1 * x = x := by apply ext <;> simp
theorem mul_one (x : GInt) : x * 1 = x := by apply ext <;> simp
theorem zero_mul (x : GInt) : 0 * x = 0 := by apply ext <;> simp
theorem mul_zero (x : GInt) : x * 0 = 0 := by apply ext <;> simp

theorem pow_one (x : GInt) : x ^ (1 : Nat) = x := one_mul x
theorem pow_two (x : GInt) : x ^ (2 : Nat) = x * x := by
  change ((1 : GInt) * x) * x = x * x; rw [one_mul]
theorem pow_three (x : GInt) : x ^ (3 : Nat) = x * x * x := by
  change (((1 : GInt) * x) * x) * x = x * x * x; rw [one_mul]
theorem pow_four (x : GInt) : x ^ (4 : Nat) = x * x * x * x := by
  change ((((1 : GInt) * x) * x) * x) * x = x * x * x * x; rw [one_mul]

/-! ### Commutative Ring Identities -/

theorem add_comm (x y : GInt) : x + y = y + x := by apply ext <;> simp <;> omega
theorem add_assoc (x y z : GInt) : x + y + z = x + (y + z) := by apply ext <;> simp <;> omega
theorem zero_add (x : GInt) : 0 + x = x := by apply ext <;> simp
theorem add_zero (x : GInt) : x + 0 = x := by apply ext <;> simp
theorem add_neg_cancel (x : GInt) : x + (-x) = 0 := by apply ext <;> simp <;> omega
theorem neg_add_cancel (x : GInt) : (-x) + x = 0 := by apply ext <;> simp <;> omega
theorem sub_eq_add_neg (x y : GInt) : x - y = x + (-y) := by apply ext <;> simp <;> omega
theorem sub_self (x : GInt) : x - x = 0 := by apply ext <;> simp

theorem mul_comm (x y : GInt) : x * y = y * x := by apply ext <;> simp <;> grind
theorem mul_assoc (x y z : GInt) : x * y * z = x * (y * z) := by apply ext <;> simp <;> grind
theorem left_distrib (x y z : GInt) : x * (y + z) = x * y + x * z := by apply ext <;> simp <;> grind
theorem right_distrib (x y z : GInt) : (x + y) * z = x * z + y * z := by apply ext <;> simp <;> grind
theorem mul_sub (x y z : GInt) : x * (y - z) = x * y - x * z := by apply ext <;> simp <;> grind
theorem sub_mul (x y z : GInt) : (x - y) * z = x * z - y * z := by apply ext <;> simp <;> grind
theorem neg_mul (x y : GInt) : (-x) * y = -(x * y) := by apply ext <;> simp <;> grind
theorem mul_neg (x y : GInt) : x * (-y) = -(x * y) := by apply ext <;> simp <;> grind
theorem neg_neg (x : GInt) : -(-x) = x := by apply ext <;> simp

theorem ofInt_add (a b : Int) : ofInt (a + b) = ofInt a + ofInt b := by apply ext <;> simp
theorem ofInt_sub (a b : Int) : ofInt (a - b) = ofInt a - ofInt b := by apply ext <;> simp
theorem ofInt_neg (a : Int) : ofInt (-a) = -ofInt a := by apply ext <;> simp
theorem ofInt_mul (a b : Int) : ofInt (a * b) = ofInt a * ofInt b := by apply ext <;> simp
theorem ofInt_inj {a b : Int} (h : ofInt a = ofInt b) : a = b := congrArg GInt.re h

theorem ofInt_pow (a : Int) : ∀ k : Nat, ofInt (a ^ k) = (ofInt a) ^ k
  | 0 => by apply ext <;> simp
  | k + 1 => by rw [Int.pow_succ, ofInt_mul, ofInt_pow a k, pow_succ]

theorem mul_pow (x y : GInt) : ∀ k : Nat, (x * y) ^ k = x ^ k * y ^ k
  | 0 => by apply ext <;> simp
  | k + 1 => by
    rw [pow_succ, pow_succ, pow_succ, mul_pow x y k]
    apply ext <;> simp <;> grind

theorem pow_add (x : GInt) (m : Nat) : ∀ n : Nat, x ^ (m + n) = x ^ m * x ^ n
  | 0 => by simp [mul_one]
  | n + 1 => by rw [Nat.add_succ, pow_succ, pow_succ, pow_add x m n, mul_assoc]

theorem pow_mul (x : GInt) (m : Nat) : ∀ n : Nat, x ^ (m * n) = (x ^ m) ^ n
  | 0 => rfl
  | n + 1 => by rw [Nat.mul_succ, pow_add, pow_succ, pow_mul x m n]

theorem neg_one_mul (x : GInt) : ofInt (-1) * x = -x := by apply ext <;> simp <;> grind

theorem neg_pow_even (x : GInt) : ∀ k : Nat, (-x) ^ (2 * k) = x ^ (2 * k)
  | 0 => rfl
  | k + 1 => by
    have hstep : 2 * (k + 1) = 2 * k + 2 := by omega
    rw [hstep, pow_add (-x) (2 * k) 2, pow_add x (2 * k) 2, neg_pow_even x k, pow_two, pow_two]
    apply ext <;> simp <;> grind

theorem neg_pow_odd (x : GInt) : ∀ k : Nat, (-x) ^ (2 * k + 1) = -(x ^ (2 * k + 1)) := by
  intro k
  rw [pow_succ, neg_pow_even x k, pow_succ, mul_neg]

/-! ### Conjugation and Norm -/

theorem conj_add (x y : GInt) : conj (x + y) = conj x + conj y := by apply ext <;> simp <;> omega
theorem conj_sub (x y : GInt) : conj (x - y) = conj x - conj y := by apply ext <;> simp <;> omega
theorem conj_neg (x : GInt) : conj (-x) = -conj x := by apply ext <;> simp <;> omega
theorem conj_mul (x y : GInt) : conj (x * y) = conj x * conj y := by apply ext <;> simp <;> grind
theorem conj_conj (x : GInt) : conj (conj x) = x := by apply ext <;> simp
theorem conj_ofInt (n : Int) : conj (ofInt n) = ofInt n := by apply ext <;> simp

theorem conj_pow (x : GInt) : ∀ k : Nat, conj (x ^ k) = (conj x) ^ k
  | 0 => rfl
  | k + 1 => by rw [pow_succ, conj_mul, conj_pow x k, pow_succ]

theorem mul_conj (x : GInt) : x * conj x = ofInt (norm x) := by
  apply ext <;> simp [norm] <;> grind

theorem conj_mul_self (x : GInt) : conj x * x = ofInt (norm x) := by
  rw [mul_comm, mul_conj]

theorem norm_nonneg (x : GInt) : 0 ≤ norm x := by
  unfold norm
  have h1 := int_sq_nonneg x.re
  have h2 := int_sq_nonneg x.im
  omega

theorem norm_eq_zero_iff (x : GInt) : norm x = 0 ↔ x = 0 := by
  constructor
  · intro h
    unfold norm at h
    have h1 := int_sq_nonneg x.re
    have h2 := int_sq_nonneg x.im
    have hre : x.re = 0 := int_sq_eq_zero (by omega)
    have him : x.im = 0 := int_sq_eq_zero (by omega)
    exact ext hre him
  · rintro rfl; rfl

theorem norm_pos {x : GInt} (hx : x ≠ 0) : 0 < norm x := by
  have hnn := norm_nonneg x
  have hnz : norm x ≠ 0 := fun h0 => hx ((norm_eq_zero_iff x).mp h0)
  omega

theorem norm_mul (x y : GInt) : norm (x * y) = norm x * norm y := by
  unfold norm; simp; grind

theorem norm_neg (x : GInt) : norm (-x) = norm x := by
  unfold norm; simp; grind

theorem norm_conj (x : GInt) : norm (conj x) = norm x := by
  unfold norm; simp; grind

theorem norm_ofInt (n : Int) : norm (ofInt n) = n * n := by
  unfold norm; simp

theorem norm_pow (x : GInt) : ∀ k : Nat, norm (x ^ k) = (norm x) ^ k
  | 0 => by simp [norm]
  | k + 1 => by rw [pow_succ, norm_mul, norm_pow x k, Int.pow_succ]

theorem mul_eq_zero {x y : GInt} (h : x * y = 0) : x = 0 ∨ y = 0 := by
  have hn : norm x * norm y = 0 := by rw [← norm_mul, h]; rfl
  rcases Int.mul_eq_zero.mp hn with hx | hy
  · exact .inl ((norm_eq_zero_iff x).mp hx)
  · exact .inr ((norm_eq_zero_iff y).mp hy)

theorem mul_left_cancel {a x y : GInt} (ha : a ≠ 0) (h : a * x = a * y) : x = y := by
  have hsub : a * (x - y) = 0 := by rw [mul_sub, h, sub_self]
  rcases mul_eq_zero hsub with h0 | h0
  · exact absurd h0 ha
  · apply ext
    · have : (x - y).re = 0 := congrArg GInt.re h0; simp at this; omega
    · have : (x - y).im = 0 := congrArg GInt.im h0; simp at this; omega

/-! ### Special Elements `iu` and `pi2` -/

theorem iu_sq : iu ^ (2 : Nat) = -1 := by decide
theorem iu_pow_four : iu ^ (4 : Nat) = 1 := by decide
theorem norm_iu : norm iu = 1 := by decide
theorem pi2_sq : pi2 ^ (2 : Nat) = ofInt 2 * iu := by decide
theorem pi2_pow_four : pi2 ^ (4 : Nat) = ofInt (-4) := by decide
theorem norm_pi2 : norm pi2 = 2 := by decide

/-- No Gaussian integer has norm `3` (`a² + b² ≠ 3`, since squares are `0, 1 mod 4`). -/
theorem norm_ne_three (z : GInt) : norm z ≠ 3 := by
  intro h
  unfold norm at h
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
  simp at h ha_le hb_le
  have ha_c : a = -1 ∨ a = 0 ∨ a = 1 := by omega
  have hb_c : b = -1 ∨ b = 0 ∨ b = 1 := by omega
  rcases ha_c with rfl | rfl | rfl <;> rcases hb_c with rfl | rfl | rfl <;> omega

/-! ### Divisibility and the Four Units `{1, -1, i, -i}` -/

def DvdG (a b : GInt) : Prop := ∃ c : GInt, b = a * c

infix:50 " ∣₉ " => DvdG

theorem dvdG_refl (a : GInt) : a ∣₉ a := ⟨1, (mul_one a).symm⟩
theorem dvdG_zero (a : GInt) : a ∣₉ 0 := ⟨0, (mul_zero a).symm⟩

theorem dvdG_trans {a b c : GInt} (h1 : a ∣₉ b) (h2 : b ∣₉ c) : a ∣₉ c := by
  rcases h1 with ⟨u, rfl⟩; rcases h2 with ⟨v, rfl⟩
  exact ⟨u * v, mul_assoc a u v⟩

theorem dvdG_add {a x y : GInt} (hx : a ∣₉ x) (hy : a ∣₉ y) : a ∣₉ (x + y) := by
  rcases hx with ⟨u, rfl⟩; rcases hy with ⟨v, rfl⟩
  exact ⟨u + v, (left_distrib a u v).symm⟩

theorem dvdG_neg {a x : GInt} (hx : a ∣₉ x) : a ∣₉ (-x) := by
  rcases hx with ⟨u, rfl⟩; exact ⟨-u, (mul_neg a u).symm⟩

theorem dvdG_sub {a x y : GInt} (hx : a ∣₉ x) (hy : a ∣₉ y) : a ∣₉ (x - y) := by
  rw [sub_eq_add_neg]; exact dvdG_add hx (dvdG_neg hy)

theorem dvdG_mul_right {a b : GInt} (c : GInt) (h : a ∣₉ b) : a ∣₉ (b * c) := by
  rcases h with ⟨u, rfl⟩; exact ⟨u * c, mul_assoc a u c⟩

theorem dvdG_mul_left {a b : GInt} (c : GInt) (h : a ∣₉ b) : a ∣₉ (c * b) := by
  rw [mul_comm]; exact dvdG_mul_right c h

theorem norm_dvd_of_dvdG {a b : GInt} (h : a ∣₉ b) : norm a ∣ norm b := by
  rcases h with ⟨c, rfl⟩; exact ⟨norm c, norm_mul a c⟩

def IsUnitG (u : GInt) : Prop := ∃ v : GInt, u * v = 1

theorem isUnitG_iff_norm_eq_one (u : GInt) : IsUnitG u ↔ norm u = 1 := by
  constructor
  · rintro ⟨v, huv⟩
    have hn : norm u * norm v = 1 := by rw [← norm_mul, huv]; rfl
    have h1 := norm_nonneg u
    have h2 := norm_nonneg v
    have hle1 : norm u ≤ 1 := by
      by_contra hgt
      have hge2 : 2 ≤ norm u := by omega
      have hv1 : 1 ≤ norm v := by
        by_contra hv0
        have h0 : norm v = 0 := by omega
        rw [h0] at hn; omega
      have := Int.mul_le_mul hge2 hv1 (by decide) (by omega)
      omega
    have hne0 : norm u ≠ 0 := by intro h0; rw [h0] at hn; simp at hn
    omega
  · intro hn
    exact ⟨conj u, by rw [mul_conj, hn]; rfl⟩

theorem isUnitG_mul {u v : GInt} (hu : IsUnitG u) (hv : IsUnitG v) : IsUnitG (u * v) := by
  rw [isUnitG_iff_norm_eq_one] at *; rw [norm_mul, hu, hv]; rfl

theorem isUnitG_of_mul_isUnitG_left {u v : GInt} (h : IsUnitG (u * v)) : IsUnitG u := by
  rcases h with ⟨w, hw⟩; exact ⟨v * w, by rw [← mul_assoc, hw]⟩

theorem isUnitG_pow {u : GInt} (hu : IsUnitG u) : ∀ k : Nat, IsUnitG (u ^ k)
  | 0 => ⟨1, rfl⟩
  | k + 1 => isUnitG_mul (isUnitG_pow hu k) hu

/-- Exhaustive classification of the 4 units `{1, -1, i, -i}` of `Z[i]`. -/
theorem unit_cases {u : GInt} (hu : IsUnitG u) :
    u = 1 ∨ u = -1 ∨ u = iu ∨ u = -iu := by
  have hn : norm u = 1 := (isUnitG_iff_norm_eq_one u).mp hu
  unfold norm at hn
  have h1 := int_sq_nonneg u.re
  have h2 := int_sq_nonneg u.im
  have ha_le : u.re ≤ 1 ∧ -1 ≤ u.re := by
    constructor
    · by_contra hgt; have := int_sq_ge_of_ge (by decide : (0 : Int) ≤ 2) (by omega : 2 ≤ u.re); omega
    · by_contra hlt; have := int_sq_ge_of_le_neg (by decide : (0 : Int) ≤ 2) (by omega : u.re ≤ -2); omega
  have hb_le : u.im ≤ 1 ∧ -1 ≤ u.im := by
    constructor
    · by_contra hgt; have := int_sq_ge_of_ge (by decide : (0 : Int) ≤ 2) (by omega : 2 ≤ u.im); omega
    · by_contra hlt; have := int_sq_ge_of_le_neg (by decide : (0 : Int) ≤ 2) (by omega : u.im ≤ -2); omega
  rcases u with ⟨a, b⟩
  simp at hn ha_le hb_le
  have ha_c : a = -1 ∨ a = 0 ∨ a = 1 := by omega
  have hb_c : b = -1 ∨ b = 0 ∨ b = 1 := by omega
  rcases ha_c with rfl | rfl | rfl <;> rcases hb_c with rfl | rfl | rfl <;> try omega
  · exact .inr (.inl rfl)
  · exact .inr (.inr (.inr rfl))
  · exact .inr (.inr (.inl rfl))
  · exact .inl rfl

theorem norm_ge_two_of_nonunit {z : GInt} (hz : z ≠ 0) (hnu : ¬IsUnitG z) :
    2 ≤ norm z := by
  have hp := norm_pos hz
  have hne1 : norm z ≠ 1 := fun h1 => hnu ((isUnitG_iff_norm_eq_one z).mpr h1)
  omega

/-! ### Centered Euclidean Division and Extended GCD (Bézout) in Z[i] -/

def cdiv (u N : Int) : Int := (u + N / 2) / N

theorem cdiv_rem_twosq_le (u N : Int) (hN : 0 < N) :
    (2 * (u - N * cdiv u N)) * (2 * (u - N * cdiv u N)) ≤ N * N := by
  unfold cdiv
  have hN_ne : N ≠ 0 := by omega
  have hdiv := Int.mul_ediv_add_emod (u + N / 2) N
  let m := (u + N / 2) % N
  have hm_lo : 0 ≤ m := Int.emod_nonneg (u + N / 2) hN_ne
  have hm_hi : m < N := Int.emod_lt_of_pos (u + N / 2) hN
  have hhalf := Int.mul_ediv_add_emod N 2
  have hrem : u - N * ((u + N / 2) / N) = m - N / 2 := by dsimp [m]; omega
  rw [hrem]
  apply int_sq_le_of_abs_le (by omega)
  · omega
  · omega

def quo (a b : GInt) : GInt :=
  let n := norm b
  if n = 0 then 0
  else ⟨cdiv (a * conj b).re n, cdiv (a * conj b).im n⟩

def rem (a b : GInt) : GInt := a - b * quo a b

theorem quo_add_rem (a b : GInt) : b * quo a b + rem a b = a := by
  unfold rem; apply ext <;> simp <;> omega

theorem norm_rem_lt (a b : GInt) (hb : b ≠ 0) : norm (rem a b) < norm b := by
  have hn_pos : 0 < norm b := norm_pos hb
  have hn_ne : norm b ≠ 0 := by omega
  let N := norm b
  let u := a * conj b
  let r1 := u.re - N * cdiv u.re N
  let r2 := u.im - N * cdiv u.im N
  have hprod : rem a b * conj b = ⟨r1, r2⟩ := by
    have hrem_mul : rem a b * conj b = u - (b * conj b) * quo a b := by
      unfold rem
      have : (a - b * quo a b) * conj b = a * conj b - (b * conj b) * quo a b := by
        apply ext <;> simp <;> grind
      exact this
    rw [hrem_mul, mul_conj]
    unfold quo
    apply ext <;> simp [hn_ne, u, N, r1, r2]
  have hs1 : (2 * r1) * (2 * r1) ≤ N * N := cdiv_rem_twosq_le u.re N hn_pos
  have hs2 : (2 * r2) * (2 * r2) ≤ N * N := cdiv_rem_twosq_le u.im N hn_pos
  have hN2_pos : 1 ≤ N * N := by
    have := Int.mul_le_mul (by omega : 1 ≤ N) (by omega : 1 ≤ N) (by decide) (by omega)
    omega
  have h4 : 4 * (r1 * r1 + r2 * r2) < 4 * (N * N) := by
    have hid : 4 * (r1 * r1 + r2 * r2) = (2 * r1) * (2 * r1) + (2 * r2) * (2 * r2) := by grind
    omega
  have hnorm_prod : norm (rem a b) * N < N * N := by
    have heq : norm (rem a b) * N = norm (rem a b * conj b) := by
      rw [norm_mul, norm_conj]
    rw [heq, hprod]
    unfold norm; simp; omega
  by_contra hge
  have hge2 : N ≤ norm (rem a b) := by omega
  have hmul : N * N ≤ norm (rem a b) * N :=
    Int.mul_le_mul_of_nonneg_right hge2 (by omega)
  omega

/-- Existence of a Bézout GCD in `Z[i]`. -/
theorem exists_bezout_gcd (a b : GInt) :
    ∃ g u v : GInt, (g ∣₉ a) ∧ (g ∣₉ b) ∧ (u * a + v * b = g) := by
  have wf : ∀ n : Nat, ∀ a b : GInt, (norm b).toNat = n →
      ∃ g u v : GInt, (g ∣₉ a) ∧ (g ∣₉ b) ∧ (u * a + v * b = g) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro a b hbn
      by_cases hb : b = 0
      · subst hb
        exact ⟨a, 1, 0, dvdG_refl a, dvdG_zero a, by rw [one_mul, zero_mul, add_zero]⟩
      · let r := rem a b
        let q := quo a b
        have hlt_int : norm r < norm b := norm_rem_lt a b hb
        have hr_nn := norm_nonneg r
        have hb_pos := norm_pos hb
        have hlt_nat : (norm r).toNat < n := by omega
        obtain ⟨g, u1, v1, hgb, hgr, hbez⟩ := ih (norm r).toNat hlt_nat b r rfl
        have hga : g ∣₉ a := by
          rw [← quo_add_rem a b]
          exact dvdG_add (dvdG_mul_right q hgb) hgr
        refine ⟨g, v1, u1 - v1 * q, hga, hgb, ?_⟩
        rw [← hbez]
        have hrem_def : r = a - b * q := rfl
        rw [hrem_def]
        apply ext <;> simp <;> grind
  exact wf (norm b).toNat a b rfl

def IsCoprimeG (a b : GInt) : Prop := ∃ u v : GInt, u * a + v * b = 1

theorem isCoprimeG_symm {a b : GInt} (h : IsCoprimeG a b) : IsCoprimeG b a := by
  rcases h with ⟨u, v, huv⟩; exact ⟨v, u, by rw [add_comm, huv]⟩

theorem isCoprimeG_iff_no_common_nonunit (a b : GInt) :
    IsCoprimeG a b ↔ ∀ d : GInt, (d ∣₉ a) → (d ∣₉ b) → IsUnitG d := by
  constructor
  · rintro ⟨u, v, huv⟩ d ⟨ca, rfl⟩ ⟨cb, rfl⟩
    refine ⟨u * ca + v * cb, ?_⟩
    have : d * (u * ca + v * cb) = u * (d * ca) + v * (d * cb) := by
      apply ext <;> simp <;> grind
    rw [this, huv]
  · intro hcommon
    obtain ⟨g, u, v, hga, hgb, hbez⟩ := exists_bezout_gcd a b
    obtain ⟨w, hgw⟩ := hcommon g hga hgb
    refine ⟨w * u, w * v, ?_⟩
    have : (w * u) * a + (w * v) * b = g * w := by
      rw [← hbez]; apply ext <;> simp <;> grind
    rw [this, hgw]

theorem euclid_dvdG {a b c : GInt} (hcop : IsCoprimeG a b) (hdvd : a ∣₉ (b * c)) :
    a ∣₉ c := by
  rcases hcop with ⟨u, v, huv⟩
  rcases hdvd with ⟨k, hbc⟩
  refine ⟨u * c + v * k, ?_⟩
  have h1 : c = (u * a + v * b) * c := by rw [huv, one_mul]
  have h2 : (u * a + v * b) * c = a * (u * c) + (b * c) * v := by
    apply ext <;> simp <;> grind
  have h3 : a * (u * c) + (a * k) * v = a * (u * c + v * k) := by
    apply ext <;> simp <;> grind
  calc
    c = (u * a + v * b) * c := h1
    _ = a * (u * c) + (b * c) * v := h2
    _ = a * (u * c) + (a * k) * v := by rw [hbc]
    _ = a * (u * c + v * k) := h3

theorem isCoprimeG_mul_left {a b c : GInt} (hab : IsCoprimeG a c) (hbc : IsCoprimeG b c) :
    IsCoprimeG (a * b) c := by
  rcases hab with ⟨u1, v1, h1⟩
  rcases hbc with ⟨u2, v2, h2⟩
  refine ⟨u1 * u2, u1 * a * v2 + v1 * v2 * c + v1 * u2 * b, ?_⟩
  have : (u1 * u2) * (a * b) + (u1 * a * v2 + v1 * v2 * c + v1 * u2 * b) * c =
      (u1 * a + v1 * c) * (u2 * b + v2 * c) := by
    apply ext <;> simp <;> grind
  rw [this, h1, h2, one_mul]

theorem isCoprimeG_mul_right {a b c : GInt} (hab : IsCoprimeG a b) (hac : IsCoprimeG a c) :
    IsCoprimeG a (b * c) :=
  isCoprimeG_symm (isCoprimeG_mul_left (isCoprimeG_symm hab) (isCoprimeG_symm hac))

theorem isCoprimeG_pow_right {a b : GInt} (h : IsCoprimeG a b) : ∀ k : Nat, IsCoprimeG a (b ^ k)
  | 0 => ⟨0, 1, by change 0 * a + 1 * 1 = 1; rw [zero_mul, one_mul, zero_add]⟩
  | k + 1 => by rw [pow_succ]; exact isCoprimeG_mul_right (isCoprimeG_pow_right h k) h

theorem isCoprimeG_pow_left {a b : GInt} (h : IsCoprimeG a b) : ∀ k : Nat, IsCoprimeG (a ^ k) b
  | 0 => ⟨1, 0, by change 1 * 1 + 0 * b = 1; rw [one_mul, zero_mul, add_zero]⟩
  | k + 1 => by rw [pow_succ]; exact isCoprimeG_mul_left (isCoprimeG_pow_left h k) h

theorem isCoprimeG_pow {a b : GInt} (h : IsCoprimeG a b) (m n : Nat) :
    IsCoprimeG (a ^ m) (b ^ n) :=
  isCoprimeG_pow_left (isCoprimeG_pow_right h n) m

/-! ### Prime Elements in Z[i] and UFD Coprime Power Extraction -/

def IrreducibleG (p : GInt) : Prop :=
  p ≠ 0 ∧ ¬IsUnitG p ∧ ∀ x y : GInt, p = x * y → IsUnitG x ∨ IsUnitG y

def PrimeG (p : GInt) : Prop :=
  p ≠ 0 ∧ ¬IsUnitG p ∧ ∀ a b : GInt, (p ∣₉ (a * b)) → (p ∣₉ a) ∨ (p ∣₉ b)

theorem primeG_of_irreducibleG {p : GInt} (hirr : IrreducibleG p) : PrimeG p := by
  rcases hirr with ⟨hp0, hpnu, hfac⟩
  refine ⟨hp0, hpnu, ?_⟩
  intro a b hab
  by_cases hpa : p ∣₉ a
  · exact .inl hpa
  · right
    have hcop : IsCoprimeG p a := by
      rw [isCoprimeG_iff_no_common_nonunit]
      intro d ⟨k, hpk⟩ hda
      rcases hfac d k hpk with hdu | hku
      · exact hdu
      · exfalso
        rcases hku with ⟨kinv, hkinv⟩
        have hpd : p ∣₉ d := ⟨kinv, by rw [hpk, mul_assoc, hkinv, mul_one]⟩
        exact hpa (dvdG_trans hpd hda)
    exact euclid_dvdG hcop hab

theorem primeG_dvd_pow {p a : GInt} (hp : PrimeG p) : ∀ k : Nat, (p ∣₉ (a ^ k)) → (p ∣₉ a)
  | 0 => fun ⟨c, hc⟩ => absurd ⟨c, hc.symm⟩ hp.2.1
  | k + 1 => fun h => by
    rw [pow_succ] at h
    rcases hp.2.2 (a ^ k) a h with hk | ha
    · exact primeG_dvd_pow hp k hk
    · exact ha

theorem exists_primeG_dvd {c : GInt} (hc0 : c ≠ 0) (hcnu : ¬IsUnitG c) :
    ∃ p : GInt, PrimeG p ∧ (p ∣₉ c) := by
  have wf : ∀ n : Nat, ∀ c : GInt, (norm c).toNat = n → c ≠ 0 → ¬IsUnitG c →
      ∃ p : GInt, PrimeG p ∧ (p ∣₉ c) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro c hcn hc0 hcnu
      by_cases hirr : IrreducibleG c
      · exact ⟨c, primeG_of_irreducibleG hirr, dvdG_refl c⟩
      · unfold IrreducibleG at hirr
        have hsplit : ∃ x y : GInt, c = x * y ∧ ¬IsUnitG x ∧ ¬IsUnitG y := by
          by_contra hall
          apply hirr
          refine ⟨hc0, hcnu, ?_⟩
          intro x y hxy
          by_contra hneither
          exact hall ⟨x, y, hxy, fun hx => hneither (.inl hx), fun hy => hneither (.inr hy)⟩
        rcases hsplit with ⟨x, y, rfl, hxnu, hynu⟩
        have hx0 : x ≠ 0 := fun h0 => hc0 (by rw [h0, zero_mul])
        have hy0 : y ≠ 0 := fun h0 => hc0 (by rw [h0, mul_zero])
        have hnx : 2 ≤ norm x := norm_ge_two_of_nonunit hx0 hxnu
        have hny : 2 ≤ norm y := norm_ge_two_of_nonunit hy0 hynu
        have hlt_int : norm x < norm (x * y) := by
          rw [norm_mul]
          have : norm x * 2 ≤ norm x * norm y :=
            Int.mul_le_mul_of_nonneg_left hny (by omega)
          omega
        have hlt_nat : (norm x).toNat < n := by omega
        obtain ⟨p, hp, hpx⟩ := ih (norm x).toNat hlt_nat x rfl hx0 hxnu
        exact ⟨p, hp, dvdG_mul_right y hpx⟩
  exact wf (norm c).toNat c rfl hc0 hcnu

theorem one_pow : ∀ k : Nat, (1 : GInt) ^ k = 1
  | 0 => rfl
  | k + 1 => by rw [pow_succ, one_pow k, mul_one]

/-- UFD Coprime `k`-th Power Splitting Theorem in `Z[i]`. -/
theorem coprimeG_mul_eq_unit_mul_pow {a b u c : GInt} {k : Nat}
    (hk : 1 ≤ k) (hcop : IsCoprimeG a b) (hu : IsUnitG u) (heq : a * b = u * (c ^ k)) :
    ∃ u1 a1 u2 b1 : GInt,
      IsUnitG u1 ∧ IsUnitG u2 ∧ a = u1 * (a1 ^ k) ∧ b = u2 * (b1 ^ k) := by
  by_cases hc0 : c = 0
  · subst hc0
    have h0k : (0 : GInt) ^ k = 0 := by
      cases k with
      | zero => omega
      | succ m => rw [pow_succ, mul_zero]
    rw [h0k, mul_zero] at heq
    rcases mul_eq_zero heq with rfl | rfl
    · have hbu : IsUnitG b := by
        rcases hcop with ⟨x, y, hxy⟩; rw [mul_zero, zero_add] at hxy
        exact ⟨y, by rw [mul_comm, hxy]⟩
      exact ⟨1, 0, b, 1, ⟨1, one_mul 1⟩, hbu,
             by rw [h0k, mul_zero], by rw [one_pow, mul_one]⟩
    · have hau : IsUnitG a := by
        rcases hcop with ⟨x, y, hxy⟩; rw [mul_zero, add_zero] at hxy
        exact ⟨x, by rw [mul_comm, hxy]⟩
      exact ⟨a, 1, 1, 0, hau, ⟨1, one_mul 1⟩,
             by rw [one_pow, mul_one], by rw [h0k, mul_zero]⟩
  · have wf : ∀ n : Nat, ∀ a b u c : GInt, (norm c).toNat = n → c ≠ 0 →
        IsCoprimeG a b → IsUnitG u → a * b = u * (c ^ k) →
        ∃ u1 a1 u2 b1 : GInt,
          IsUnitG u1 ∧ IsUnitG u2 ∧ a = u1 * (a1 ^ k) ∧ b = u2 * (b1 ^ k) := by
      intro n
      induction n using Nat.strongRecOn with
      | ind n ih =>
        intro a b u c hcn hc0 hcop hu heq
        by_cases hc_unit : IsUnitG c
        · have hab_unit : IsUnitG (a * b) := by
            rw [heq]; exact isUnitG_mul hu (isUnitG_pow hc_unit k)
          have hau : IsUnitG a := isUnitG_of_mul_isUnitG_left hab_unit
          have hbu : IsUnitG b := isUnitG_of_mul_isUnitG_left (by rw [mul_comm]; exact hab_unit)
          exact ⟨a, 1, b, 1, hau, hbu,
                 by rw [one_pow, mul_one], by rw [one_pow, mul_one]⟩
        · obtain ⟨p, hp, c', rfl⟩ := exists_primeG_dvd hc0 hc_unit
          have hc'0 : c' ≠ 0 := fun h0 => hc0 (by rw [h0, mul_zero])
          have hnp : 2 ≤ norm p := norm_ge_two_of_nonunit hp.1 hp.2.1
          have hnc' : 1 ≤ norm c' := norm_pos hc'0
          have hlt_int : norm c' < norm (p * c') := by
            rw [norm_mul]
            have : 2 * norm c' ≤ norm p * norm c' :=
              Int.mul_le_mul_of_nonneg_right hnp (by omega)
            omega
          have hlt_nat : (norm c').toNat < n := by omega
          have hpk_dvd_ab : (p ^ k) ∣₉ (a * b) := by
            refine ⟨u * (c' ^ k), ?_⟩
            rw [heq, mul_pow]; apply ext <;> simp <;> grind
          have hp_dvd_ab : p ∣₉ (a * b) := by
            have hp_dvd_pk : p ∣₉ (p ^ k) := by
              cases k with
              | zero => omega
              | succ m => exact ⟨p ^ m, by rw [pow_succ, mul_comm]⟩
            exact dvdG_trans hp_dvd_pk hpk_dvd_ab
          have hpk0 : p ^ k ≠ 0 := by
            intro h0
            have hn0 : norm (p ^ k) = 0 := by rw [h0]; rfl
            rw [norm_pow] at hn0
            have hp_pos : 0 < (norm p) ^ k := int_pow_pos (by omega) k
            omega
          rcases hp.2.2 a b hp_dvd_ab with hpa | hpb
          · have hcop_pb : IsCoprimeG p b := by
              rw [isCoprimeG_iff_no_common_nonunit]
              intro d hdp hdb
              exact (isCoprimeG_iff_no_common_nonunit a b).mp hcop d (dvdG_trans hdp hpa) hdb
            have hcop_pkb : IsCoprimeG (p ^ k) b := isCoprimeG_pow_left hcop_pb k
            obtain ⟨a', rfl⟩ := euclid_dvdG hcop_pkb (by rw [mul_comm]; exact hpk_dvd_ab)
            have heq' : a' * b = u * (c' ^ k) := by
              apply mul_left_cancel hpk0
              have : (p ^ k) * (a' * b) = ((p ^ k) * a') * b := (mul_assoc _ _ _).symm
              rw [this, heq, mul_pow]; apply ext <;> simp <;> grind
            have hcop' : IsCoprimeG a' b := by
              rw [isCoprimeG_iff_no_common_nonunit]
              intro d hda' hdb
              exact (isCoprimeG_iff_no_common_nonunit ((p ^ k) * a') b).mp hcop d
                (dvdG_mul_left (p ^ k) hda') hdb
            obtain ⟨u1, a1, u2, b1, hu1, hu2, rfl, rfl⟩ :=
              ih (norm c').toNat hlt_nat a' b u c' rfl hc'0 hcop' hu heq'
            refine ⟨u1, p * a1, u2, b1, hu1, hu2, ?_, rfl⟩
            rw [mul_pow]; apply ext <;> simp <;> grind
          · have hcop_pa : IsCoprimeG p a := by
              rw [isCoprimeG_iff_no_common_nonunit]
              intro d hdp hda
              exact (isCoprimeG_iff_no_common_nonunit a b).mp hcop d hda (dvdG_trans hdp hpb)
            have hcop_pka : IsCoprimeG (p ^ k) a := isCoprimeG_pow_left hcop_pa k
            obtain ⟨b', rfl⟩ := euclid_dvdG hcop_pka hpk_dvd_ab
            have heq' : a * b' = u * (c' ^ k) := by
              apply mul_left_cancel hpk0
              have : (p ^ k) * (a * b') = a * ((p ^ k) * b') := by
                apply ext <;> simp <;> grind
              rw [this, heq, mul_pow]; apply ext <;> simp <;> grind
            have hcop' : IsCoprimeG a b' := by
              rw [isCoprimeG_iff_no_common_nonunit]
              intro d hda hdb'
              exact (isCoprimeG_iff_no_common_nonunit a ((p ^ k) * b')).mp hcop d
                hda (dvdG_mul_left (p ^ k) hdb')
            obtain ⟨u1, a1, u2, b1, hu1, hu2, rfl, rfl⟩ :=
              ih (norm c').toNat hlt_nat a b' u c' rfl hc'0 hcop' hu heq'
            refine ⟨u1, a1, u2, p * b1, hu1, hu2, rfl, ?_⟩
            rw [mul_pow]; apply ext <;> simp <;> grind
    exact wf (norm c).toNat a b u c rfl hc0 hcop hu heq

/-! ### Explicit Primality of `π₂ = 1 + i` and Inert Prime `3` in Z[i] -/

theorem pi2_dvd_iff (z : GInt) : (pi2 ∣₉ z) ↔ (z.re + z.im) % 2 = 0 := by
  constructor
  · rintro ⟨c, rfl⟩
    simp [pi2]; omega
  · intro h
    refine ⟨⟨(z.re + z.im) / 2, (z.im - z.re) / 2⟩, ?_⟩
    apply ext <;> simp [pi2] <;> omega

theorem primeG_pi2 : PrimeG pi2 := by
  apply primeG_of_irreducibleG
  refine ⟨by decide, ?_, ?_⟩
  · intro hu
    have := (isUnitG_iff_norm_eq_one pi2).mp hu
    rw [norm_pi2] at this; omega
  · intro x y hxy
    have hn : norm x * norm y = 2 := by rw [← norm_mul, ← hxy, norm_pi2]
    have hx0 : 0 ≤ norm x := norm_nonneg x
    have hy0 : 0 ≤ norm y := norm_nonneg y
    by_cases hx1 : norm x = 1
    · exact .inl ((isUnitG_iff_norm_eq_one x).mpr hx1)
    · right
      have hx2 : 2 ≤ norm x := by
        by_contra hlt
        have : norm x = 0 := by omega
        rw [this] at hn; omega
      have hy1 : norm y = 1 := by
        by_contra hy_ne1
        by_cases hyz : norm y = 0
        · rw [hyz] at hn; omega
        · have : 2 * 2 ≤ norm x * norm y := Int.mul_le_mul hx2 (by omega) (by decide) (by omega)
          omega
      exact (isUnitG_iff_norm_eq_one y).mpr hy1

theorem three_dvd_iff (z : GInt) : (ofInt 3 ∣₉ z) ↔ (z.re % 3 = 0 ∧ z.im % 3 = 0) := by
  constructor
  · rintro ⟨c, rfl⟩; simp
  · rintro ⟨h1, h2⟩
    refine ⟨⟨z.re / 3, z.im / 3⟩, ?_⟩
    apply ext <;> simp <;> omega

theorem primeG_three : PrimeG (ofInt 3) := by
  refine ⟨by decide, ?_, ?_⟩
  · intro hu
    have : norm (ofInt 3) = 1 := (isUnitG_iff_norm_eq_one (ofInt 3)).mp hu
    nomatch this
  · intro a b hab
    rw [three_dvd_iff] at hab ⊢
    rw [three_dvd_iff]
    simp at hab
    by_cases ha : a.re % 3 = 0 ∧ a.im % 3 = 0
    · exact .inl ha
    · right
      by_cases hb : b.re % 3 = 0 ∧ b.im % 3 = 0
      · exact hb
      · exfalso
        have ar : a.re % 3 = 0 ∨ a.re % 3 = 1 ∨ a.re % 3 = 2 := by omega
        have ai : a.im % 3 = 0 ∨ a.im % 3 = 1 ∨ a.im % 3 = 2 := by omega
        have br : b.re % 3 = 0 ∨ b.re % 3 = 1 ∨ b.re % 3 = 2 := by omega
        have bi : b.im % 3 = 0 ∨ b.im % 3 = 1 ∨ b.im % 3 = 2 := by omega
        rcases hab with ⟨hr_ab, hi_ab⟩
        have h1 : (a.re * b.re - a.im * b.im) % 3 =
            ((a.re % 3) * (b.re % 3) - (a.im % 3) * (b.im % 3)) % 3 := by
          rw [Int.sub_emod, Int.mul_emod a.re, Int.mul_emod a.im, ← Int.sub_emod]
        have h2 : (a.re * b.im + a.im * b.re) % 3 =
            ((a.re % 3) * (b.im % 3) + (a.im % 3) * (b.re % 3)) % 3 := by
          rw [Int.add_emod, Int.mul_emod a.re, Int.mul_emod a.im, ← Int.add_emod]
        rcases ar with har | har | har <;> rcases ai with hai | hai | hai <;>
          rcases br with hbr | hbr | hbr <;> rcases bi with hbi | hbi | hbi <;>
          simp_all

/-- Three-factor coprime `k`-th power splitting in `Z[i]`. -/
theorem coprimeG_mul3_eq_unit_mul_pow {a b c u d : GInt} {k : Nat}
    (hk : 1 ≤ k) (hab : IsCoprimeG a b) (hac : IsCoprimeG a c) (hbc : IsCoprimeG b c)
    (hu : IsUnitG u) (heq : a * b * c = u * (d ^ k)) :
    ∃ u1 a1 u2 b1 u3 c1 : GInt,
      IsUnitG u1 ∧ IsUnitG u2 ∧ IsUnitG u3 ∧
      a = u1 * (a1 ^ k) ∧ b = u2 * (b1 ^ k) ∧ c = u3 * (c1 ^ k) := by
  have hab_c : IsCoprimeG (a * b) c := isCoprimeG_mul_left hac hbc
  obtain ⟨u12, ab1, u3, c1, hu12, hu3, hab_eq, hc_eq⟩ :=
    coprimeG_mul_eq_unit_mul_pow hk hab_c hu heq
  obtain ⟨u1, a1, u2, b1, hu1, hu2, ha_eq, hb_eq⟩ :=
    coprimeG_mul_eq_unit_mul_pow hk hab hu12 hab_eq
  exact ⟨u1, a1, u2, b1, u3, c1, hu1, hu2, hu3, ha_eq, hb_eq, hc_eq⟩

theorem unit_pow_four {u : GInt} (hu : IsUnitG u) : u ^ (4 : Nat) = 1 := by
  rcases unit_cases hu with rfl | rfl | rfl | rfl <;> decide

theorem unit_pow_mod4 {u : GInt} (hu : IsUnitG u) (k : Nat) :
    u ^ k = u ^ (k % 4) := by
  have hdiv : k = 4 * (k / 4) + k % 4 := (Nat.div_add_mod k 4).symm
  conv => lhs; rw [hdiv]
  rw [pow_add, pow_mul, unit_pow_four hu, one_pow, one_mul]

private theorem int_one_pow_basic : ∀ j : Nat, (1 : Int) ^ j = 1
  | 0 => rfl
  | j + 1 => by rw [Int.pow_succ, int_one_pow_basic j]; rfl

theorem unit_eq_one_of_odd_pow_eq_one {u : GInt} {k : Nat}
    (hu : IsUnitG u) (hk_odd : k % 2 = 1) (huk : u ^ k = 1) : u = 1 := by
  rw [unit_pow_mod4 hu k] at huk
  have hk4 : k % 4 = 1 ∨ k % 4 = 3 := by omega
  rcases unit_cases hu with rfl | rfl | rfl | rfl
  · rfl
  · rcases hk4 with h4 | h4 <;> (rw [h4] at huk; exact absurd huk (by decide))
  · rcases hk4 with h4 | h4 <;> (rw [h4] at huk; exact absurd huk (by decide))
  · rcases hk4 with h4 | h4 <;> (rw [h4] at huk; exact absurd huk (by decide))

/-- Every unit `u ∈ {1, -1, i, -i}` in `Z[i]` is an exact `k`-th power for every odd `k`. -/
theorem unit_is_odd_pow {u : GInt} {k : Nat}
    (hu : IsUnitG u) (hk_odd : k % 2 = 1) :
    ∃ v : GInt, IsUnitG v ∧ u = v ^ k := by
  refine ⟨u ^ k, isUnitG_pow hu k, ?_⟩
  rw [← pow_mul, unit_pow_mod4 hu (k * k)]
  have hk4 : k % 4 = 1 ∨ k % 4 = 3 := by omega
  have hkk : (k * k) % 4 = 1 := by
    rw [Nat.mul_mod]
    rcases hk4 with h | h <;> rw [h] <;> decide
  rw [hkk, pow_one]

/-- Odd-exponent power injectivity in `Z[i]`: for any odd `k`, `x^k = y^k → x = y`. -/
theorem pow_inj_odd {x y : GInt} {k : Nat}
    (hk_odd : k % 2 = 1) (hxy : x ^ k = y ^ k) : x = y := by
  have hk1 : 1 ≤ k := by omega
  by_cases hx0 : x = 0
  · subst hx0
    have hy0_norm : (norm y) ^ k = 0 := by
      rw [← norm_pow, ← hxy, norm_pow]
      have hnorm0 : norm (0 : GInt) = 0 := rfl
      rw [hnorm0]
      cases k with
      | zero => omega
      | succ m => rw [Int.pow_succ]; exact Int.mul_zero _
    by_contra hy_ne
    have := int_pow_pos (norm_pos (Ne.symm hy_ne)) k
    omega
  · have wf : ∀ n : Nat, ∀ x y : GInt, (norm x).toNat = n → x ≠ 0 → x ^ k = y ^ k → x = y := by
      intro n
      induction n using Nat.strongRecOn with
      | ind n ih =>
        intro x y hxn hx0 hxy
        have hy0 : y ≠ 0 := by
          intro h0; subst h0
          have hx0_norm : (norm x) ^ k = 0 := by
            rw [← norm_pow, hxy, norm_pow]
            have hnorm0 : norm (0 : GInt) = 0 := rfl
            rw [hnorm0]
            cases k with
            | zero => omega
            | succ m => rw [Int.pow_succ]; exact Int.mul_zero _
          have := int_pow_pos (norm_pos hx0) k
          omega
        by_cases hcop : IsCoprimeG x y
        · have hcop_k : IsCoprimeG (x ^ k) (y ^ k) := isCoprimeG_pow hcop k k
          have hxu_k : IsUnitG (x ^ k) :=
            (isCoprimeG_iff_no_common_nonunit (x ^ k) (y ^ k)).mp hcop_k (x ^ k)
              (dvdG_refl _) ⟨1, by rw [← hxy, mul_one]⟩
          have hnx_k : (norm x) ^ k = 1 := by
            rw [← norm_pow]; exact (isUnitG_iff_norm_eq_one (x ^ k)).mp hxu_k
          have hnx1 : norm x = 1 := by
            by_contra hne1
            have hx2 : 2 ≤ norm x :=
              norm_ge_two_of_nonunit hx0 (fun h => hne1 ((isUnitG_iff_norm_eq_one x).mp h))
            have h1 : (2 : Int) ^ k ≤ (norm x) ^ k := int_pow_ge_of_ge (by decide) hx2 k
            cases k with
            | zero => omega
            | succ m =>
              rw [Int.pow_succ] at h1
              have hm1 : 1 ≤ (2 : Int) ^ m := int_pow_ge_one (by decide) m
              omega
          have hny1 : norm y = 1 := by
            have hny_k : (norm y) ^ k = 1 := by
              rw [← norm_pow, ← hxy, norm_pow, hnx1, int_one_pow_basic]
            by_contra hne1
            have hy2 : 2 ≤ norm y :=
              norm_ge_two_of_nonunit hy0 (fun h => hne1 ((isUnitG_iff_norm_eq_one y).mp h))
            have h1 : (2 : Int) ^ k ≤ (norm y) ^ k := int_pow_ge_of_ge (by decide) hy2 k
            cases k with
            | zero => omega
            | succ m =>
              rw [Int.pow_succ] at h1
              have hm1 : 1 ≤ (2 : Int) ^ m := int_pow_ge_one (by decide) m
              omega
          let u := x * conj y
          have hu : IsUnitG u := by
            rw [isUnitG_iff_norm_eq_one]; dsimp [u]; rw [norm_mul, norm_conj, hnx1, hny1]; rfl
          have huy : u * y = x := by
            dsimp [u]; rw [mul_assoc, conj_mul_self, hny1]; exact mul_one x
          have huk : u ^ k = 1 := by
            have hyk_nz : y ^ k ≠ 0 := by
              intro h0; have : (norm y) ^ k = 0 := by rw [← norm_pow, h0]; rfl
              have := int_pow_pos (by omega : 0 < norm y) k; omega
            apply mul_left_cancel hyk_nz
            rw [mul_comm (y ^ k) (u ^ k), ← mul_pow, huy, hxy, mul_one]
          have hu1 : u = 1 := unit_eq_one_of_odd_pow_eq_one hu hk_odd huk
          rw [← huy, hu1, one_mul]
        · rw [isCoprimeG_iff_no_common_nonunit] at hcop
          have hex : ∃ d : GInt, (d ∣₉ x) ∧ (d ∣₉ y) ∧ ¬IsUnitG d := by
            by_contra hall; apply hcop; intro d hdx hdy; by_contra hdnu; exact hall ⟨d, hdx, hdy, hdnu⟩
          rcases hex with ⟨d, hdx, hdy, hdnu⟩
          have hd0 : d ≠ 0 := fun h0 => hx0 (by rcases hdx with ⟨c, hc⟩; rw [hc, h0, zero_mul])
          obtain ⟨q, hq, hqd⟩ := exists_primeG_dvd hd0 hdnu
          obtain ⟨x', rfl⟩ := dvdG_trans hqd hdx
          obtain ⟨y', rfl⟩ := dvdG_trans hqd hdy
          have hqk_nz : q ^ k ≠ 0 := by
            intro h0; have : (norm q) ^ k = 0 := by rw [← norm_pow, h0]; rfl
            have := int_pow_pos (norm_pos hq.1) k; omega
          have hxy' : x' ^ k = y' ^ k := by
            apply mul_left_cancel hqk_nz
            rw [← mul_pow, ← mul_pow, hxy]
          have hx'0 : x' ≠ 0 := fun h0 => hx0 (by rw [h0, mul_zero])
          have hnq : 2 ≤ norm q := norm_ge_two_of_nonunit hq.1 hq.2.1
          have hnx'_pos : 1 ≤ norm x' := norm_pos hx'0
          have hlt_int : norm x' < norm (q * x') := by
            rw [norm_mul]
            have h2mul : 2 * norm x' ≤ norm q * norm x' :=
              Int.mul_le_mul_of_nonneg_right hnq (by omega : 0 ≤ norm x')
            omega
          have htoNat_lt : (norm x').toNat < n := by
            rw [← hxn]; omega
          rw [ih (norm x').toNat htoNat_lt x' y' rfl hx'0 hxy']
    exact wf (norm x).toNat x y rfl hx0 hxy

end GInt

/-! ### Elementary Coprime Power Splitting in `Nat` -/

namespace IntUFD

def IsNatPrime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

theorem exists_nat_prime_dvd {n : Nat} (hn : 2 ≤ n) :
    ∃ p : Nat, IsNatPrime p ∧ p ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hp : IsNatPrime n
    · exact ⟨n, hp, Nat.dvd_refl n⟩
    · unfold IsNatPrime at hp
      have hcomp : ∃ d : Nat, d ∣ n ∧ 2 ≤ d ∧ d < n := by
        by_contra hnone
        apply hp
        refine ⟨hn, ?_⟩
        intro d hdn
        have hd_pos : 0 < d := by
          by_contra hd0
          have h0 : d = 0 := by omega
          subst h0
          rcases hdn with ⟨k, hk⟩
          omega
        have hd_le : d ≤ n := Nat.le_of_dvd (by omega) hdn
        by_cases hd1 : d = 1
        · exact .inl hd1
        · by_cases hdn_eq : d = n
          · exact .inr hdn_eq
          · exfalso; exact hnone ⟨d, hdn, by omega, by omega⟩
      rcases hcomp with ⟨d, hdn, hd2, hdlt⟩
      obtain ⟨p, hpp, hpd⟩ := ih d hdlt hd2
      exact ⟨p, hpp, Nat.dvd_trans hpd hdn⟩

theorem nat_coprime_dvd_of_dvd_mul {a b c : Nat} (hcop : Nat.Coprime a b) (hd : a ∣ b * c) :
    a ∣ c :=
  Nat.Coprime.dvd_of_dvd_mul_left hcop hd

theorem nat_prime_dvd_mul {p a b : Nat} (hp : IsNatPrime p) (hd : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  by_cases hpa : p ∣ a
  · exact .inl hpa
  · right
    have hcop : Nat.Coprime p a := by
      unfold Nat.Coprime
      have hgp_dvd_p : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
      have hgp_dvd_a : Nat.gcd p a ∣ a := Nat.gcd_dvd_right p a
      rcases hp.2 (Nat.gcd p a) hgp_dvd_p with h1 | hpeq
      · exact h1
      · exfalso; rw [← hpeq] at hpa; exact hpa hgp_dvd_a
    exact nat_coprime_dvd_of_dvd_mul hcop hd

/-- Coprime `k`-th power splitting in `Nat`: if `gcd(a, b) = 1` and `a * b = c ^ k` (`k ≥ 1`),
    then `a = a1 ^ k` and `b = b1 ^ k`. -/
theorem nat_coprime_mul_eq_pow {a b c k : Nat} (hk : 1 ≤ k)
    (hcop : Nat.Coprime a b) (heq : a * b = c ^ k) :
    ∃ a1 b1 : Nat, a = a1 ^ k ∧ b = b1 ^ k := by
  have wf : ∀ m : Nat, ∀ a b : Nat, Nat.Coprime a b → a * b = m ^ k →
      ∃ a1 b1 : Nat, a = a1 ^ k ∧ b = b1 ^ k := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro a b hcop heq
      by_cases hm0 : m = 0
      · subst hm0
        have h0k : 0 ^ k = 0 := Nat.zero_pow (by omega)
        rw [h0k] at heq
        rcases Nat.mul_eq_zero.mp heq with rfl | rfl
        · have hb1 : b = 1 := by simpa [Nat.Coprime] using hcop
          subst hb1
          exact ⟨0, 1, h0k.symm, (Nat.one_pow k).symm⟩
        · have ha1 : a = 1 := by simpa [Nat.Coprime] using hcop
          subst ha1
          exact ⟨1, 0, (Nat.one_pow k).symm, h0k.symm⟩
      · by_cases hm1 : m = 1
        · subst hm1
          rw [Nat.one_pow] at heq
          have ha1 : a = 1 := Nat.eq_one_of_mul_eq_one_right heq
          have hb1 : b = 1 := Nat.eq_one_of_mul_eq_one_left heq
          subst ha1; subst hb1
          exact ⟨1, 1, (Nat.one_pow k).symm, (Nat.one_pow k).symm⟩
        · have hm2 : 2 ≤ m := by omega
          obtain ⟨p, hp, c', rfl⟩ := exists_nat_prime_dvd hm2
          have hp2 : 2 ≤ p := hp.1
          have hc'pos : 0 < c' := by
            by_contra h0
            have hz : c' = 0 := by omega
            subst hz; omega
          have hc'_lt : c' < p * c' := by
            have : 1 * c' < p * c' := Nat.mul_lt_mul_of_pos_right (by omega) hc'pos
            omega
          have hpk_dvd : p ^ k ∣ a * b := ⟨c' ^ k, by rw [heq, Nat.mul_pow]⟩
          have hp_dvd : p ∣ a * b := by
            have : p ∣ p ^ k := ⟨p ^ (k - 1), by
              cases k with
              | zero => omega
              | succ r => simp [Nat.pow_succ, Nat.mul_comm]⟩
            exact Nat.dvd_trans this hpk_dvd
          have hpk_pos : 0 < p ^ k := Nat.pow_pos (by omega)
          rcases nat_prime_dvd_mul hp hp_dvd with hpa | hpb
          · have hcop_pb : Nat.Coprime p b := by
              unfold Nat.Coprime
              have hg_p : Nat.gcd p b ∣ p := Nat.gcd_dvd_left p b
              have hg_b : Nat.gcd p b ∣ b := Nat.gcd_dvd_right p b
              rcases hp.2 _ hg_p with h1 | hpeq
              · exact h1
              · exfalso
                have hga : p ∣ Nat.gcd a b := Nat.dvd_gcd hpa (by rwa [← hpeq])
                rw [hcop] at hga
                have := Nat.le_of_dvd (by decide) hga
                omega
            have hcop_pkb : Nat.Coprime (p ^ k) b := Nat.Coprime.pow_left k hcop_pb
            obtain ⟨a', rfl⟩ := nat_coprime_dvd_of_dvd_mul hcop_pkb (by rw [Nat.mul_comm]; exact hpk_dvd)
            have heq' : a' * b = c' ^ k := by
              apply Nat.eq_of_mul_eq_mul_left hpk_pos
              calc
                p ^ k * (a' * b) = (p ^ k * a') * b := (Nat.mul_assoc _ _ _).symm
                _ = (p * c') ^ k := heq
                _ = p ^ k * c' ^ k := Nat.mul_pow p c' k
            have hcop' : Nat.Coprime a' b :=
              Nat.Coprime.coprime_dvd_left (⟨p ^ k, Nat.mul_comm _ _⟩ : a' ∣ p ^ k * a') hcop
            obtain ⟨a1, b1, rfl, rfl⟩ := ih c' hc'_lt a' b hcop' heq'
            exact ⟨p * a1, b1, (Nat.mul_pow p a1 k).symm, rfl⟩
          · have hcop_pa : Nat.Coprime p a := by
              unfold Nat.Coprime
              have hg_p : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
              have hg_a : Nat.gcd p a ∣ a := Nat.gcd_dvd_right p a
              rcases hp.2 _ hg_p with h1 | hpeq
              · exact h1
              · exfalso
                have hgb : p ∣ Nat.gcd a b := Nat.dvd_gcd (by rwa [← hpeq]) hpb
                rw [hcop] at hgb
                have := Nat.le_of_dvd (by decide) hgb
                omega
            have hcop_pka : Nat.Coprime (p ^ k) a := Nat.Coprime.pow_left k hcop_pa
            obtain ⟨b', rfl⟩ := nat_coprime_dvd_of_dvd_mul hcop_pka hpk_dvd
            have heq' : a * b' = c' ^ k := by
              apply Nat.eq_of_mul_eq_mul_left hpk_pos
              calc
                p ^ k * (a * b') = a * (p ^ k * b') := by
                  rw [← Nat.mul_assoc, Nat.mul_comm (p ^ k) a, Nat.mul_assoc]
                _ = (p * c') ^ k := heq
                _ = p ^ k * c' ^ k := Nat.mul_pow p c' k
            have hcop' : Nat.Coprime a b' :=
              Nat.Coprime.coprime_dvd_right (⟨p ^ k, Nat.mul_comm _ _⟩ : b' ∣ p ^ k * b') hcop
            obtain ⟨a1, b1, rfl, rfl⟩ := ih c' hc'_lt a b' hcop' heq'
            exact ⟨a1, p * b1, rfl, (Nat.mul_pow p b1 k).symm⟩
  exact wf c a b hcop heq

end IntUFD

end GaussianCatalan
