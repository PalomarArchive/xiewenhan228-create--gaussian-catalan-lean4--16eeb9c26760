module

public import GaussianCatalan.MainTheorems

@[expose] public section

/-!
# Solution Module for Palomar / Comparator

Supplies pure-kernel (`propext`, `Quot.sound`, `Classical.choice` only; zero `sorry`,
zero `Lean.ofReduceBool`) proofs of all 9 declarations in `Challenge.lean`.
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

def IsSigned23Sol (ε δ : Int) (α β : GInt) : Prop :=
  ((ε = 1 ∧ (α = ofInt 3 ∨ α = ofInt (-3))) ∨
   (ε = -1 ∧ (α = ofInt 3 * iu ∨ α = ofInt (-3) * iu))) ∧
  β = ofInt (-2 * δ)

def IsSigned25Sol (ε δ : Int) (α β : GInt) : Prop :=
  (ε = 1 ∧
   (((α = ⟨1, 2⟩ ∨ α = ⟨-1, -2⟩) ∧ β = ofInt δ * ⟨-1, 1⟩) ∨
    ((α = ⟨1, -2⟩ ∨ α = ⟨-1, 2⟩) ∧ β = ofInt δ * ⟨-1, -1⟩))) ∨
  (ε = -1 ∧
   (((α = ⟨2, -1⟩ ∨ α = ⟨-2, 1⟩) ∧ β = ofInt δ * ⟨-1, 1⟩) ∨
    ((α = ⟨2, 1⟩ ∨ α = ⟨-2, -1⟩) ∧ β = ofInt δ * ⟨-1, -1⟩)))

def IsSignedGaussianCatalanSol (m n : Nat) (ε δ : Int) (α β : GInt) : Prop :=
  (m = 2 ∧ n = 3 ∧ IsSigned23Sol ε δ α β) ∨
  (m = 3 ∧ n = 2 ∧ IsSigned23Sol δ ε β α) ∨
  (m = 2 ∧ n = 5 ∧ IsSigned25Sol ε δ α β) ∨
  (m = 5 ∧ n = 2 ∧ IsSigned25Sol δ ε β α)

def IsClassicalGaussianCatalanSol (m n : Nat) (α β : GInt) : Prop :=
  (m = 2 ∧ n = 3 ∧ (α = ⟨3, 0⟩ ∨ α = ⟨-3, 0⟩) ∧ β = ⟨2, 0⟩) ∨
  (m = 3 ∧ n = 2 ∧ α = ⟨-2, 0⟩ ∧ (β = ⟨0, 3⟩ ∨ β = ⟨0, -3⟩)) ∨
  (m = 2 ∧ n = 5 ∧
    (((α = ⟨1, 2⟩ ∨ α = ⟨-1, -2⟩) ∧ β = ⟨1, -1⟩) ∨
     ((α = ⟨1, -2⟩ ∨ α = ⟨-1, 2⟩) ∧ β = ⟨1, 1⟩))) ∨
  (m = 5 ∧ n = 2 ∧
    ((α = ⟨-1, 1⟩ ∧ (β = ⟨2, -1⟩ ∨ β = ⟨-2, 1⟩)) ∨
     (α = ⟨-1, -1⟩ ∧ (β = ⟨2, 1⟩ ∨ β = ⟨-2, -1⟩))))

/-! ### Pure-Kernel Type Isomorphism Bridge `GInt ↔ GaussianCatalan.GInt` -/

private abbrev IG := GaussianCatalan.GInt

private def toG (z : GInt) : IG := ⟨z.re, z.im⟩
private def ofG (z : IG) : GInt := ⟨z.re, z.im⟩

private theorem ofG_toG (z : GInt) : ofG (toG z) = z := by cases z; rfl
private theorem toG_ofG (z : IG) : toG (ofG z) = z := by cases z; rfl

private theorem toG_inj {x y : GInt} (h : toG x = toG y) : x = y := by
  cases x; cases y; cases h; rfl

private theorem eq_iff_toG_eq (x y : GInt) : (x = y) ↔ (toG x = toG y) :=
  ⟨congrArg toG, toG_inj⟩

private theorem toG_ne {x y : GInt} (h : x ≠ y) : toG x ≠ toG y :=
  fun heq => h (toG_inj heq)

private theorem ofG_inj {x y : IG} (h : ofG x = ofG y) : x = y := by
  cases x; cases y; cases h; rfl

private theorem toG_zero : toG 0 = 0 := rfl
private theorem toG_one : toG 1 = 1 := rfl
private theorem toG_ofInt (n : Int) : toG (ofInt n) = GaussianCatalan.GInt.ofInt n := rfl
private theorem toG_iu : toG iu = GaussianCatalan.GInt.iu := rfl
private theorem toG_pi2 : toG pi2 = GaussianCatalan.GInt.pi2 := rfl

private theorem toG_add (x y : GInt) : toG (x + y) = toG x + toG y := rfl
private theorem toG_neg (x : GInt) : toG (-x) = -(toG x) := rfl
private theorem toG_sub (x y : GInt) : toG (x - y) = toG x - toG y := rfl
private theorem toG_mul (x y : GInt) : toG (x * y) = toG x * toG y := rfl
private theorem toG_norm (x : GInt) : norm x = GaussianCatalan.GInt.norm (toG x) := rfl
private theorem ofG_norm (x : IG) : norm (ofG x) = GaussianCatalan.GInt.norm x := rfl

private theorem toG_pow (x : GInt) : ∀ k : Nat, toG (x ^ k) = (toG x) ^ k
  | 0 => rfl
  | k + 1 => by
    change toG (x ^ k * x) = (toG x) ^ k * toG x
    rw [toG_mul, toG_pow x k]

private theorem ofG_pow (x : IG) : ∀ k : Nat, ofG (x ^ k) = (ofG x) ^ k
  | 0 => rfl
  | k + 1 => by
    change ofG (x ^ k * x) = (ofG x) ^ k * ofG x
    rw [show ofG (x ^ k * x) = ofG (x ^ k) * ofG x from rfl, ofG_pow x k]

private theorem toG_dvdG_iff (a b : GInt) :
    (a ∣₉ b) ↔ GaussianCatalan.GInt.DvdG (toG a) (toG b) := by
  constructor
  · rintro ⟨c, rfl⟩; exact ⟨toG c, rfl⟩
  · rintro ⟨c, hc⟩; exact ⟨ofG c, toG_inj (by rw [toG_mul, toG_ofG]; exact hc)⟩

private theorem toG_isUnitG_iff (u : GInt) :
    IsUnitG u ↔ GaussianCatalan.GInt.IsUnitG (toG u) := by
  constructor
  · rintro ⟨v, hv⟩; exact ⟨toG v, by rw [← toG_mul, hv]; rfl⟩
  · rintro ⟨v, hv⟩; exact ⟨ofG v, toG_inj (by rw [toG_mul, toG_ofG]; exact hv)⟩

private theorem toG_isCoprimeG_iff (a b : GInt) :
    IsCoprimeG a b ↔ GaussianCatalan.GInt.IsCoprimeG (toG a) (toG b) := by
  constructor
  · rintro ⟨u, v, huv⟩
    exact ⟨toG u, toG v, by rw [← toG_mul, ← toG_mul, ← toG_add, huv]; rfl⟩
  · rintro ⟨u, v, huv⟩
    exact ⟨ofG u, ofG v, toG_inj (by
      rw [toG_add, toG_mul, toG_mul, toG_ofG, toG_ofG]; exact huv)⟩

private theorem toG_primeG_iff (p : GInt) :
    PrimeG p ↔ GaussianCatalan.GInt.PrimeG (toG p) := by
  constructor
  · rintro ⟨hp0, hpnu, hfac⟩
    refine ⟨toG_ne hp0, fun hu => hpnu ((toG_isUnitG_iff p).mpr hu), ?_⟩
    intro a b hab
    have hab' : p ∣₉ (ofG a * ofG b) :=
      (toG_dvdG_iff p (ofG a * ofG b)).mpr (by rw [toG_mul, toG_ofG, toG_ofG]; exact hab)
    rcases hfac (ofG a) (ofG b) hab' with ha | hb
    · exact .inl (by have h := (toG_dvdG_iff p (ofG a)).mp ha; rwa [toG_ofG] at h)
    · exact .inr (by have h := (toG_dvdG_iff p (ofG b)).mp hb; rwa [toG_ofG] at h)
  · rintro ⟨hp0, hpnu, hfac⟩
    refine ⟨fun h0 => hp0 (by rw [h0]; rfl), fun hu => hpnu ((toG_isUnitG_iff p).mp hu), ?_⟩
    intro a b hab
    have hab' := (toG_dvdG_iff p (a * b)).mp hab
    rw [toG_mul] at hab'
    rcases hfac (toG a) (toG b) hab' with ha | hb
    · exact .inl ((toG_dvdG_iff p a).mpr ha)
    · exact .inr ((toG_dvdG_iff p b).mpr hb)

private theorem ofG_primSum {T1 T2 T3 : IG}
    (hprim : GaussianCatalan.PrimitiveSumG T1 T2 T3) :
    PrimitiveSumG (ofG T1) (ofG T2) (ofG T3) :=
  ⟨fun h0 => hprim.nz1 (ofG_inj h0),
   fun h0 => hprim.nz2 (ofG_inj h0),
   fun h0 => hprim.nz3 (ofG_inj h0),
   (toG_isCoprimeG_iff (ofG T1) (ofG T2)).mpr (by rw [toG_ofG, toG_ofG]; exact hprim.cop12),
   (toG_isCoprimeG_iff (ofG T2) (ofG T3)).mpr (by rw [toG_ofG, toG_ofG]; exact hprim.cop23),
   (toG_isCoprimeG_iff (ofG T1) (ofG T3)).mpr (by rw [toG_ofG, toG_ofG]; exact hprim.cop13),
   toG_inj (by rw [toG_add, toG_add, toG_ofG, toG_ofG, toG_ofG]; exact hprim.sum_zero)⟩

private theorem ofG_full3G {T : IG} (h : GaussianCatalan.Full3G T) : Full3G (ofG T) := by
  refine ⟨fun h0 => h.1 (ofG_inj h0), ?_⟩
  intro p hp hpd
  have hp' : GaussianCatalan.GInt.PrimeG (toG p) := (toG_primeG_iff p).mp hp
  have hpd' : GaussianCatalan.GInt.DvdG (toG p) T := by
    have := (toG_dvdG_iff p (ofG T)).mp hpd; rwa [toG_ofG] at this
  have h3 := h.2 (toG p) hp' hpd'
  apply (toG_dvdG_iff (p ^ (3 : Nat)) (ofG T)).mpr
  rw [toG_pow, toG_ofG]; exact h3

private theorem ofG_full4G {T : IG} (h : GaussianCatalan.Full4G T) : Full4G (ofG T) := by
  refine ⟨fun h0 => h.1 (ofG_inj h0), ?_⟩
  intro p hp hpd
  have hp' : GaussianCatalan.GInt.PrimeG (toG p) := (toG_primeG_iff p).mp hp
  have hpd' : GaussianCatalan.GInt.DvdG (toG p) T := by
    have := (toG_dvdG_iff p (ofG T)).mp hpd; rwa [toG_ofG] at this
  have h4 := h.2 (toG p) hp' hpd'
  apply (toG_dvdG_iff (p ^ (4 : Nat)) (ofG T)).mpr
  rw [toG_pow, toG_ofG]; exact h4

private theorem ofG_full4AwayPi2G {T : IG}
    (h : GaussianCatalan.Full4AwayPi2G T) : Full4AwayPi2G (ofG T) := by
  refine ⟨fun h0 => h.1 (ofG_inj h0), ?_⟩
  intro p hp hnot hpd
  have hp' : GaussianCatalan.GInt.PrimeG (toG p) := (toG_primeG_iff p).mp hp
  have hnot' : ¬GaussianCatalan.GInt.DvdG (toG p) GaussianCatalan.GInt.pi2 :=
    fun hd => hnot ((toG_dvdG_iff p pi2).mpr hd)
  have hpd' : GaussianCatalan.GInt.DvdG (toG p) T := by
    have := (toG_dvdG_iff p (ofG T)).mp hpd; rwa [toG_ofG] at this
  have h4 := h.2 (toG p) hp' hnot' hpd'
  apply (toG_dvdG_iff (p ^ (4 : Nat)) (ofG T)).mpr
  rw [toG_pow, toG_ofG]; exact h4

private theorem bridge_coverX (h : CoverXGaussianSpec) : GaussianCatalan.CoverXGaussianSpec := by
  refine ⟨?_, ?_, ?_⟩
  · intro T1 T2 T3 hprim hf1 hf2 hf3 hu3
    have hu3' : IsUnitG (ofG T3) := (toG_isUnitG_iff (ofG T3)).mpr (by rwa [toG_ofG])
    have hb := h.bound_full4 (ofG T1) (ofG T2) (ofG T3) (ofG_primSum hprim)
      (ofG_full4G hf1) (ofG_full4G hf2) (ofG_full4G hf3) hu3'
    rwa [ofG_norm, ofG_norm] at hb
  · intro T1 T2 T3 hprim hf1 hf2 hf3 hu3
    have hu3' : IsUnitG (ofG T3) := (toG_isUnitG_iff (ofG T3)).mpr (by rwa [toG_ofG])
    have hb := h.bound_full4_away_pi2 (ofG T1) (ofG T2) (ofG T3) (ofG_primSum hprim)
      (ofG_full4AwayPi2G hf1) (ofG_full4AwayPi2G hf2) (ofG_full4AwayPi2G hf3) hu3'
    rwa [ofG_norm, ofG_norm] at hb
  · intro T1 T2 T3 hprim hf1 hf2 hf3 hu3
    have hu3' : IsUnitG (ofG T3) := (toG_isUnitG_iff (ofG T3)).mpr (by rwa [toG_ofG])
    have hb := h.bound_full3 (ofG T1) (ofG T2) (ofG T3) (ofG_primSum hprim)
      (ofG_full3G hf1) (ofG_full4G hf2) (ofG_full4G hf3) hu3'
    rwa [ofG_norm, ofG_norm] at hb

private theorem bridge_searchSpec (h : FiniteGaussianSearchSpec) :
    GaussianCatalan.FiniteGaussianSearchSpec := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p k e τ γ2 hp h5 hk1 he he3 hτ hγ2 hlim3 hlim4 heq
    have hexpr : toG ((1 : GInt) + (pi2 ^ e) * ofG τ) =
        (1 : IG) + (GaussianCatalan.GInt.pi2 ^ e) * τ := by
      rw [toG_add, toG_one, toG_mul, toG_pow, toG_pi2, toG_ofG]
    apply h.box_2_p_ge3 p k e (ofG τ) (ofG γ2) hp h5 hk1 he he3
      (by rw [ofG_norm]; exact hτ) (fun h0 => hγ2 (ofG_inj h0))
      (fun h3 => by rw [toG_norm, hexpr]; exact hlim3 h3)
      (fun h4 => by rw [toG_norm, hexpr]; exact hlim4 h4)
    apply toG_inj
    rw [toG_sub, toG_pow, hexpr, toG_mul, toG_pow, toG_pi2, toG_pow, toG_ofG]
    exact heq
  · intro Y γ2 h1 h2 hre him him1 hγ2 heq
    apply h.box_2_5_k1 (ofG Y) (ofG γ2)
      (by rw [ofG_norm]; exact h1) (by rw [ofG_norm]; exact h2)
      hre him him1 (fun h0 => hγ2 (ofG_inj h0))
    apply toG_inj
    rw [toG_add, toG_pow, toG_ofG, toG_one, toG_neg, toG_mul, toG_pi2, toG_pow, toG_ofG]
    exact heq
  · intro p k e γ1 γ2 hp h5 hk1 he he21 hnot3 hγ1 hγ2 hcap q heq
    have hnot3' : ¬(ofInt 3 ∣₉ ofG γ1) :=
      fun hd => hnot3 (by have := (toG_dvdG_iff (ofInt 3) (ofG γ1)).mp hd; rwa [toG_ofG] at this)
    apply h.box_3_p_dvd3 p k e (ofG γ1) (ofG γ2) hp h5 hk1 he he21 hnot3'
      (fun h0 => hγ1 (ofG_inj h0)) (fun h0 => hγ2 (ofG_inj h0))
      (by rw [ofG_norm]; exact hcap)
    apply toG_inj
    have hq_eq : toG (((ofInt 3) ^ (e - 1)) * ((ofG γ1) ^ p)) = q := by
      dsimp [q]; rw [toG_mul, toG_pow, toG_ofInt, toG_pow, toG_ofG]
    rw [toG_add, toG_add, toG_mul, toG_mul, toG_ofInt, toG_pow, hq_eq, toG_one,
        toG_pow, toG_ofG]
    exact heq
  · intro p q ε δ α β hp hq h5 hpq hq103 hε hδ hna2 hna106 hre0 him0 hβ heq
    apply h.box_q_p_lt p q ε δ (ofG α) (ofG β) hp hq h5 hpq hq103 hε hδ
      (by rw [ofG_norm]; exact hna2) (by rw [ofG_norm]; exact hna106)
      hre0 him0 (fun h0 => hβ (ofG_inj h0))
    apply toG_inj
    rw [toG_add, toG_mul, toG_mul, toG_ofInt, toG_ofInt, toG_pow, toG_pow, toG_ofG, toG_ofG]
    exact heq

private theorem toG_isSigned23Sol_iff (ε δ : Int) (α β : GInt) :
    IsSigned23Sol ε δ α β ↔ GaussianCatalan.IsSigned23Sol ε δ (toG α) (toG β) := by
  unfold IsSigned23Sol GaussianCatalan.IsSigned23Sol
  simp only [eq_iff_toG_eq α _, eq_iff_toG_eq β _]
  rfl

private theorem toG_isSigned25Sol_iff (ε δ : Int) (α β : GInt) :
    IsSigned25Sol ε δ α β ↔ GaussianCatalan.IsSigned25Sol ε δ (toG α) (toG β) := by
  unfold IsSigned25Sol GaussianCatalan.IsSigned25Sol
  simp only [eq_iff_toG_eq α _, eq_iff_toG_eq β _]
  rfl

private theorem toG_isSignedGaussianCatalanSol_iff (m n : Nat) (ε δ : Int) (α β : GInt) :
    IsSignedGaussianCatalanSol m n ε δ α β ↔
      GaussianCatalan.IsSignedGaussianCatalanSol m n ε δ (toG α) (toG β) := by
  unfold IsSignedGaussianCatalanSol GaussianCatalan.IsSignedGaussianCatalanSol
  rw [toG_isSigned23Sol_iff, toG_isSigned23Sol_iff, toG_isSigned25Sol_iff, toG_isSigned25Sol_iff]

private theorem toG_isClassicalGaussianCatalanSol_iff (m n : Nat) (α β : GInt) :
    IsClassicalGaussianCatalanSol m n α β ↔
      GaussianCatalan.IsClassicalGaussianCatalanSol m n (toG α) (toG β) := by
  unfold IsClassicalGaussianCatalanSol GaussianCatalan.IsClassicalGaussianCatalanSol
  simp only [eq_iff_toG_eq α _, eq_iff_toG_eq β _]
  rfl

/-! ### Proofs of All 9 Challenge Theorems -/

theorem chal_lemma1_no_unit_or_mixed_solution {m n : Nat} {ε δ : Int} {α β : GInt}
    (hm : 2 ≤ m) (hn : 2 ≤ n) (hε : IsSign ε) (hδ : IsSign δ)
    (hα : α ≠ 0) (hβ : β ≠ 0)
    (heq : ofInt ε * (α ^ m) + ofInt δ * (β ^ n) = 1) :
    ¬IsUnitG α ∧ ¬IsUnitG β ∧ 2 ≤ norm α ∧ 2 ≤ norm β := by
  have heq' := congrArg toG heq
  rw [toG_add, toG_mul, toG_mul, toG_ofInt, toG_ofInt, toG_pow, toG_pow] at heq'
  have ⟨h1, h2, h3, h4⟩ := GaussianCatalan.lemma1_no_unit_or_mixed_solution
    hm hn hε hδ (toG_ne hα) (toG_ne hβ) heq'
  exact ⟨fun hu => h1 ((toG_isUnitG_iff α).mp hu),
         fun hu => h2 ((toG_isUnitG_iff β).mp hu),
         h3, h4⟩

theorem chal_thm_no_even_even_signed_catalan {k l : Nat} {ε δ : Int} {α β : GInt}
    (hk : 1 ≤ k) (hl : 1 ≤ l) (hε : IsSign ε) (hδ : IsSign δ)
    (hα : α ≠ 0) (hβ : β ≠ 0) :
    ofInt ε * (α ^ (2 * k)) + ofInt δ * (β ^ (2 * l)) ≠ 1 := by
  intro heq
  have heq' := congrArg toG heq
  rw [toG_add, toG_mul, toG_mul, toG_ofInt, toG_ofInt, toG_pow, toG_pow] at heq'
  exact GaussianCatalan.no_even_even_signed_catalan hk hl hε hδ (toG_ne hα) (toG_ne hβ) heq'

theorem chal_thm_no_equal_odd_signed_catalan {r : Nat} {ε δ : Int} {α β : GInt}
    (hr : 1 ≤ r) (hε : IsSign ε) (hδ : IsSign δ)
    (hα : α ≠ 0) (hβ : β ≠ 0) :
    ofInt ε * (α ^ (2 * r + 1)) + ofInt δ * (β ^ (2 * r + 1)) ≠ 1 := by
  intro heq
  have heq' := congrArg toG heq
  rw [toG_add, toG_mul, toG_mul, toG_ofInt, toG_ofInt, toG_pow, toG_pow] at heq'
  exact GaussianCatalan.no_equal_odd_signed_catalan hr hε hδ (toG_ne hα) (toG_ne hβ) heq'

theorem chal_prop_signed_2_3_gaussian {ε δ : Int} {α β : GInt}
    (hε : IsSign ε) (hδ : IsSign δ) (hα : α ≠ 0) (hβ : β ≠ 0) :
    ofInt ε * (α ^ (2 : Nat)) + ofInt δ * (β ^ (3 : Nat)) = 1 ↔
      IsSigned23Sol ε δ α β := by
  rw [eq_iff_toG_eq, toG_add, toG_mul, toG_mul, toG_ofInt, toG_ofInt, toG_pow, toG_pow,
      toG_one, toG_isSigned23Sol_iff]
  exact GaussianCatalan.prop_signed_2_3_gaussian hε hδ (toG_ne hα) (toG_ne hβ)

theorem chal_prop_same_odd_prime_diff_two {p : Nat} {γ1 γ2 : GInt}
    (hp : IsNatPrime p) (h5 : 5 ≤ p) (hγ1 : γ1 ≠ 0) (hγ2 : γ2 ≠ 0) :
    γ2 ^ p - γ1 ^ p = ofInt 2 ↔ (γ1 = -1 ∧ γ2 = 1) := by
  rw [eq_iff_toG_eq (γ2 ^ p - γ1 ^ p) (ofInt 2), toG_sub, toG_pow, toG_pow, toG_ofInt,
      eq_iff_toG_eq γ1 (-1), eq_iff_toG_eq γ2 1]
  exact GaussianCatalan.prop_same_odd_prime_diff_two hp h5 (toG_ne hγ1) (toG_ne hγ2)

theorem chal_prop_no_mixed_3_p_not_dvd3 {p : Nat} {ε δ : Int} {α β : GInt}
    (hp : IsNatPrime p) (h5 : 5 ≤ p) (hε : IsSign ε) (hδ : IsSign δ)
    (hα : α ≠ 0) (hβ : β ≠ 0) (hnot3 : ¬(ofInt 3 ∣₉ β)) :
    ofInt ε * (α ^ (3 : Nat)) + ofInt δ * (β ^ p) ≠ 1 := by
  intro heq
  have heq' := congrArg toG heq
  rw [toG_add, toG_mul, toG_mul, toG_ofInt, toG_ofInt, toG_pow, toG_pow] at heq'
  have hnot3' : ¬GaussianCatalan.GInt.DvdG (GaussianCatalan.GInt.ofInt 3) (toG β) :=
    fun hd => hnot3 ((toG_dvdG_iff (ofInt 3) β).mpr hd)
  exact GaussianCatalan.no_mixed_3_p_not_dvd3 hp h5 hε hδ (toG_ne hα) (toG_ne hβ) hnot3' heq'

theorem chal_theorem1_no_high_exponent_gaussian_catalan
    (hATG : CoverXGaussianSpec) (hBox : FiniteGaussianSearchSpec)
    {m n : Nat} {ε δ : Int} {α β : GInt}
    (hm : 3 ≤ m) (hn : 3 ≤ n) (hε : IsSign ε) (hδ : IsSign δ)
    (hα : α ≠ 0) (hβ : β ≠ 0) :
    ofInt ε * (α ^ m) + ofInt δ * (β ^ n) ≠ 1 := by
  intro heq
  have heq' := congrArg toG heq
  rw [toG_add, toG_mul, toG_mul, toG_ofInt, toG_ofInt, toG_pow, toG_pow] at heq'
  exact GaussianCatalan.theorem1_high_exponents_from_spec
    (bridge_coverX hATG) (bridge_searchSpec hBox) hm hn hε hδ (toG_ne hα) (toG_ne hβ) heq'

theorem chal_theorem2_full_signed_gaussian_catalan
    (hATG : CoverXGaussianSpec) (hBox : FiniteGaussianSearchSpec)
    {m n : Nat} {ε δ : Int} {α β : GInt}
    (hm : 2 ≤ m) (hn : 2 ≤ n) (hε : IsSign ε) (hδ : IsSign δ)
    (hα : α ≠ 0) (hβ : β ≠ 0) :
    ofInt ε * (α ^ m) + ofInt δ * (β ^ n) = 1 ↔
      IsSignedGaussianCatalanSol m n ε δ α β := by
  rw [eq_iff_toG_eq, toG_add, toG_mul, toG_mul, toG_ofInt, toG_ofInt, toG_pow, toG_pow,
      toG_one, toG_isSignedGaussianCatalanSol_iff]
  exact GaussianCatalan.theorem2_full_signed_gaussian_catalan_from_spec
    (bridge_coverX hATG) (bridge_searchSpec hBox) hm hn hε hδ (toG_ne hα) (toG_ne hβ)

theorem chal_corollary1_classical_gaussian_catalan
    (hATG : CoverXGaussianSpec) (hBox : FiniteGaussianSearchSpec)
    {m n : Nat} {α β : GInt}
    (hm : 2 ≤ m) (hn : 2 ≤ n) (hα : α ≠ 0) (hβ : β ≠ 0) :
    α ^ m - β ^ n = 1 ↔ IsClassicalGaussianCatalanSol m n α β := by
  rw [eq_iff_toG_eq, toG_sub, toG_pow, toG_pow, toG_one,
      toG_isClassicalGaussianCatalanSol_iff]
  exact GaussianCatalan.corollary1_classical_gaussian_catalan_from_spec
    (bridge_coverX hATG) (bridge_searchSpec hBox) hm hn (toG_ne hα) (toG_ne hβ)

end GaussianCatalanChallenge
