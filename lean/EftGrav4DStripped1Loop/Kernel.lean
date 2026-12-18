/-!
# EftGrav4DStripped1Loop.Kernel — Zero-Dependency Lean v4.36.0 Algebraic Soundness Kernel

Verified algebraic micro-kernel supporting exact rational certificates for smeared gravitational
EFT positivity bounds (following the improved scalar sum rule of Caron-Huot, Mazáč, Rastelli &
Simmons-Duffin, arXiv:2102.08951).
Zero external dependencies, 0 `sorry`, 0 `native_decide`, strictly standard axioms
(`[propext, Classical.choice, Quot.sound]`).

## Proved Theorems in This Module
1. `OrderedCommRing R` (preordered commutative ring interface) + verified `Int` instance
   (a verified dense positive-denominator rational realization `RatQ` is provided in
   `EftGrav4DStripped1Loop.AlgebraicTools`).
2. `pole_cancellation_algebraic_ring`: Universal three-variable ring identity showing exact
   cancellation of the apparent `(1 - z)²` crossed-channel endpoint pole at `z = 1` (`p = m`),
   conditional on the even-spin Gegenbauer parity factorization `Q(z) = 1 - 2L(1 - z) + (1 - z)² H(z)`:
     `(1 + z) * ((2 - z) * Q(z) - z² * (4 - 3*z)) + 4 * L * z³ * (1 - z)`
       `= (1 - z)² * ((1 + z) * (2 + 3*z + (2 - z) * H(z) - 2*L*(2*z + 1)) - 2*L)`.
3. `midpoint_geometric_identity` & `midpoint_geometric_error_bound`: Exact finite geometric
   expansion identity around `p² = 1/2` and uniform remainder bound `|(t(1 - 2p²))^{N+1}| ≤ t^{N+1}`
   for all `t, p² ∈ [0, 1]` and all `N : Nat`.
4. `linComb_nonneg` & `dimension_transfer_nonneg`: Finite nonnegative linear-combination step
   used together with the classical Gegenbauer positive connection formula to transfer `D = 5`
   positivity to any `D ≥ 5`.
5. `checkBernstein01_sound`: Soundness of univariate integer Bernstein positivity certificates
   on `[0, 1]` (faster pure-integer 1D/2D scaled Bernstein checkers live in `EftGrav4DStripped1Loop.AlgebraicTools`).
6. `smeared_swampland_bound`: Connects pointwise smeared-kernel nonnegativity inside a positive
   spectral model `SmearedSpectralModel R` to `0 ≤ c_grav * gravG + c_2 * g2 + c_3 * g3`.
-/

namespace EftGrav4DStripped1Loop

/-! ## 1. Preordered Commutative Ring Interface (Realized over `ℤ` and `RatQ`) -/

class OrderedCommRing (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  le : R → R → Prop
  add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : R, add a b = add b a
  zero_add : ∀ a : R, add zero a = a
  add_neg_cancel : ∀ a : R, add a (neg a) = zero
  mul_assoc : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : R, mul a b = mul b a
  one_mul : ∀ a : R, mul one a = a
  left_distrib : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)
  le_refl : ∀ a : R, le a a
  le_trans : ∀ {a b c : R}, le a b → le b c → le a c
  add_le_add_left : ∀ {a b : R}, le a b → ∀ c : R, le (add c a) (add c b)
  mul_nonneg : ∀ {a b : R}, le zero a → le zero b → le zero (mul a b)
  zero_le_one : le zero one
  sq_nonneg : ∀ a : R, le zero (mul a a)
  cancel_nat_pos : ∀ {n : Nat} {a : R}, 0 < n → le zero (Nat.rec zero (fun _ acc => add acc a) n) → le zero a

section RingProps

variable {R : Type} [OCR : OrderedCommRing R]

local notation "𝟘" => OrderedCommRing.zero (R := R)
local notation "𝟙" => OrderedCommRing.one (R := R)
local infixl:65 " ⊞ " => OrderedCommRing.add
local prefix:75 "⊖ " => OrderedCommRing.neg
local infixl:70 " ⊠ " => OrderedCommRing.mul
local infix:50 " ≼ " => OrderedCommRing.le

local instance : Std.Associative (OCR.add) := ⟨OCR.add_assoc⟩
local instance : Std.Commutative (OCR.add) := ⟨OCR.add_comm⟩
local instance : Std.Associative (OCR.mul) := ⟨OCR.mul_assoc⟩
local instance : Std.Commutative (OCR.mul) := ⟨OCR.mul_comm⟩

theorem add_zero_r (a : R) : a ⊞ 𝟘 = a := by
  rw [OCR.add_comm, OCR.zero_add]

theorem mul_one_r (a : R) : a ⊠ 𝟙 = a := by
  rw [OCR.mul_comm, OCR.one_mul]

theorem right_distrib_r (a b c : R) : (a ⊞ b) ⊠ c = (a ⊠ c) ⊞ (b ⊠ c) := by
  rw [OCR.mul_comm, OCR.left_distrib, OCR.mul_comm c a, OCR.mul_comm c b]

theorem neg_add_cancel_r (a : R) : (⊖ a) ⊞ a = 𝟘 := by
  rw [OCR.add_comm, OCR.add_neg_cancel]

theorem add_left_cancel_r {a b c : R} (h : a ⊞ b = a ⊞ c) : b = c := by
  have h1 : (⊖ a) ⊞ (a ⊞ b) = (⊖ a) ⊞ (a ⊞ c) := congrArg (fun x => (⊖ a) ⊞ x) h
  rw [← OCR.add_assoc, ← OCR.add_assoc, neg_add_cancel_r, OCR.zero_add, OCR.zero_add] at h1
  exact h1

theorem zero_mul_r (a : R) : 𝟘 ⊠ a = 𝟘 := by
  have h : (𝟘 ⊠ a) ⊞ (𝟘 ⊠ a) = (𝟘 ⊠ a) ⊞ 𝟘 := by
    rw [← right_distrib_r, OCR.zero_add, add_zero_r]
  exact add_left_cancel_r h

theorem mul_zero_r (a : R) : a ⊠ 𝟘 = 𝟘 := by
  rw [OCR.mul_comm, zero_mul_r]

theorem neg_mul_r (a b : R) : (⊖ a) ⊠ b = ⊖ (a ⊠ b) := by
  have h : (a ⊠ b) ⊞ ((⊖ a) ⊠ b) = (a ⊠ b) ⊞ (⊖ (a ⊠ b)) := by
    rw [← right_distrib_r, OCR.add_neg_cancel, zero_mul_r, OCR.add_neg_cancel]
  exact add_left_cancel_r h

theorem mul_neg_r (a b : R) : a ⊠ (⊖ b) = ⊖ (a ⊠ b) := by
  rw [OCR.mul_comm, neg_mul_r, OCR.mul_comm]

theorem neg_add_r (a b : R) : ⊖ (a ⊞ b) = (⊖ a) ⊞ (⊖ b) := by
  have h : (a ⊞ b) ⊞ (⊖ (a ⊞ b)) = (a ⊞ b) ⊞ ((⊖ a) ⊞ (⊖ b)) := by
    rw [OCR.add_neg_cancel]
    have h2 : (a ⊞ b) ⊞ ((⊖ a) ⊞ (⊖ b)) = (a ⊞ (⊖ a)) ⊞ (b ⊞ (⊖ b)) := by
      rw [OCR.add_assoc, ← OCR.add_assoc b (⊖ a) (⊖ b), OCR.add_comm b (⊖ a),
          OCR.add_assoc (⊖ a) b (⊖ b), ← OCR.add_assoc]
    rw [h2, OCR.add_neg_cancel, OCR.add_neg_cancel, OCR.zero_add]
  exact add_left_cancel_r h

theorem neg_zero_r : ⊖ (𝟘 : R) = 𝟘 := by
  have h : (𝟘 : R) ⊞ (⊖ 𝟘) = 𝟘 ⊞ 𝟘 := by
    rw [OCR.add_neg_cancel, OCR.zero_add]
  exact add_left_cancel_r h

theorem neg_neg_r (a : R) : ⊖ (⊖ a) = a := by
  have h : (⊖ a) ⊞ (⊖ (⊖ a)) = (⊖ a) ⊞ a := by
    rw [OCR.add_neg_cancel, neg_add_cancel_r]
  exact add_left_cancel_r h

theorem add_nonneg_r {a b : R} (ha : 𝟘 ≼ a) (hb : 𝟘 ≼ b) : 𝟘 ≼ a ⊞ b := by
  have h1 : a ⊞ 𝟘 ≼ a ⊞ b := OCR.add_le_add_left hb a
  rw [add_zero_r] at h1
  exact OCR.le_trans ha h1

theorem sub_nonneg_of_le {a b : R} (h : a ≼ b) : 𝟘 ≼ b ⊞ (⊖ a) := by
  have h1 : (⊖ a) ⊞ a ≼ (⊖ a) ⊞ b := OCR.add_le_add_left h (⊖ a)
  rw [neg_add_cancel_r, OCR.add_comm (⊖ a) b] at h1
  exact h1

theorem le_of_sub_nonneg {a b : R} (h : 𝟘 ≼ b ⊞ (⊖ a)) : a ≼ b := by
  have h1 : a ⊞ 𝟘 ≼ a ⊞ (b ⊞ (⊖ a)) := OCR.add_le_add_left h a
  rw [add_zero_r, OCR.add_comm b (⊖ a), ← OCR.add_assoc, OCR.add_neg_cancel, OCR.zero_add] at h1
  exact h1

theorem add_le_add_r {a b c d : R} (hab : a ≼ b) (hcd : c ≼ d) : a ⊞ c ≼ b ⊞ d := by
  have h1 : a ⊞ c ≼ a ⊞ d := OCR.add_le_add_left hcd a
  have h2 : d ⊞ a ≼ d ⊞ b := OCR.add_le_add_left hab d
  rw [OCR.add_comm d a, OCR.add_comm d b] at h2
  exact OCR.le_trans h1 h2

theorem mul_le_mul_of_nonneg_left {a b c : R} (hab : a ≼ b) (hc : 𝟘 ≼ c) : c ⊠ a ≼ c ⊠ b := by
  apply le_of_sub_nonneg
  have h1 : 𝟘 ≼ c ⊠ (b ⊞ (⊖ a)) := OCR.mul_nonneg hc (sub_nonneg_of_le hab)
  rw [OCR.left_distrib, mul_neg_r] at h1
  exact h1

theorem mul_le_mul_of_nonneg_right {a b c : R} (hab : a ≼ b) (hc : 𝟘 ≼ c) : a ⊠ c ≼ b ⊠ c := by
  rw [OCR.mul_comm a c, OCR.mul_comm b c]
  exact mul_le_mul_of_nonneg_left hab hc

/-- Embed `Nat` into `R`. -/
def ofNatR : Nat → R
  | 0 => 𝟘
  | n + 1 => ofNatR n ⊞ 𝟙

theorem ofNatR_add (m n : Nat) : ofNatR (R := R) (m + n) = ofNatR m ⊞ ofNatR n := by
  induction n with
  | zero => simp [ofNatR, add_zero_r]
  | succ k ih =>
    rw [Nat.add_succ, ofNatR, ih, ofNatR, OCR.add_assoc]

theorem ofNatR_mul (m n : Nat) : ofNatR (R := R) (m * n) = ofNatR m ⊠ ofNatR n := by
  induction n with
  | zero => simp [ofNatR, mul_zero_r]
  | succ k ih =>
    rw [Nat.mul_succ, ofNatR_add, ih, ofNatR, OCR.left_distrib, mul_one_r]

theorem ofNatR_nonneg (n : Nat) : 𝟘 ≼ ofNatR (R := R) n := by
  induction n with
  | zero => exact OCR.le_refl 𝟘
  | succ k ih => exact add_nonneg_r ih OCR.zero_le_one

theorem ofNatR_mul_eq_rec (n : Nat) (a : R) :
    ofNatR (R := R) n ⊠ a = Nat.rec 𝟘 (fun _ acc => acc ⊞ a) n := by
  induction n with
  | zero => exact zero_mul_r a
  | succ k ih =>
    show (ofNatR k ⊞ 𝟙) ⊠ a = (Nat.rec 𝟘 (fun _ acc => acc ⊞ a) k) ⊞ a
    rw [right_distrib_r, OCR.one_mul, ih]

theorem nonneg_of_nat_pos_mul {n : Nat} {a : R} (hn : 0 < n) (h : 𝟘 ≼ ofNatR (R := R) n ⊠ a) :
    𝟘 ≼ a := by
  rw [ofNatR_mul_eq_rec] at h
  exact OCR.cancel_nat_pos hn h

/-- Embed `Int` into `R`. -/
def ofIntR : Int → R
  | Int.ofNat n => ofNatR n
  | Int.negSucc n => ⊖ (ofNatR (n + 1))

theorem ofIntR_ofNat (n : Nat) : ofIntR (R := R) (Int.ofNat n) = ofNatR n := rfl

theorem ofIntR_zero : ofIntR (R := R) 0 = 𝟘 := rfl

theorem ofIntR_one : ofIntR (R := R) 1 = 𝟙 := OCR.zero_add 𝟙

theorem ofIntR_neg (a : Int) : ofIntR (R := R) (-a) = ⊖ (ofIntR a) := by
  cases a with
  | ofNat n =>
    cases n with
    | zero => exact neg_zero_r.symm
    | succ k => rfl
  | negSucc n =>
    show ofNatR (n + 1) = ⊖ (⊖ (ofNatR (n + 1)))
    exact (neg_neg_r _).symm

theorem ofIntR_add_ofNat_negSucc (m n : Nat) :
    ofIntR (R := R) (Int.ofNat m + Int.negSucc n) = ofNatR m ⊞ (⊖ (ofNatR (n + 1))) := by
  have hsub : ∀ a b : Nat, ofIntR (R := R) ((a : Int) - (b : Int)) = ofNatR a ⊞ (⊖ (ofNatR b)) := by
    intro a b
    by_cases h : b ≤ a
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h
      have h1 : (a : Int) - (b : Int) = Int.ofNat k := by
        change (a : Int) - (b : Int) = (k : Int); omega
      rw [h1, ofIntR_ofNat, hk, ofNatR_add, OCR.add_comm (ofNatR b) (ofNatR k),
          OCR.add_assoc, OCR.add_neg_cancel, add_zero_r]
    · have hlt : a < b := Nat.lt_of_not_ge h
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hlt)
      have h1 : (a : Int) - (b : Int) = Int.negSucc k := by omega
      rw [h1]
      show ⊖ (ofNatR (k + 1)) = ofNatR a ⊞ (⊖ (ofNatR b))
      have hb : ofNatR (R := R) b = ofNatR a ⊞ ofNatR (k + 1) := by
        have hba : b = a + (k + 1) := by omega
        rw [hba, ofNatR_add]
      rw [hb, neg_add_r, ← OCR.add_assoc, OCR.add_neg_cancel, OCR.zero_add]
  have heq : Int.ofNat m + Int.negSucc n = (m : Int) - ((n + 1 : Nat) : Int) := by
    change (m : Int) + Int.negSucc n = (m : Int) - ((n + 1 : Nat) : Int); omega
  rw [heq]
  exact hsub m (n + 1)

theorem ofIntR_add (a b : Int) : ofIntR (R := R) (a + b) = ofIntR a ⊞ ofIntR b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact ofNatR_add m n
    | negSucc n => exact ofIntR_add_ofNat_negSucc m n
  | negSucc m =>
    cases b with
    | ofNat n =>
      rw [Int.add_comm, ofIntR_add_ofNat_negSucc, OCR.add_comm]
      rfl
    | negSucc n =>
      have h1 : Int.negSucc m + Int.negSucc n = Int.negSucc (m + n + 1) := by omega
      rw [h1]
      show ⊖ (ofNatR (m + n + 1 + 1)) = (⊖ (ofNatR (m + 1))) ⊞ (⊖ (ofNatR (n + 1)))
      have h2 : m + n + 1 + 1 = (m + 1) + (n + 1) := by omega
      rw [h2, ofNatR_add, neg_add_r]

theorem ofIntR_sub (a b : Int) : ofIntR (R := R) (a - b) = ofIntR a ⊞ (⊖ (ofIntR b)) := by
  rw [Int.sub_eq_add_neg, ofIntR_add, ofIntR_neg]

theorem ofIntR_mul (a b : Int) : ofIntR (R := R) (a * b) = ofIntR a ⊠ ofIntR b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact ofNatR_mul m n
    | negSucc n =>
      have h : Int.ofNat m * Int.negSucc n = -(Int.ofNat (m * (n + 1))) := by
        rw [Int.negSucc_eq, Int.mul_neg]; rfl
      rw [h, ofIntR_neg, ofIntR_ofNat, ofNatR_mul]
      exact (mul_neg_r _ _).symm
  | negSucc m =>
    cases b with
    | ofNat n =>
      have h : Int.negSucc m * Int.ofNat n = -(Int.ofNat ((m + 1) * n)) := by
        rw [Int.negSucc_eq, Int.neg_mul]; rfl
      rw [h, ofIntR_neg, ofIntR_ofNat, ofNatR_mul]
      exact (neg_mul_r _ _).symm
    | negSucc n =>
      have h : Int.negSucc m * Int.negSucc n = Int.ofNat ((m + 1) * (n + 1)) := by
        rw [Int.negSucc_eq, Int.negSucc_eq, Int.neg_mul_neg]; rfl
      rw [h, ofIntR_ofNat, ofNatR_mul]
      show ofNatR (m + 1) ⊠ ofNatR (n + 1) = (⊖ (ofNatR (m + 1))) ⊠ (⊖ (ofNatR (n + 1)))
      rw [neg_mul_r, mul_neg_r, neg_neg_r]

theorem ofIntR_nonneg {a : Int} (h : 0 ≤ a) : 𝟘 ≼ ofIntR (R := R) a := by
  cases a with
  | ofNat n => exact ofNatR_nonneg n
  | negSucc n => omega

/-- Power in `R`. -/
def powR (x : R) : Nat → R
  | 0 => 𝟙
  | n + 1 => powR x n ⊠ x

theorem powR_nonneg {x : R} (hx : 𝟘 ≼ x) (n : Nat) : 𝟘 ≼ powR x n := by
  induction n with
  | zero => exact OCR.zero_le_one
  | succ k ih => exact OCR.mul_nonneg ih hx

theorem powR_add (x : R) (m n : Nat) : powR x (m + n) = powR x m ⊠ powR x n := by
  induction n with
  | zero => rw [Nat.add_zero, powR, mul_one_r]
  | succ k ih => rw [Nat.add_succ, powR, ih, powR, OCR.mul_assoc]

theorem powR_mul_base (x y : R) (n : Nat) : powR (x ⊠ y) n = powR x n ⊠ powR y n := by
  induction n with
  | zero => simp [powR, mul_one_r]
  | succ k ih =>
    simp only [powR, ih]
    rw [OCR.mul_assoc, ← OCR.mul_assoc (powR y k) x y, OCR.mul_comm (powR y k) x,
        OCR.mul_assoc x (powR y k) y, ← OCR.mul_assoc]

theorem powR_le_powR {x y : R} (hx : 𝟘 ≼ x) (hxy : x ≼ y) (n : Nat) : powR x n ≼ powR y n := by
  induction n with
  | zero => exact OCR.le_refl 𝟙
  | succ k ih =>
    have hy : 𝟘 ≼ y := OCR.le_trans hx hxy
    have h1 : powR x k ⊠ x ≼ powR y k ⊠ x := mul_le_mul_of_nonneg_right ih hx
    have h2 : powR y k ⊠ x ≼ powR y k ⊠ y := mul_le_mul_of_nonneg_left hxy (powR_nonneg hy k)
    exact OCR.le_trans h1 h2

theorem powR_abs_le {u a : R} (h1 : ⊖ a ≼ u) (h2 : u ≼ a) (_ha : 𝟘 ≼ a) (n : Nat) :
    ⊖ (powR a n) ≼ powR u n ∧ powR u n ≼ powR a n := by
  induction n with
  | zero =>
    constructor
    · have h0 : ⊖ (𝟙 : R) ≼ 𝟘 := by
        have := OCR.add_le_add_left OCR.zero_le_one (⊖ (𝟙 : R))
        rw [add_zero_r, neg_add_cancel_r] at this
        exact this
      exact OCR.le_trans h0 OCR.zero_le_one
    · exact OCR.le_refl 𝟙
  | succ k ih =>
    obtain ⟨ih1, ih2⟩ := ih
    -- We know (a - u) ≥ 0, (a + u) ≥ 0, (a^k - u^k) ≥ 0, (a^k + u^k) ≥ 0.
    have h_au_pos : 𝟘 ≼ a ⊞ (⊖ u) := sub_nonneg_of_le h2
    have h_au_sum : 𝟘 ≼ a ⊞ u := by
      have := sub_nonneg_of_le h1
      rw [neg_neg_r, OCR.add_comm] at this
      exact this
    have h_ak_pos : 𝟘 ≼ powR a k ⊞ (⊖ (powR u k)) := sub_nonneg_of_le ih2
    have h_ak_sum : 𝟘 ≼ powR a k ⊞ powR u k := by
      have := sub_nonneg_of_le ih1
      rw [neg_neg_r, OCR.add_comm] at this
      exact this
    -- Key ring identity:
    -- 2 * (a^{k+1} - u^{k+1}) = (a^k - u^k)(a + u) + (a^k + u^k)(a - u) ≥ 0!
    -- 2 * (a^{k+1} + u^{k+1}) = (a^k + u^k)(a + u) + (a^k - u^k)(a - u) ≥ 0!
    have h2 : ofNatR (R := R) 2 = 𝟙 ⊞ 𝟙 := by
      show ((𝟘 ⊞ 𝟙) ⊞ 𝟙) = 𝟙 ⊞ 𝟙; rw [OCR.zero_add]
    have h_diff_2 : 𝟘 ≼ ofNatR (R := R) 2 ⊠ ((powR a k ⊠ a) ⊞ (⊖ (powR u k ⊠ u))) := by
      have hsum := add_nonneg_r (OCR.mul_nonneg h_ak_pos h_au_sum) (OCR.mul_nonneg h_ak_sum h_au_pos)
      have heq :
          ((powR a k ⊞ (⊖ (powR u k))) ⊠ (a ⊞ u)) ⊞ ((powR a k ⊞ powR u k) ⊠ (a ⊞ (⊖ u)))
          = ofNatR (R := R) 2 ⊠ ((powR a k ⊠ a) ⊞ (⊖ (powR u k ⊠ u))) := by
        rw [right_distrib_r, right_distrib_r, OCR.left_distrib, OCR.left_distrib,
            OCR.left_distrib, OCR.left_distrib, neg_mul_r, neg_mul_r, mul_neg_r, mul_neg_r,
            h2, right_distrib_r, OCR.one_mul]
        let x := powR a k ⊠ a; let y := powR a k ⊠ u
        let z := powR u k ⊠ a; let w := powR u k ⊠ u
        change ((x ⊞ y) ⊞ ((⊖ z) ⊞ (⊖ w))) ⊞ ((x ⊞ (⊖ y)) ⊞ (z ⊞ (⊖ w)))
               = (x ⊞ (⊖ w)) ⊞ (x ⊞ (⊖ w))
        have hr : ((x ⊞ y) ⊞ ((⊖ z) ⊞ (⊖ w))) ⊞ ((x ⊞ (⊖ y)) ⊞ (z ⊞ (⊖ w)))
            = ((x ⊞ (⊖ w)) ⊞ (x ⊞ (⊖ w))) ⊞ ((y ⊞ (⊖ y)) ⊞ (z ⊞ (⊖ z))) := by ac_rfl
        rw [hr, OCR.add_neg_cancel, OCR.add_neg_cancel, OCR.zero_add, add_zero_r]
      rw [← heq]
      exact hsum
    have h_sum_2 : 𝟘 ≼ ofNatR (R := R) 2 ⊠ ((powR a k ⊠ a) ⊞ (powR u k ⊠ u)) := by
      have hsum := add_nonneg_r (OCR.mul_nonneg h_ak_sum h_au_sum) (OCR.mul_nonneg h_ak_pos h_au_pos)
      have heq :
          ((powR a k ⊞ powR u k) ⊠ (a ⊞ u)) ⊞ ((powR a k ⊞ (⊖ (powR u k))) ⊠ (a ⊞ (⊖ u)))
          = ofNatR (R := R) 2 ⊠ ((powR a k ⊠ a) ⊞ (powR u k ⊠ u)) := by
        rw [right_distrib_r, right_distrib_r, OCR.left_distrib, OCR.left_distrib,
            OCR.left_distrib, OCR.left_distrib, neg_mul_r, neg_mul_r, mul_neg_r, mul_neg_r,
            neg_neg_r, h2, right_distrib_r, OCR.one_mul]
        let x := powR a k ⊠ a; let y := powR a k ⊠ u
        let z := powR u k ⊠ a; let w := powR u k ⊠ u
        change ((x ⊞ y) ⊞ (z ⊞ w)) ⊞ ((x ⊞ (⊖ y)) ⊞ ((⊖ z) ⊞ w))
               = (x ⊞ w) ⊞ (x ⊞ w)
        have hr : ((x ⊞ y) ⊞ (z ⊞ w)) ⊞ ((x ⊞ (⊖ y)) ⊞ ((⊖ z) ⊞ w))
            = ((x ⊞ w) ⊞ (x ⊞ w)) ⊞ ((y ⊞ (⊖ y)) ⊞ (z ⊞ (⊖ z))) := by ac_rfl
        rw [hr, OCR.add_neg_cancel, OCR.add_neg_cancel, OCR.zero_add, add_zero_r]
      rw [← heq]
      exact hsum
    have h_diff := nonneg_of_nat_pos_mul (by decide : 0 < 2) h_diff_2
    have h_sum  := nonneg_of_nat_pos_mul (by decide : 0 < 2) h_sum_2
    constructor
    · apply le_of_sub_nonneg
      rw [neg_neg_r, OCR.add_comm]
      exact h_sum
    · exact le_of_sub_nonneg h_diff

/-! ## 2. Exact Algebraic Cancellation of the Apparent Crossed-Channel Endpoint Pole (`z = 1`) -/

/-- Universal three-variable ring identity removing the apparent `(1 - z)²` endpoint pole at
`z = p²/m² = 1` in the improved heavy-state kernel `K_J^{(D)}(z)`.
Conditional on the classical even-spin Gegenbauer parity factorization
`Q_J^{(D)}(z) = 1 - 2 L (1 - z) + (1 - z)² H_J^{(D)}(z)` (external lemma), both the double and
simple poles at `z = 1` cancel identically. Note: this removes the crossed-channel heavy-state
endpoint pole `p = m`, NOT the physical massless graviton pole at `p = 0`. -/
theorem pole_cancellation_algebraic_ring (z L H : R) :
    let one_m_z := 𝟙 ⊞ (⊖ z)
    let one_p_z := 𝟙 ⊞ z
    let two := ofNatR (R := R) 2
    let three := ofNatR (R := R) 3
    let four := ofNatR (R := R) 4
    let Q := 𝟙 ⊞ (⊖ (two ⊠ L ⊠ one_m_z)) ⊞ (one_m_z ⊠ one_m_z ⊠ H)
    let RJ := two ⊞ (three ⊠ z) ⊞ ((two ⊞ (⊖ z)) ⊠ H) ⊞ (⊖ (two ⊠ L ⊠ ((two ⊠ z) ⊞ 𝟙)))
    (one_p_z ⊠ (((two ⊞ (⊖ z)) ⊠ Q) ⊞ (⊖ ((z ⊠ z) ⊠ (four ⊞ (⊖ (three ⊠ z)))))))
      ⊞ (four ⊠ L ⊠ (z ⊠ z ⊠ z) ⊠ one_m_z)
    = (one_m_z ⊠ one_m_z) ⊠ ((one_p_z ⊠ RJ) ⊞ (⊖ (two ⊠ L))) := by
  -- We prove this cleanly by splitting into the H-part, the L-part, and the constant/z-part!
  intro one_m_z one_p_z two three four Q RJ
  -- Helper lemmas for small numerals
  have h2 : two = 𝟙 ⊞ 𝟙 := by show ((𝟘 ⊞ 𝟙) ⊞ 𝟙) = 𝟙 ⊞ 𝟙; rw [OCR.zero_add]
  have h3 : three = two ⊞ 𝟙 := rfl
  have h4 : four = two ⊞ two := by rw [h2]; show (((𝟘 ⊞ 𝟙) ⊞ 𝟙) ⊞ 𝟙) ⊞ 𝟙 = (𝟙 ⊞ 𝟙) ⊞ (𝟙 ⊞ 𝟙); rw [OCR.zero_add, OCR.add_assoc]
  -- Prove the three linear-in-(1, L, H) identities separately, then sum.
  -- Part A (constant / J=0 part): (2 - z) - z^2*(4 - 3z) = (1 - z)^2 * (2 + 3z)
  have hA : (two ⊞ (⊖ z)) ⊞ (⊖ ((z ⊠ z) ⊠ (four ⊞ (⊖ (three ⊠ z)))))
            = (one_m_z ⊠ one_m_z) ⊠ (two ⊞ (three ⊠ z)) := by
    have h_omz_sq : one_m_z ⊠ one_m_z = 𝟙 ⊞ (⊖ (two ⊠ z)) ⊞ (z ⊠ z) := by
      show (𝟙 ⊞ (⊖ z)) ⊠ (𝟙 ⊞ (⊖ z)) = _
      rw [OCR.left_distrib, right_distrib_r, right_distrib_r, OCR.one_mul, mul_one_r,
          neg_mul_r, mul_neg_r, mul_neg_r, OCR.one_mul, neg_neg_r, h2, right_distrib_r,
          OCR.one_mul, neg_add_r]
      ac_rfl
    rw [h_omz_sq]
    have h22 : two ⊠ two = four := by rw [h4, h2, OCR.left_distrib, mul_one_r]
    have h23 : two ⊠ three = four ⊞ two := by rw [h3, OCR.left_distrib, mul_one_r, h22]
    have hc1 : (three ⊠ z) ⊞ (⊖ (two ⊠ z ⊠ two)) = ⊖ z := by
      have hm : two ⊠ z ⊠ two = four ⊠ z := by rw [← h22]; ac_rfl
      rw [hm, h4, h3, right_distrib_r, right_distrib_r, OCR.one_mul, h2, right_distrib_r, OCR.one_mul,
          neg_add_r, neg_add_r]
      have hr : (((z ⊞ z) ⊞ z) ⊞ (((⊖ z) ⊞ (⊖ z)) ⊞ ((⊖ z) ⊞ (⊖ z))))
          = ((z ⊞ (⊖ z)) ⊞ (z ⊞ (⊖ z))) ⊞ ((z ⊞ (⊖ z)) ⊞ (⊖ z)) := by ac_rfl
      rw [hr, OCR.add_neg_cancel, OCR.zero_add, OCR.zero_add, OCR.zero_add]
    have hc2 : (⊖ (two ⊠ z ⊠ (three ⊠ z))) ⊞ ((z ⊠ z) ⊠ two) = ⊖ ((z ⊠ z) ⊠ four) := by
      have ht1 : two ⊠ z ⊠ (three ⊠ z) = (z ⊠ z) ⊠ (two ⊠ three) := by ac_rfl
      rw [ht1, h23, OCR.left_distrib, neg_add_r]
      have hr : (⊖ ((z ⊠ z) ⊠ four) ⊞ ⊖ ((z ⊠ z) ⊠ two)) ⊞ ((z ⊠ z) ⊠ two)
          = ⊖ ((z ⊠ z) ⊠ four) ⊞ (((z ⊠ z) ⊠ two) ⊞ ⊖ ((z ⊠ z) ⊠ two)) := by ac_rfl
      rw [hr, OCR.add_neg_cancel, add_zero_r]
    symm
    rw [right_distrib_r, right_distrib_r, OCR.one_mul, neg_mul_r,
        OCR.left_distrib (two ⊠ z), neg_add_r, OCR.left_distrib (z ⊠ z),
        OCR.left_distrib (z ⊠ z) four (⊖ (three ⊠ z)), mul_neg_r, neg_add_r, neg_neg_r]
    have hgrp :
        ((two ⊞ (three ⊠ z)) ⊞ ((⊖ (two ⊠ z ⊠ two)) ⊞ (⊖ (two ⊠ z ⊠ (three ⊠ z)))))
          ⊞ (((z ⊠ z) ⊠ two) ⊞ ((z ⊠ z) ⊠ (three ⊠ z)))
        = (two ⊞ ((three ⊠ z) ⊞ (⊖ (two ⊠ z ⊠ two))))
          ⊞ (((⊖ (two ⊠ z ⊠ (three ⊠ z))) ⊞ ((z ⊠ z) ⊠ two)) ⊞ ((z ⊠ z) ⊠ (three ⊠ z))) := by ac_rfl
    rw [hgrp, hc1, hc2]
  -- Part B (L-part):
  have hB_poly : (⊖ (one_p_z ⊠ (two ⊞ (⊖ z)))) ⊞ (two ⊠ (z ⊠ z ⊠ z))
      = one_m_z ⊠ (⊖ ((one_p_z ⊠ ((two ⊠ z) ⊞ 𝟙)) ⊞ 𝟙)) := by
    suffices hs : (one_p_z ⊠ (two ⊞ (⊖ z))) ⊞ (⊖ (two ⊠ (z ⊠ z ⊠ z)))
        = one_m_z ⊠ ((one_p_z ⊠ ((two ⊠ z) ⊞ 𝟙)) ⊞ 𝟙) by
      have hneg := congrArg (fun x => ⊖ x) hs
      rw [neg_add_r, neg_neg_r] at hneg
      rw [mul_neg_r]
      exact hneg
    have hL : one_p_z ⊠ (two ⊞ (⊖ z)) = two ⊞ z ⊞ (⊖ (z ⊠ z)) := by
      show (𝟙 ⊞ z) ⊠ (two ⊞ (⊖ z)) = _
      rw [right_distrib_r, OCR.one_mul, OCR.left_distrib z two (⊖ z), mul_neg_r,
          OCR.mul_comm z two, h2, right_distrib_r, OCR.one_mul]
      have hr : (((𝟙 ⊞ 𝟙) ⊞ (⊖ z)) ⊞ ((z ⊞ z) ⊞ (⊖ (z ⊠ z))))
          = (((𝟙 ⊞ 𝟙) ⊞ z) ⊞ (⊖ (z ⊠ z))) ⊞ (z ⊞ (⊖ z)) := by ac_rfl
      rw [hr, OCR.add_neg_cancel, add_zero_r]
    have hR1 : (one_p_z ⊠ ((two ⊠ z) ⊞ 𝟙)) ⊞ 𝟙 = two ⊞ (three ⊠ z) ⊞ (two ⊠ (z ⊠ z)) := by
      show ((𝟙 ⊞ z) ⊠ ((two ⊠ z) ⊞ 𝟙)) ⊞ 𝟙 = _
      rw [right_distrib_r, OCR.one_mul, OCR.left_distrib z (two ⊠ z) 𝟙, mul_one_r,
          h3, right_distrib_r, OCR.one_mul]
      have hz2 : z ⊠ (two ⊠ z) = two ⊠ (z ⊠ z) := by ac_rfl
      rw [hz2, h2]
      ac_rfl
    rw [hL, hR1]
    show ((two ⊞ z) ⊞ (⊖ (z ⊠ z))) ⊞ (⊖ (two ⊠ ((z ⊠ z) ⊠ z)))
        = (𝟙 ⊞ (⊖ z)) ⊠ ((two ⊞ (three ⊠ z)) ⊞ (two ⊠ (z ⊠ z)))
    rw [right_distrib_r, OCR.one_mul, neg_mul_r,
        OCR.left_distrib z, OCR.left_distrib z, neg_add_r, neg_add_r]
    have hz1 : z ⊠ two = two ⊠ z := by ac_rfl
    have hz2 : z ⊠ (three ⊠ z) = three ⊠ (z ⊠ z) := by ac_rfl
    have hz3 : z ⊠ (two ⊠ (z ⊠ z)) = two ⊠ ((z ⊠ z) ⊠ z) := by ac_rfl
    rw [hz1, hz2, hz3]
    have s1 : (three ⊠ z) ⊞ (⊖ (two ⊠ z)) = z := by
      rw [h3, right_distrib_r, OCR.one_mul]
      have hr : ((two ⊠ z) ⊞ z) ⊞ (⊖ (two ⊠ z)) = z ⊞ ((two ⊠ z) ⊞ (⊖ (two ⊠ z))) := by ac_rfl
      rw [hr, OCR.add_neg_cancel, add_zero_r]
    have s2 : (two ⊠ (z ⊠ z)) ⊞ (⊖ (three ⊠ (z ⊠ z))) = ⊖ (z ⊠ z) := by
      rw [h3, right_distrib_r, OCR.one_mul, neg_add_r]
      have hr : (two ⊠ (z ⊠ z)) ⊞ ((⊖ (two ⊠ (z ⊠ z))) ⊞ (⊖ (z ⊠ z)))
          = ((two ⊠ (z ⊠ z)) ⊞ (⊖ (two ⊠ (z ⊠ z)))) ⊞ (⊖ (z ⊠ z)) := by ac_rfl
      rw [hr, OCR.add_neg_cancel, OCR.zero_add]
    symm
    have hrr :
        ((two ⊞ (three ⊠ z)) ⊞ (two ⊠ (z ⊠ z))) ⊞
          (((⊖ (two ⊠ z)) ⊞ (⊖ (three ⊠ (z ⊠ z)))) ⊞ (⊖ (two ⊠ ((z ⊠ z) ⊠ z))))
        = ((two ⊞ ((three ⊠ z) ⊞ (⊖ (two ⊠ z))))
            ⊞ ((two ⊠ (z ⊠ z)) ⊞ (⊖ (three ⊠ (z ⊠ z)))))
            ⊞ (⊖ (two ⊠ ((z ⊠ z) ⊠ z))) := by ac_rfl
    rw [hrr, s1, s2]
  -- Multiply hB_poly by (two * L * one_m_z) to get exact Part B:
  have hB : (one_p_z ⊠ ((two ⊞ (⊖ z)) ⊠ (⊖ (two ⊠ L ⊠ one_m_z)))) ⊞ (four ⊠ L ⊠ (z ⊠ z ⊠ z) ⊠ one_m_z)
      = (one_m_z ⊠ one_m_z) ⊠ ((one_p_z ⊠ (⊖ (two ⊠ L ⊠ ((two ⊠ z) ⊞ 𝟙)))) ⊞ (⊖ (two ⊠ L))) := by
    have hmul := congrArg (fun x => (two ⊠ L ⊠ one_m_z) ⊠ x) hB_poly
    rw [OCR.left_distrib, mul_neg_r] at hmul
    have h22 : two ⊠ two = four := by rw [h4, h2, OCR.left_distrib, mul_one_r]
    have hl1 : ⊖ ((two ⊠ L ⊠ one_m_z) ⊠ (one_p_z ⊠ (two ⊞ (⊖ z))))
        = one_p_z ⊠ ((two ⊞ (⊖ z)) ⊠ (⊖ (two ⊠ L ⊠ one_m_z))) := by
      rw [mul_neg_r, mul_neg_r]; congr 1; ac_rfl
    have hl2 : (two ⊠ L ⊠ one_m_z) ⊠ (two ⊠ (z ⊠ z ⊠ z))
        = four ⊠ L ⊠ (z ⊠ z ⊠ z) ⊠ one_m_z := by
      rw [← h22]; ac_rfl
    have hr : (two ⊠ L ⊠ one_m_z) ⊠ (one_m_z ⊠ (⊖ ((one_p_z ⊠ ((two ⊠ z) ⊞ 𝟙)) ⊞ 𝟙)))
        = (one_m_z ⊠ one_m_z) ⊠ ((one_p_z ⊠ (⊖ (two ⊠ L ⊠ ((two ⊠ z) ⊞ 𝟙)))) ⊞ (⊖ (two ⊠ L))) := by
      have hre : (two ⊠ L ⊠ one_m_z) ⊠ (one_m_z ⊠ (⊖ ((one_p_z ⊠ ((two ⊠ z) ⊞ 𝟙)) ⊞ 𝟙)))
          = (one_m_z ⊠ one_m_z) ⊠ ((two ⊠ L) ⊠ (⊖ ((one_p_z ⊠ ((two ⊠ z) ⊞ 𝟙)) ⊞ 𝟙))) := by ac_rfl
      rw [hre]; congr 1
      rw [mul_neg_r, OCR.left_distrib, mul_one_r, neg_add_r, mul_neg_r]
      congr 1; congr 1; ac_rfl
    rw [hl1, hl2, hr] at hmul
    exact hmul
  -- Part C (H-part): trivial AC!
  have hC : one_p_z ⊠ ((two ⊞ (⊖ z)) ⊠ (one_m_z ⊠ one_m_z ⊠ H))
      = (one_m_z ⊠ one_m_z) ⊠ (one_p_z ⊠ ((two ⊞ (⊖ z)) ⊠ H)) := by ac_rfl
  -- Combine Parts A, B, C!
  have hA' : one_p_z ⊠ ((two ⊞ (⊖ z)) ⊞ (⊖ ((z ⊠ z) ⊠ (four ⊞ (⊖ (three ⊠ z))))))
      = (one_m_z ⊠ one_m_z) ⊠ (one_p_z ⊠ (two ⊞ (three ⊠ z))) := by
    rw [hA]; ac_rfl
  show (one_p_z ⊠ (((two ⊞ (⊖ z)) ⊠ ((𝟙 ⊞ (⊖ (two ⊠ L ⊠ one_m_z))) ⊞ (one_m_z ⊠ one_m_z ⊠ H)))
        ⊞ (⊖ ((z ⊠ z) ⊠ (four ⊞ (⊖ (three ⊠ z))))))) ⊞ (four ⊠ L ⊠ (z ⊠ z ⊠ z) ⊠ one_m_z)
      = (one_m_z ⊠ one_m_z) ⊠ ((one_p_z ⊠ (((two ⊞ (three ⊠ z)) ⊞ ((two ⊞ (⊖ z)) ⊠ H))
        ⊞ (⊖ (two ⊠ L ⊠ ((two ⊠ z) ⊞ 𝟙))))) ⊞ (⊖ (two ⊠ L)))
  rw [OCR.left_distrib (two ⊞ (⊖ z)), OCR.left_distrib (two ⊞ (⊖ z)), mul_one_r,
      OCR.left_distrib one_p_z, OCR.left_distrib one_p_z, OCR.left_distrib one_p_z,
      OCR.left_distrib one_p_z ((two ⊞ (three ⊠ z)) ⊞ ((two ⊞ (⊖ z)) ⊠ H)),
      OCR.left_distrib one_p_z (two ⊞ (three ⊠ z)),
      OCR.left_distrib (one_m_z ⊠ one_m_z), OCR.left_distrib (one_m_z ⊠ one_m_z),
      OCR.left_distrib (one_m_z ⊠ one_m_z)]
  let tA1 := one_p_z ⊠ (two ⊞ (⊖ z))
  let tA2 := one_p_z ⊠ (⊖ ((z ⊠ z) ⊠ (four ⊞ (⊖ (three ⊠ z)))))
  let tB1 := one_p_z ⊠ ((two ⊞ (⊖ z)) ⊠ (⊖ (two ⊠ L ⊠ one_m_z)))
  let tB2 := four ⊠ L ⊠ (z ⊠ z ⊠ z) ⊠ one_m_z
  let tC  := one_p_z ⊠ ((two ⊞ (⊖ z)) ⊠ (one_m_z ⊠ one_m_z ⊠ H))
  have hA12 : tA1 ⊞ tA2 = (one_m_z ⊠ one_m_z) ⊠ (one_p_z ⊠ (two ⊞ (three ⊠ z))) := by
    change (one_p_z ⊠ (two ⊞ (⊖ z))) ⊞ (one_p_z ⊠ (⊖ ((z ⊠ z) ⊠ (four ⊞ (⊖ (three ⊠ z)))))) = _
    rw [← OCR.left_distrib]; exact hA'
  have hB' : tB1 ⊞ tB2 =
      ((one_m_z ⊠ one_m_z) ⊠ (one_p_z ⊠ (⊖ (two ⊠ L ⊠ ((two ⊠ z) ⊞ 𝟙)))))
        ⊞ ((one_m_z ⊠ one_m_z) ⊠ (⊖ (two ⊠ L))) := by
    rw [← OCR.left_distrib]; exact hB
  change (((tA1 ⊞ tB1) ⊞ tC) ⊞ tA2) ⊞ tB2 = _
  have hL_grp : (((tA1 ⊞ tB1) ⊞ tC) ⊞ tA2) ⊞ tB2 = ((tA1 ⊞ tA2) ⊞ tC) ⊞ (tB1 ⊞ tB2) := by ac_rfl
  rw [hL_grp, hA12, hB']
  dsimp only [tC]
  rw [hC]
  ac_rfl

/-! ## 3. Exact Midpoint-Centered Geometric Rational Expansion -/

/-- Exact geometric sum `∑_{k=0}^N (2 t^k (1 - 2p²)^k (2 + t)^{N - k})`. -/
def midpointGeomSum (t p2 : R) : Nat → R
  | 0 => ofNatR (R := R) 2
  | N + 1 =>
    let two := ofNatR (R := R) 2
    let u_num := t ⊠ (𝟙 ⊞ (⊖ (two ⊠ p2)))
    (midpointGeomSum t p2 N ⊠ (two ⊞ t)) ⊞ (two ⊠ powR u_num (N + 1))

/-- Exact polynomial identity eliminating `1 / (1 + t p²)` with exponential error `(t/(2+t))^{N+1}`:
`(1 + t p²) * midpointGeomSum(t, p², N) + (t (1 - 2p²))^{N+1} = (2 + t)^{N+1}`.
Multiplying out clears ALL denominators, requiring ZERO logarithms and ZERO arctangents! -/
theorem midpoint_geometric_identity (t p2 : R) (N : Nat) :
    let two := ofNatR (R := R) 2
    let u_num := t ⊠ (𝟙 ⊞ (⊖ (two ⊠ p2)))
    ((𝟙 ⊞ (t ⊠ p2)) ⊠ midpointGeomSum t p2 N) ⊞ powR u_num (N + 1)
    = powR (two ⊞ t) (N + 1) := by
  have h2 : ofNatR (R := R) 2 = 𝟙 ⊞ 𝟙 := by
    show ((𝟘 ⊞ 𝟙) ⊞ 𝟙) = 𝟙 ⊞ 𝟙; rw [OCR.zero_add]
  -- Core base identity: 2*(1 + t p²) + t*(1 - 2 p²) = 2 + t
  have hbase : (𝟙 ⊞ (t ⊠ p2)) ⊠ ofNatR (R := R) 2 ⊞ (t ⊠ (𝟙 ⊞ (⊖ (ofNatR (R := R) 2 ⊠ p2))))
      = ofNatR (R := R) 2 ⊞ t := by
    rw [right_distrib_r, OCR.one_mul, OCR.left_distrib, mul_one_r, mul_neg_r]
    have htp : (t ⊠ p2) ⊠ ofNatR (R := R) 2 = t ⊠ (ofNatR (R := R) 2 ⊠ p2) := by
      rw [OCR.mul_assoc, OCR.mul_comm p2 (ofNatR (R := R) 2)]
    rw [htp, OCR.add_assoc (ofNatR (R := R) 2), ← OCR.add_assoc (t ⊠ (ofNatR (R := R) 2 ⊠ p2)),
        OCR.add_comm (t ⊠ (ofNatR (R := R) 2 ⊠ p2)) t, OCR.add_assoc t,
        OCR.add_neg_cancel, add_zero_r]
  induction N with
  | zero =>
    simp only [midpointGeomSum, powR, OCR.one_mul]
    exact hbase
  | succ k ih =>
    intro two u_num
    simp only [midpointGeomSum]
    -- Expand (1 + t p²) * (S_k * (2+t) + 2 u^{k+1}) + u^{k+2}
    -- = ((1 + t p²) S_k) * (2+t) + (2 (1 + t p²) + u) * u^{k+1}
    -- = ((2+t)^{k+1} - u^{k+1}) * (2+t) + (2+t) * u^{k+1} = (2+t)^{k+2}!
    have hstep : ((𝟙 ⊞ (t ⊠ p2)) ⊠ ((midpointGeomSum t p2 k ⊠ (two ⊞ t)) ⊞ (two ⊠ powR u_num (k + 1))))
        ⊞ powR u_num (k + 2)
        = (((𝟙 ⊞ (t ⊠ p2)) ⊠ midpointGeomSum t p2 k) ⊞ powR u_num (k + 1)) ⊠ (two ⊞ t) := by
      rw [OCR.left_distrib (𝟙 ⊞ (t ⊠ p2))]
      have h1 : (𝟙 ⊞ (t ⊠ p2)) ⊠ (midpointGeomSum t p2 k ⊠ (two ⊞ t))
          = ((𝟙 ⊞ (t ⊠ p2)) ⊠ midpointGeomSum t p2 k) ⊠ (two ⊞ t) := by ac_rfl
      have htail : ((𝟙 ⊞ (t ⊠ p2)) ⊠ (two ⊠ powR u_num (k + 1))) ⊞ powR u_num (k + 2)
          = powR u_num (k + 1) ⊠ (two ⊞ t) := by
        show ((𝟙 ⊞ (t ⊠ p2)) ⊠ (two ⊠ powR u_num (k + 1))) ⊞ (powR u_num (k + 1) ⊠ u_num) = _
        have hm : (𝟙 ⊞ (t ⊠ p2)) ⊠ (two ⊠ powR u_num (k + 1))
            = powR u_num (k + 1) ⊠ ((𝟙 ⊞ (t ⊠ p2)) ⊠ two) := by ac_rfl
        rw [hm, ← OCR.left_distrib (powR u_num (k + 1)), hbase]
      rw [h1, OCR.add_assoc, htail, ← right_distrib_r]
    rw [hstep, ih]
    rfl

/-- Uniform midpoint-centered remainder bound: for `0 ≤ t` and `0 ≤ p² ≤ 1`,
`-(t^{N+1}) ≤ (t (1 - 2p²))^{N+1} ≤ t^{N+1}`. -/
theorem midpoint_geometric_error_bound {t p2 : R}
    (ht : 𝟘 ≼ t) (hp0 : 𝟘 ≼ p2) (hp1 : p2 ≼ 𝟙) (N : Nat) :
    let two := ofNatR (R := R) 2
    let u_num := t ⊠ (𝟙 ⊞ (⊖ (two ⊠ p2)))
    ⊖ (powR t (N + 1)) ≼ powR u_num (N + 1) ∧ powR u_num (N + 1) ≼ powR t (N + 1) := by
  intro two u_num
  have h2 : two = 𝟙 ⊞ 𝟙 := by show ((𝟘 ⊞ 𝟙) ⊞ 𝟙) = 𝟙 ⊞ 𝟙; rw [OCR.zero_add]
  -- Show -1 ≤ 1 - 2 p² ≤ 1
  have hlo : ⊖ (𝟙 : R) ≼ 𝟙 ⊞ (⊖ (two ⊠ p2)) := by
    apply le_of_sub_nonneg
    rw [neg_neg_r, OCR.add_assoc, OCR.add_comm (⊖ (two ⊠ p2)) 𝟙, ← OCR.add_assoc, ← h2]
    -- 2 - 2 p² = 2*(1 - p²) ≥ 0
    have h1mp : 𝟘 ≼ 𝟙 ⊞ (⊖ p2) := sub_nonneg_of_le hp1
    have hmul := OCR.mul_nonneg (ofNatR_nonneg 2) h1mp
    rw [OCR.left_distrib, mul_one_r, mul_neg_r] at hmul
    exact hmul
  have hhi : 𝟙 ⊞ (⊖ (two ⊠ p2)) ≼ 𝟙 := by
    apply le_of_sub_nonneg
    rw [neg_add_r, neg_neg_r, ← OCR.add_assoc, OCR.add_neg_cancel, OCR.zero_add]
    exact OCR.mul_nonneg (ofNatR_nonneg 2) hp0
  -- Multiply by t ≥ 0: -t ≤ u_num ≤ t
  have hu_lo : ⊖ t ≼ u_num := by
    have := mul_le_mul_of_nonneg_left hlo ht
    rw [mul_neg_r, mul_one_r] at this
    exact this
  have hu_hi : u_num ≼ t := by
    have := mul_le_mul_of_nonneg_left hhi ht
    rw [mul_one_r] at this
    exact this
  exact powR_abs_le hu_lo hu_hi ht (N + 1)

/-! ## 4. Nonnegative Linear-Combination Step for Dimension Transfer (`D = 5` → `D ≥ 5`) -/

/-- Finite linear combination of `(weight, value)` pairs in `R`. -/
def linComb : List (R × R) → R
  | [] => 𝟘
  | (w, v) :: rest => (w ⊠ v) ⊞ linComb rest

theorem linComb_nonneg : ∀ xs : List (R × R),
    (∀ p ∈ xs, 𝟘 ≼ p.1 ∧ 𝟘 ≼ p.2) → 𝟘 ≼ linComb xs
  | [], _ => OCR.le_refl 𝟘
  | (w, v) :: rest, h => by
    have hhd := h (w, v) (List.Mem.head _)
    have htl : ∀ p ∈ rest, 𝟘 ≼ p.1 ∧ 𝟘 ≼ p.2 := fun p hp => h p (List.Mem.tail _ hp)
    exact add_nonneg_r (OCR.mul_nonneg hhd.1 hhd.2) (linComb_nonneg rest htl)

/-- Nonnegative linear-combination step supporting Gegenbauer dimension transfer:
Given a finite decomposition `F_D = ∑ w_r F_{5,r}` with `w_r ≥ 0` and `F_{5,r} ≥ 0`, we obtain
`F_D ≥ 0`. The general-`J`, general-`D` Gegenbauer positive connection formula establishing
`h_decomp` and `w_r ≥ 0` is a classical external identity (used for `D ≥ 5` transfer in companion Part I). -/
theorem dimension_transfer_nonneg (F_D : R) (terms : List (R × R))
    (h_decomp : F_D = linComb terms)
    (h_weights : ∀ p ∈ terms, 𝟘 ≼ p.1)
    (h_D5_nonneg : ∀ p ∈ terms, 𝟘 ≼ p.2) :
    𝟘 ≼ F_D := by
  rw [h_decomp]
  exact linComb_nonneg terms (fun p hp => ⟨h_weights p hp, h_D5_nonneg p hp⟩)

/-! ## 5. Exact Univariate Integer Polynomial & Bernstein Positivity Kernel on `[0, 1]` -/

/-- Univariate polynomial with `Int` coefficients, low-degree first: `[a_0, a_1, ..., a_d]`. -/
abbrev Poly1 := List Int

def evalPoly1 (p : Poly1) (x : R) : R :=
  match p with
  | [] => 𝟘
  | c :: cs => ofIntR c ⊞ (x ⊠ evalPoly1 cs x)

theorem evalPoly1_nil (x : R) : evalPoly1 [] x = 𝟘 := rfl

theorem evalPoly1_cons (c : Int) (cs : Poly1) (x : R) :
    evalPoly1 (c :: cs) x = ofIntR c ⊞ (x ⊠ evalPoly1 cs x) := rfl

def poly1Add : Poly1 → Poly1 → Poly1
  | [], q => q
  | p, [] => p
  | a :: ps, b :: qs => (a + b) :: poly1Add ps qs

def poly1Scale (c : Int) : Poly1 → Poly1
  | [] => []
  | a :: ps => (c * a) :: poly1Scale c ps

def poly1Mul : Poly1 → Poly1 → Poly1
  | [], _ => []
  | a :: ps, q => poly1Add (poly1Scale a q) (0 :: poly1Mul ps q)

def poly1Pow (p : Poly1) : Nat → Poly1
  | 0 => [1]
  | n + 1 => poly1Mul (poly1Pow p n) p

theorem evalPoly1_add (p q : Poly1) (x : R) :
    evalPoly1 (poly1Add p q) x = evalPoly1 p x ⊞ evalPoly1 q x := by
  induction p generalizing q with
  | nil => simp [poly1Add, evalPoly1, OCR.zero_add]
  | cons a ps ih =>
    cases q with
    | nil => simp [poly1Add, evalPoly1, add_zero_r]
    | cons b qs =>
      simp only [poly1Add, evalPoly1, ofIntR_add, ih, OCR.left_distrib]
      rw [OCR.add_assoc, ← OCR.add_assoc (ofIntR b) (x ⊠ evalPoly1 ps x),
          OCR.add_comm (ofIntR b) (x ⊠ evalPoly1 ps x), OCR.add_assoc (x ⊠ evalPoly1 ps x) (ofIntR b),
          ← OCR.add_assoc]

theorem evalPoly1_scale (c : Int) (p : Poly1) (x : R) :
    evalPoly1 (poly1Scale c p) x = ofIntR c ⊠ evalPoly1 p x := by
  induction p with
  | nil => simp [poly1Scale, evalPoly1, mul_zero_r]
  | cons a ps ih =>
    simp only [poly1Scale, evalPoly1, ofIntR_mul, ih, OCR.left_distrib]
    rw [← OCR.mul_assoc (ofIntR c) x, OCR.mul_comm (ofIntR c) x, OCR.mul_assoc x (ofIntR c)]

theorem evalPoly1_mul (p q : Poly1) (x : R) :
    evalPoly1 (poly1Mul p q) x = evalPoly1 p x ⊠ evalPoly1 q x := by
  induction p with
  | nil => simp [poly1Mul, evalPoly1, zero_mul_r]
  | cons a ps ih =>
    simp only [poly1Mul, evalPoly1_add, evalPoly1_scale, evalPoly1, ofIntR_zero, OCR.zero_add, ih]
    rw [right_distrib_r, OCR.mul_assoc]

theorem evalPoly1_pow (p : Poly1) (n : Nat) (x : R) :
    evalPoly1 (poly1Pow p n) x = powR (evalPoly1 p x) n := by
  induction n with
  | zero => simp [poly1Pow, evalPoly1, ofIntR_one, mul_zero_r, add_zero_r, powR]
  | succ k ih => simp [poly1Pow, evalPoly1_mul, ih, powR]

def poly1Trim (p : Poly1) : Poly1 :=
  (p.reverse.dropWhile (· == 0)).reverse

theorem evalPoly1_append_zeros (p : Poly1) (n : Nat) (x : R) :
    evalPoly1 (p ++ List.replicate n 0) x = evalPoly1 p x := by
  induction p with
  | nil =>
    induction n with
    | zero => rfl
    | succ k ih =>
      simp only [List.nil_append] at ih ⊢
      simp only [List.replicate_succ, evalPoly1, ofIntR_zero, OCR.zero_add, ih, mul_zero_r]
  | cons a ps ih =>
    simp [evalPoly1, ih]

def poly1Eq (p q : Poly1) : Bool :=
  poly1Trim p == poly1Trim q

theorem evalPoly1_trim (p : Poly1) (x : R) : evalPoly1 (poly1Trim p) x = evalPoly1 p x := by
  have hrev : ∀ l : List Int,
      evalPoly1 l.reverse x = evalPoly1 (l.dropWhile (· == 0)).reverse x := by
    intro l
    induction l with
    | nil => rfl
    | cons a ls ih =>
      by_cases ha : a == 0
      · have ha0 : a = 0 := beq_iff_eq.mp ha
        subst ha0
        simp only [List.dropWhile, beq_self_eq_true]
        rw [List.reverse_cons, ← List.replicate_one]
        rw [evalPoly1_append_zeros, ih]
      · simp [List.dropWhile, ha]
  have h := hrev p.reverse
  rw [List.reverse_reverse] at h
  exact h.symm

theorem evalPoly1_of_poly1Eq {p q : Poly1} (h : poly1Eq p q = true) (x : R) :
    evalPoly1 p x = evalPoly1 q x := by
  have h1 : poly1Trim p = poly1Trim q := beq_iff_eq.mp h
  rw [← evalPoly1_trim p x, h1, evalPoly1_trim q x]

/-- Expand a Bernstein representation `[(c_i, i, d - i)]` on `[0, 1]`, i.e., `∑ c_i t^i (1 - t)^{d-i}`,
into a standard monomial `Poly1`. -/
def bernsteinToPoly (terms : List (Int × Nat × Nat)) : Poly1 :=
  terms.foldl (fun acc (c, a, b) =>
    poly1Add acc (poly1Scale c (poly1Mul (poly1Pow [0, 1] a) (poly1Pow [1, -1] b)))) []

theorem evalPoly1_bernstein_nonneg (terms : List (Int × Nat × Nat))
    (hc : ∀ item ∈ terms, 0 ≤ item.1)
    {t : R} (ht0 : 𝟘 ≼ t) (ht1 : t ≼ 𝟙) :
    𝟘 ≼ evalPoly1 (bernsteinToPoly terms) t := by
  have h1mt : 𝟘 ≼ evalPoly1 [1, -1] t := by
    simp only [evalPoly1, ofIntR_one, ofIntR_neg, mul_zero_r, add_zero_r, mul_neg_r, mul_one_r]
    exact sub_nonneg_of_le ht1
  have ht_eval : evalPoly1 [0, 1] t = t := by
    simp [evalPoly1, ofIntR_zero, ofIntR_one, mul_zero_r, add_zero_r, mul_one_r, OCR.zero_add]
  have hfold : ∀ (ts : List (Int × Nat × Nat)) (acc : Poly1),
      (𝟘 ≼ evalPoly1 acc t) →
      (∀ item ∈ ts, 0 ≤ item.1) →
      𝟘 ≼ evalPoly1 (ts.foldl (fun a (c, i, j) =>
        poly1Add a (poly1Scale c (poly1Mul (poly1Pow [0, 1] i) (poly1Pow [1, -1] j)))) acc) t := by
    intro ts
    induction ts with
    | nil => intro acc hacc _; exact hacc
    | cons hd tl ih =>
      intro acc hacc hall
      obtain ⟨c, i, j⟩ := hd
      have hhd : 0 ≤ c := hall (c, i, j) (List.Mem.head _)
      have htl : ∀ item ∈ tl, 0 ≤ item.1 := fun x hx => hall x (List.Mem.tail _ hx)
      apply ih _ _ htl
      rw [evalPoly1_add, evalPoly1_scale, evalPoly1_mul, evalPoly1_pow, evalPoly1_pow, ht_eval]
      exact add_nonneg_r hacc
        (OCR.mul_nonneg (ofIntR_nonneg hhd) (OCR.mul_nonneg (powR_nonneg ht0 i) (powR_nonneg h1mt j)))
  exact hfold terms [] (OCR.le_refl 𝟘) hc

/-- Purely decidable check that `d_scale * P(t) = ∑ c_i t^i (1-t)^j` with `d_scale > 0` and all `c_i ≥ 0`. -/
def checkBernstein01 (p : Poly1) (dScale : Nat) (terms : List (Int × Nat × Nat)) : Bool :=
  (0 < dScale) &&
  terms.all (fun item => decide (0 ≤ item.1)) &&
  poly1Eq (poly1Scale (Int.ofNat dScale) p) (bernsteinToPoly terms)

/-- Soundness of `checkBernstein01`: if the decidable integer checker accepts, then
`0 ≤ evalPoly1 p t` for EVERY `t ∈ [0, 1]` (i.e., ALL masses `m² ≥ M²`, ZERO discretization gap!). -/
theorem checkBernstein01_sound (p : Poly1) (dScale : Nat) (terms : List (Int × Nat × Nat))
    (hok : checkBernstein01 p dScale terms = true)
    {t : R} (ht0 : 𝟘 ≼ t) (ht1 : t ≼ 𝟙) :
    𝟘 ≼ evalPoly1 p t := by
  simp only [checkBernstein01, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨hdpos, hterms⟩, heq⟩ := hok
  have h1 := evalPoly1_of_poly1Eq (R := R) heq t
  rw [evalPoly1_scale, ofIntR_ofNat] at h1
  have h2 : 𝟘 ≼ evalPoly1 (bernsteinToPoly terms) t :=
    evalPoly1_bernstein_nonneg terms hterms ht0 ht1
  rw [← h1] at h2
  exact nonneg_of_nat_pos_mul hdpos h2

/-! ## 6. Positive UV Spectral Functional & Universal Smeared Swampland Theorem -/

/-- Abstract positive UV spectral measure `Λ` over even spins `J = 2n` and masses `t = M²/m² ∈ [0, 1]`
(with `0` representing the `m → ∞` scaling limit), abstracting the positive UV spectral measure formalism of CHMRSD (arXiv:2102.08951) Sec. 2.
Zero custom axioms: any theorem parameterized by `SmearedSpectralModel R` holds simultaneously for
every positive Borel spectral measure on `2ℕ × [M², ∞)`, every discrete tower, and every finite spectrum. -/
structure SmearedSpectralModel (R : Type) [OrderedCommRing R] where
  /-- Massless graviton coupling `8π G / M²`. -/
  gravG : R
  /-- Leading four-derivative Wilson coefficient `g₂`. -/
  g2 : R
  /-- Six-derivative Wilson coefficient `g₃`. -/
  g3 : R
  /-- Exact smeared UV functional evaluated at `(J = 2n, t = M²/m² ∈ [0, 1])` for a test function `f`. -/
  evalUV : (Nat → R → R) → R
  /-- Monotonicity/positivity of the UV spectral average on `[0, 1]`. -/
  nonneg_of_pointwise :
    ∀ F : Nat → R → R,
      (∀ n : Nat, ∀ t : R, OrderedCommRing.le OrderedCommRing.zero t →
        OrderedCommRing.le t OrderedCommRing.one → OrderedCommRing.le OrderedCommRing.zero (F n t)) →
      OrderedCommRing.le OrderedCommRing.zero (evalUV F)

/-- Universal Smeared Gravitational Swampland Bound Theorem:
If the smeared dispersive sum rule equates the EFT combination
`c_grav * gravG + c_2 * g₂ + c_3 * g₃` to `M.evalUV F`, and `F(n, t) ≥ 0` for ALL spins `J = 2n`
and ALL masses `t = M²/m² ∈ [0, 1]`, then `0 ≤ c_grav * gravG + c_2 * g₂ + c_3 * g₃`. -/
theorem smeared_swampland_bound (M : SmearedSpectralModel R)
    (c_grav c_2 c_3 : R) (F : Nat → R → R)
    (h_sum_rule : (c_grav ⊠ M.gravG) ⊞ (c_2 ⊠ M.g2) ⊞ (c_3 ⊠ M.g3) = M.evalUV F)
    (h_pos : ∀ n : Nat, ∀ t : R, 𝟘 ≼ t → t ≼ 𝟙 → 𝟘 ≼ F n t) :
    𝟘 ≼ (c_grav ⊠ M.gravG) ⊞ (c_2 ⊠ M.g2) ⊞ (c_3 ⊠ M.g3) := by
  rw [h_sum_rule]
  exact M.nonneg_of_pointwise F h_pos

end RingProps

/-! ## 7. Concrete Verified `OrderedCommRing Int` Instance -/

instance instOrderedCommRingInt : OrderedCommRing Int where
  zero := 0
  one := 1
  add := Int.add
  neg := Int.neg
  mul := Int.mul
  le := Int.le
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_neg_cancel := Int.add_right_neg
  mul_assoc := Int.mul_assoc
  mul_comm := Int.mul_comm
  one_mul := Int.one_mul
  left_distrib := Int.mul_add
  le_refl := Int.le_refl
  le_trans := Int.le_trans
  add_le_add_left := fun h c => Int.add_le_add_left h c
  mul_nonneg := Int.mul_nonneg
  zero_le_one := Int.le_of_lt (by decide)
  sq_nonneg := fun a => by
    cases Int.le_total 0 a with
    | inl h => exact Int.mul_nonneg h h
    | inr h =>
      have h' : 0 ≤ -a := by omega
      have hsq : 0 ≤ (-a) * (-a) := Int.mul_nonneg h' h'
      have heq : (-a) * (-a) = a * a := Int.neg_mul_neg a a
      rw [heq] at hsq
      exact hsq
  cancel_nat_pos := by
    intro n a hn h
    have hrec : ∀ k : Nat, Nat.rec (0 : Int) (fun _ acc => Int.add acc a) k = (k : Int) * a := by
      intro k
      induction k with
      | zero => show (0 : Int) = (0 : Int) * a; simp
      | succ m ih =>
        show Int.add (Nat.rec (0 : Int) (fun _ acc => Int.add acc a) m) a = ((m + 1 : Nat) : Int) * a
        rw [ih]
        have h1 : ((m + 1 : Nat) : Int) = (m : Int) + 1 := by omega
        rw [h1, Int.add_mul, Int.one_mul]
        rfl
    have hmul_nonneg : 0 ≤ (n : Int) * a := by
      have h' : (0 : Int) ≤ Nat.rec (0 : Int) (fun _ acc => Int.add acc a) n := h
      rw [hrec] at h'
      exact h'
    cases Int.le_total 0 a with
    | inl ha => exact ha
    | inr ha =>
      by_cases ha0 : a = 0
      · subst ha0; exact Int.le_refl 0
      · have hneg : a ≤ -1 := by omega
        have hn1 : (1 : Int) ≤ (n : Int) := by omega
        have h1 : (n : Int) * a ≤ (n : Int) * (-1) := Int.mul_le_mul_of_nonneg_left hneg (by omega)
        have h2 : (n : Int) * (-1) = -(n : Int) := by omega
        omega

end EftGrav4DStripped1Loop
