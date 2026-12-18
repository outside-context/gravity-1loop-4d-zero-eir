import EftGrav4DStripped1Loop.Kernel

/-!
# EftGrav4DStripped1Loop.AlgebraicTools — Zero-Dependency Algebraic Pell Envelope, Finite Leibniz Bound, and Fast 1D/2D Scaled Bernstein Kernels

Extends `EftGrav4DStripped1Loop.Kernel` in zero-dependency Lean `v4.36.0` (`0 sorry`, `0 native_decide`, strictly
standard axioms `[propext, Classical.choice, Quot.sound]`):
1. **Exact Chebyshev–Pell Identity (`chebyshev_pell_identity`, `chebyshev_pell_sq_bound`):**
   Proves `T_n(x)² + (1 - x²) * U_{n-1}(x)² = 1` and `(1 - x²) * U_{n-1}(x)² ≤ 1` for EVERY
   `n : Nat` and EVERY `x` in ANY `OrderedCommRing R` — giving the uniform Pell envelope
   `|P_J^{(5)}(1 - 2z)| ≤ 1 / (2 (J+1) √(z(1-z)))` with ZERO trigonometry!
2. **Exact Finite Alternating Series (Leibniz) Bound (`altSum_nonneg_and_le`):**
   For any nonnegative decreasing sequence `a_0 ≥ a_1 ≥ … ≥ a_m ≥ 0` in ANY `OrderedCommRing R`,
   `0 ≤ ∑_{k=0}^m (-1)^k a_k ≤ a_0`, giving the exact Region III hypergeometric tail bound.
3. **Fast Pure-Integer 1D Scaled Bernstein Soundness (`checkScaledBernstein1D_sound`):**
   Uses Pascal row accumulation + degree elevation (pure integer additions, zero polynomial
   multiplication!) and proves `∀ u ∈ [0, 1], 0 ≤ evalPoly1 a u` over ANY `OrderedCommRing R`.
4. **Fast Separable 2D Scaled Bernstein Soundness (`checkScaledBernstein2D_sound`):**
   Certifies `∀ u, v ∈ [0, 1], 0 ≤ evalPoly2 A u v` over ANY `OrderedCommRing R` by separable
   integer Pascal transforms along `v` and `u`.
5. **Proof-Free Exact Rational Arithmetic (`Q`):**
   Fast kernel-reducible rational arithmetic for Region II rational box sums and Global PD checks.
-/

namespace EftGrav4DStripped1Loop

/-! ## 1. Pure-Integer List Helpers for Scaled Bernstein (Fast Kernel Reduction) -/

def zipAddInt : List Int → List Int → List Int
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: zipAddInt xs ys

def scaleIntList (c : Int) : List Int → List Int
  | [] => []
  | x :: xs => (c * x) :: scaleIntList c xs

/-- Pascal's triangle row `n` of length `n + 1`: `[C(n, 0), C(n, 1), ..., C(n, n)]`. -/
def pascalRow : Nat → List Int
  | 0 => [1]
  | n + 1 =>
    let r := pascalRow n
    zipAddInt (r ++ [0]) (0 :: r)

/-- One-step scaled Bernstein degree elevation: maps length `d + 1` to length `d + 2`
while preserving `∑ γ_i u^i (1 - u)^{d - i}` identically! -/
def elevate1D (bs : List Int) : List Int :=
  zipAddInt (bs ++ [0]) (0 :: bs)

def elevate1DN : Nat → List Int → List Int
  | 0, bs => bs
  | k + 1, bs => elevate1DN k (elevate1D bs)

/-- Convert a univariate monomial polynomial `p = [a_0, ..., a_d]` (length `d + 1`) directly
to its exact integer scaled Bernstein list `[γ_0, ..., γ_d]` of length `max 1 p.length`! -/
def toScaledBernstein1D : List Int → List Int
  | [] => [0]
  | [c] => [c]
  | c :: cs =>
    let bs := toScaledBernstein1D cs
    zipAddInt (scaleIntList c (pascalRow cs.length)) (0 :: bs)

theorem zipAddInt_length : ∀ (xs ys : List Int),
    xs.length = ys.length → (zipAddInt xs ys).length = xs.length
  | [], [], _ => rfl
  | _ :: xs, _ :: ys, h => by
    simp only [zipAddInt, List.length_cons] at h ⊢
    exact congrArg (· + 1) (zipAddInt_length xs ys (by omega))

theorem scaleIntList_length (c : Int) : ∀ xs : List Int, (scaleIntList c xs).length = xs.length
  | [] => rfl
  | _ :: xs => by simp [scaleIntList, scaleIntList_length c xs]

theorem pascalRow_length : ∀ n : Nat, (pascalRow n).length = n + 1
  | 0 => rfl
  | n + 1 => by
    simp only [pascalRow]
    have hlen : (pascalRow n ++ [0]).length = (0 :: pascalRow n).length := by
      simp [pascalRow_length n]
    rw [zipAddInt_length _ _ hlen]
    simp [pascalRow_length n]

theorem elevate1D_length (bs : List Int) : (elevate1D bs).length = bs.length + 1 := by
  unfold elevate1D
  have hlen : (bs ++ [0]).length = (0 :: bs).length := by simp
  rw [zipAddInt_length _ _ hlen]
  simp

theorem elevate1DN_length : ∀ (k : Nat) (bs : List Int), (elevate1DN k bs).length = bs.length + k
  | 0, bs => rfl
  | k + 1, bs => by
    simp only [elevate1DN, elevate1DN_length k, elevate1D_length]
    omega

theorem toScaledBernstein1D_length : ∀ p : List Int,
    (toScaledBernstein1D p).length = max 1 p.length
  | [] => rfl
  | [_] => rfl
  | c :: d :: ds => by
    simp only [toScaledBernstein1D]
    have ih := toScaledBernstein1D_length (d :: ds)
    have hcs : (d :: ds).length ≥ 1 := by simp
    have hmax : max 1 (d :: ds).length = (d :: ds).length := by omega
    rw [hmax] at ih
    have hlen : (scaleIntList c (pascalRow (d :: ds).length)).length = (0 :: toScaledBernstein1D (d :: ds)).length := by
      simp only [scaleIntList_length, pascalRow_length, List.length_cons, ih]
    rw [zipAddInt_length _ _ hlen, scaleIntList_length, pascalRow_length]
    simp only [List.length_cons]
    omega

/-- Decidable 1D scaled Bernstein positivity checker with `extra` degree-elevation steps. -/
def checkScaledBernstein1D (p : List Int) (extra : Nat := 0) : Bool :=
  (elevate1DN extra (toScaledBernstein1D p)).all (fun g => decide (0 ≤ g))

/-! ## 2. Exact Chebyshev–Pell Identity, Finite Leibniz Bound, and 1D/2D Scaled Bernstein Soundness -/

section AlgebraicToolsSec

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

/-- First-order Chebyshev step generating `(T_n(x), U_{n-1}(x))`. -/
def chebyshevPair (x : R) : Nat → R × R
  | 0 => (𝟙, 𝟘)
  | n + 1 =>
    let (tn, um) := chebyshevPair x n
    let one_m_x2 := 𝟙 ⊞ (⊖ (x ⊠ x))
    ((x ⊠ tn) ⊞ (⊖ (one_m_x2 ⊠ um)), tn ⊞ (x ⊠ um))

def chebyshevT (n : Nat) (x : R) : R := (chebyshevPair x n).1
def chebyshevU_pred (n : Nat) (x : R) : R := (chebyshevPair x n).2

theorem chebyshevT_recurrence (n : Nat) (x : R) :
    chebyshevT (n + 2) x = (ofNatR (R := R) 2 ⊠ x ⊠ chebyshevT (n + 1) x) ⊞ (⊖ (chebyshevT n x)) := by
  have h2 : ofNatR (R := R) 2 = 𝟙 ⊞ 𝟙 := by show ((𝟘 ⊞ 𝟙) ⊞ 𝟙) = 𝟙 ⊞ 𝟙; rw [OCR.zero_add]
  unfold chebyshevT
  simp only [chebyshevPair]
  -- Abstract (tn, um, omx) via helper lemma so `rw` doesn't unfold `let`!
  have hcore : ∀ (tn um omx : R), omx = 𝟙 ⊞ (⊖ (x ⊠ x)) →
      (x ⊠ ((x ⊠ tn) ⊞ (⊖ (omx ⊠ um)))) ⊞ (⊖ (omx ⊠ (tn ⊞ (x ⊠ um))))
      = (ofNatR (R := R) 2 ⊠ x ⊠ ((x ⊠ tn) ⊞ (⊖ (omx ⊠ um)))) ⊞ (⊖ tn) := by
    intro tn um omx homx
    rw [OCR.left_distrib x, mul_neg_r, OCR.left_distrib omx, neg_add_r,
        h2, right_distrib_r, OCR.one_mul, right_distrib_r, OCR.left_distrib x, mul_neg_r]
    have homx_tn : ⊖ (omx ⊠ tn) = (⊖ tn) ⊞ ((x ⊠ x) ⊠ tn) := by
      rw [homx, right_distrib_r, OCR.one_mul, neg_mul_r, neg_add_r, neg_neg_r]
    have hxx : x ⊠ (x ⊠ tn) = (x ⊠ x) ⊠ tn := by ac_rfl
    have hxu : x ⊠ (omx ⊠ um) = omx ⊠ (x ⊠ um) := by ac_rfl
    rw [homx_tn, hxx, hxu]
    ac_rfl
  exact hcore (chebyshevPair x n).1 (chebyshevPair x n).2 (𝟙 ⊞ (⊖ (x ⊠ x))) rfl

theorem chebyshevU_recurrence (n : Nat) (x : R) :
    chebyshevU_pred (n + 2) x =
      (ofNatR (R := R) 2 ⊠ x ⊠ chebyshevU_pred (n + 1) x) ⊞ (⊖ (chebyshevU_pred n x)) := by
  have h2 : ofNatR (R := R) 2 = 𝟙 ⊞ 𝟙 := by show ((𝟘 ⊞ 𝟙) ⊞ 𝟙) = 𝟙 ⊞ 𝟙; rw [OCR.zero_add]
  unfold chebyshevU_pred
  simp only [chebyshevPair]
  let tn := (chebyshevPair x n).1
  let um := (chebyshevPair x n).2
  change ((x ⊠ tn) ⊞ (⊖ ((𝟙 ⊞ (⊖ (x ⊠ x))) ⊠ um))) ⊞ (x ⊠ (tn ⊞ (x ⊠ um)))
      = (ofNatR (R := R) 2 ⊠ x ⊠ (tn ⊞ (x ⊠ um))) ⊞ (⊖ um)
  rw [right_distrib_r, OCR.one_mul, neg_mul_r, neg_add_r, neg_neg_r,
      OCR.left_distrib x, h2, right_distrib_r, OCR.one_mul, right_distrib_r, OCR.left_distrib x]
  have hxx : x ⊠ (x ⊠ um) = (x ⊠ x) ⊠ um := by ac_rfl
  rw [hxx]
  ac_rfl

/-- **EXACT ALGEBRAIC PELL IDENTITY (ZERO TRIGONOMETRY, ZERO AXIOMS):**
For EVERY `n : Nat` and EVERY `x` in ANY `OrderedCommRing R`:
  `T_n(x)² + (1 - x²) * U_{n-1}(x)² = 1`. -/
theorem chebyshev_pell_identity (n : Nat) (x : R) :
    let tn := chebyshevT n x
    let um := chebyshevU_pred n x
    (tn ⊠ tn) ⊞ ((𝟙 ⊞ (⊖ (x ⊠ x))) ⊠ (um ⊠ um)) = 𝟙 := by
  induction n with
  | zero =>
    simp only [chebyshevT, chebyshevU_pred, chebyshevPair, OCR.one_mul, mul_zero_r, add_zero_r]
  | succ k ih =>
    simp only [chebyshevT, chebyshevU_pred, chebyshevPair] at ih ⊢
    have hstep : ∀ (tn um q : R), (x ⊠ x) ⊞ q = 𝟙 →
        (((x ⊠ tn) ⊞ (⊖ (q ⊠ um))) ⊠ ((x ⊠ tn) ⊞ (⊖ (q ⊠ um))))
        ⊞ (q ⊠ ((tn ⊞ (x ⊠ um)) ⊠ (tn ⊞ (x ⊠ um))))
        = (tn ⊠ tn) ⊞ (q ⊠ (um ⊠ um)) := by
      intro tn um q hxq
      have h1 : ((x ⊠ tn) ⊞ (⊖ (q ⊠ um))) ⊠ ((x ⊠ tn) ⊞ (⊖ (q ⊠ um)))
          = ((x ⊠ x) ⊠ (tn ⊠ tn)) ⊞ (q ⊠ q ⊠ (um ⊠ um))
            ⊞ (⊖ (x ⊠ q ⊠ tn ⊠ um)) ⊞ (⊖ (x ⊠ q ⊠ tn ⊠ um)) := by
        rw [right_distrib_r, OCR.left_distrib, OCR.left_distrib, neg_mul_r, neg_mul_r,
            mul_neg_r, mul_neg_r, neg_neg_r]
        have ha : (x ⊠ tn) ⊠ (x ⊠ tn) = (x ⊠ x) ⊠ (tn ⊠ tn) := by ac_rfl
        have hb : (x ⊠ tn) ⊠ (q ⊠ um) = x ⊠ q ⊠ tn ⊠ um := by ac_rfl
        have hc : (q ⊠ um) ⊠ (x ⊠ tn) = x ⊠ q ⊠ tn ⊠ um := by ac_rfl
        have hd : (q ⊠ um) ⊠ (q ⊠ um) = q ⊠ q ⊠ (um ⊠ um) := by ac_rfl
        rw [ha, hb, hc, hd]; ac_rfl
      have h2 : q ⊠ ((tn ⊞ (x ⊠ um)) ⊠ (tn ⊞ (x ⊠ um)))
          = (q ⊠ (tn ⊠ tn)) ⊞ (q ⊠ (x ⊠ x) ⊠ (um ⊠ um))
            ⊞ (x ⊠ q ⊠ tn ⊠ um) ⊞ (x ⊠ q ⊠ tn ⊠ um) := by
        rw [right_distrib_r, OCR.left_distrib tn, OCR.left_distrib (x ⊠ um), OCR.left_distrib q,
            OCR.left_distrib q, OCR.left_distrib q]
        have ha : q ⊠ (tn ⊠ (x ⊠ um)) = x ⊠ q ⊠ tn ⊠ um := by ac_rfl
        have hb : q ⊠ ((x ⊠ um) ⊠ tn) = x ⊠ q ⊠ tn ⊠ um := by ac_rfl
        have hc : q ⊠ ((x ⊠ um) ⊠ (x ⊠ um)) = q ⊠ (x ⊠ x) ⊠ (um ⊠ um) := by ac_rfl
        rw [ha, hb, hc]; ac_rfl
      rw [h1, h2]
      let cross := x ⊠ q ⊠ tn ⊠ um
      have hreg :
          ((((x ⊠ x) ⊠ (tn ⊠ tn)) ⊞ (q ⊠ q ⊠ (um ⊠ um)) ⊞ (⊖ cross) ⊞ (⊖ cross))
            ⊞ ((q ⊠ (tn ⊠ tn)) ⊞ (q ⊠ (x ⊠ x) ⊠ (um ⊠ um)) ⊞ cross ⊞ cross))
          = ((((x ⊠ x) ⊠ (tn ⊠ tn)) ⊞ (q ⊠ (tn ⊠ tn)))
              ⊞ ((q ⊠ (x ⊠ x) ⊠ (um ⊠ um)) ⊞ (q ⊠ q ⊠ (um ⊠ um))))
            ⊞ ((cross ⊞ (⊖ cross)) ⊞ (cross ⊞ (⊖ cross))) := by ac_rfl
      rw [hreg, OCR.add_neg_cancel, OCR.zero_add, add_zero_r]
      have ht_fac : ((x ⊠ x) ⊠ (tn ⊠ tn)) ⊞ (q ⊠ (tn ⊠ tn)) = ((x ⊠ x) ⊞ q) ⊠ (tn ⊠ tn) := by
        rw [right_distrib_r]
      have hu_fac : (q ⊠ (x ⊠ x) ⊠ (um ⊠ um)) ⊞ (q ⊠ q ⊠ (um ⊠ um))
          = (q ⊠ ((x ⊠ x) ⊞ q)) ⊠ (um ⊠ um) := by
        rw [OCR.left_distrib q, right_distrib_r]
      rw [ht_fac, hu_fac, hxq, OCR.one_mul, mul_one_r]
    have hxq : (x ⊠ x) ⊞ (𝟙 ⊞ (⊖ (x ⊠ x))) = 𝟙 := by
      have hr : (x ⊠ x) ⊞ (𝟙 ⊞ (⊖ (x ⊠ x))) = 𝟙 ⊞ ((x ⊠ x) ⊞ (⊖ (x ⊠ x))) := by ac_rfl
      rw [hr, OCR.add_neg_cancel, add_zero_r]
    rw [hstep (chebyshevPair x k).1 (chebyshevPair x k).2 (𝟙 ⊞ (⊖ (x ⊠ x))) hxq]
    exact ih

/-- **UNIFORM PELL ENVELOPE BOUND:** `(1 - x²) * U_{n-1}(x)² ≤ 1` for EVERY `n : Nat` and `x : R`. -/
theorem chebyshev_pell_sq_bound (n : Nat) (x : R) :
    (𝟙 ⊞ (⊖ (x ⊠ x))) ⊠ (chebyshevU_pred n x ⊠ chebyshevU_pred n x) ≼ 𝟙 := by
  have hid : (chebyshevT n x ⊠ chebyshevT n x) ⊞ ((𝟙 ⊞ (⊖ (x ⊠ x))) ⊠ (chebyshevU_pred n x ⊠ chebyshevU_pred n x)) = 𝟙 :=
    chebyshev_pell_identity (R := R) n x
  have hsq : 𝟘 ≼ chebyshevT n x ⊠ chebyshevT n x := OCR.sq_nonneg _
  have hle := OCR.add_le_add_left hsq ((𝟙 ⊞ (⊖ (x ⊠ x))) ⊠ (chebyshevU_pred n x ⊠ chebyshevU_pred n x))
  rw [add_zero_r] at hle
  have hcomm : ((𝟙 ⊞ (⊖ (x ⊠ x))) ⊠ (chebyshevU_pred n x ⊠ chebyshevU_pred n x)) ⊞ (chebyshevT n x ⊠ chebyshevT n x)
      = 𝟙 := by rw [OCR.add_comm]; exact hid
  rw [hcomm] at hle
  exact hle

/-- **FINITE ALTERNATING SERIES (LEIBNIZ) BOUNDS (ZERO CALCULUS):** -/
def altSum : List R → R
  | [] => 𝟘
  | a :: rest => a ⊞ (⊖ (altSum rest))

def IsDecreasingNonneg : List R → Prop
  | [] => True
  | [a] => 𝟘 ≼ a
  | a :: b :: rest => (b ≼ a) ∧ IsDecreasingNonneg (b :: rest)

theorem altSum_nonneg_and_le : ∀ xs : List R,
    IsDecreasingNonneg xs →
    (𝟘 ≼ altSum xs) ∧ (match xs with | [] => True | a :: _ => altSum xs ≼ a)
  | [], _ => ⟨OCR.le_refl 𝟘, trivial⟩
  | [a], ha => by
    simp only [altSum, neg_zero_r, add_zero_r]
    exact ⟨ha, OCR.le_refl a⟩
  | a :: b :: rest, ⟨hba, hrest⟩ => by
    have ⟨hpos_b, hle_b⟩ := altSum_nonneg_and_le (b :: rest) hrest
    simp only [altSum]
    constructor
    · exact sub_nonneg_of_le (OCR.le_trans hle_b hba)
    · apply le_of_sub_nonneg
      rw [neg_add_r, neg_neg_r]
      change 𝟘 ≼ a ⊞ ((⊖ a) ⊞ altSum (b :: rest))
      rw [← OCR.add_assoc, OCR.add_neg_cancel, OCR.zero_add]
      exact hpos_b

/-! ### Soundness of Pure-Integer 1D Scaled Bernstein -/

/-- Recursive evaluation of scaled Bernstein list `bs` of degree `d` (indexed from `idx`):
`∑_{j=0}^{bs.length - 1} bs_j * u^{idx + j} * (1 - u)^{d - (idx + j)}`. -/
def evalSBGo (u : R) (d idx : Nat) : List Int → R
  | [] => 𝟘
  | g :: gs => (ofIntR g ⊠ (powR u idx ⊠ powR (𝟙 ⊞ (⊖ u)) (d - idx))) ⊞ evalSBGo u d (idx + 1) gs

def evalSB (bs : List Int) (u : R) : R :=
  evalSBGo u (bs.length - 1) 0 bs

theorem evalSBGo_nonneg (u : R) (d idx : Nat) (hu0 : 𝟘 ≼ u) (hu1 : u ≼ 𝟙) :
    ∀ gs : List Int, (∀ g ∈ gs, 0 ≤ g) → 𝟘 ≼ evalSBGo u d idx gs
  | [], _ => OCR.le_refl 𝟘
  | g :: gs, hg => by
    simp only [evalSBGo]
    have hhd : 0 ≤ g := hg g (List.Mem.head _)
    have htl : ∀ x ∈ gs, 0 ≤ x := fun x hx => hg x (List.Mem.tail _ hx)
    have h1mu : 𝟘 ≼ 𝟙 ⊞ (⊖ u) := sub_nonneg_of_le hu1
    exact add_nonneg_r
      (OCR.mul_nonneg (ofIntR_nonneg hhd) (OCR.mul_nonneg (powR_nonneg hu0 idx) (powR_nonneg h1mu (d - idx))))
      (evalSBGo_nonneg u d (idx + 1) hu0 hu1 gs htl)

theorem evalSBGo_zipAdd (u : R) (d idx : Nat) :
    ∀ (xs ys : List Int), xs.length = ys.length →
    evalSBGo u d idx (zipAddInt xs ys) = evalSBGo u d idx xs ⊞ evalSBGo u d idx ys
  | [], [], _ => (OCR.zero_add 𝟘).symm
  | x :: xs, y :: ys, h => by
    simp only [zipAddInt, evalSBGo, ofIntR_add, right_distrib_r]
    rw [evalSBGo_zipAdd u d (idx + 1) xs ys (by simp at h; omega)]
    ac_rfl

theorem evalSBGo_scale (c : Int) (u : R) (d idx : Nat) :
    ∀ xs : List Int, evalSBGo u d idx (scaleIntList c xs) = ofIntR c ⊠ evalSBGo u d idx xs
  | [] => (mul_zero_r _).symm
  | x :: xs => by
    simp only [scaleIntList, evalSBGo, ofIntR_mul, OCR.left_distrib]
    rw [evalSBGo_scale c u d (idx + 1) xs]
    have hm : (ofIntR c ⊠ ofIntR x) ⊠ (powR u idx ⊠ powR (𝟙 ⊞ (⊖ u)) (d - idx))
        = ofIntR c ⊠ (ofIntR x ⊠ (powR u idx ⊠ powR (𝟙 ⊞ (⊖ u)) (d - idx))) := by ac_rfl
    rw [hm]

theorem evalSBGo_cons_zero (u : R) (d idx : Nat) :
    ∀ xs : List Int,
    evalSBGo u (d + 1) idx (0 :: xs) = u ⊠ evalSBGo u d idx xs := by
  have hshift : ∀ (k : Nat) (ys : List Int),
      evalSBGo u (d + 1) (k + 1) ys = u ⊠ evalSBGo u d k ys := by
    intro k ys
    induction ys generalizing k with
    | nil => exact (mul_zero_r u).symm
    | cons y ys ih =>
      simp only [evalSBGo, OCR.left_distrib]
      have hsub : d + 1 - (k + 1) = d - k := by omega
      rw [hsub, ih (k + 1)]
      have hm : ofIntR y ⊠ (powR u (k + 1) ⊠ powR (𝟙 ⊞ (⊖ u)) (d - k))
          = u ⊠ (ofIntR y ⊠ (powR u k ⊠ powR (𝟙 ⊞ (⊖ u)) (d - k))) := by
        simp only [powR]; ac_rfl
      rw [hm]
  intro xs
  simp only [evalSBGo, ofIntR_zero, zero_mul_r, OCR.zero_add]
  exact hshift idx xs

theorem evalSBGo_append_zero (u : R) (d idx : Nat) :
    ∀ xs : List Int, idx + xs.length ≤ d + 1 →
    evalSBGo u (d + 1) idx (xs ++ [0]) = (𝟙 ⊞ (⊖ u)) ⊠ evalSBGo u d idx xs
  | [], _ => by
    simp only [List.nil_append, evalSBGo, ofIntR_zero, zero_mul_r, add_zero_r, mul_zero_r]
  | x :: xs, h => by
    simp only [List.cons_append, evalSBGo, OCR.left_distrib]
    have hsub : d + 1 - idx = (d - idx) + 1 := by simp at h; omega
    rw [hsub, evalSBGo_append_zero u d (idx + 1) xs (by simp at h; omega)]
    have hm : ofIntR x ⊠ (powR u idx ⊠ powR (𝟙 ⊞ (⊖ u)) ((d - idx) + 1))
        = (𝟙 ⊞ (⊖ u)) ⊠ (ofIntR x ⊠ (powR u idx ⊠ powR (𝟙 ⊞ (⊖ u)) (d - idx))) := by
      simp only [powR]; ac_rfl
    rw [hm]

theorem evalSB_elevate1D (bs : List Int) (hne : bs ≠ []) (u : R) :
    evalSB (elevate1D bs) u = evalSB bs u := by
  unfold evalSB elevate1D
  have hlen_eq : (bs ++ [0]).length = (0 :: bs).length := by simp
  rw [zipAddInt_length _ _ hlen_eq]
  have hpos : 1 ≤ bs.length := by cases bs with | nil => contradiction | cons _ _ => simp
  have hdeg : (bs ++ [0]).length - 1 = (bs.length - 1) + 1 := by simp; omega
  rw [hdeg, evalSBGo_zipAdd u _ 0 _ _ hlen_eq,
      evalSBGo_append_zero u (bs.length - 1) 0 bs (by omega),
      evalSBGo_cons_zero u (bs.length - 1) 0 bs, ← right_distrib_r]
  have hsum : (𝟙 ⊞ (⊖ u)) ⊞ u = 𝟙 := by
    rw [OCR.add_assoc, neg_add_cancel_r, add_zero_r]
  rw [hsum, OCR.one_mul]

theorem evalSB_elevate1DN (k : Nat) (bs : List Int) (hne : bs ≠ []) (u : R) :
    evalSB (elevate1DN k bs) u = evalSB bs u := by
  induction k generalizing bs with
  | zero => rfl
  | succ m ih =>
    simp only [elevate1DN]
    have hne' : elevate1D bs ≠ [] := by
      intro h; have := elevate1D_length bs; rw [h] at this; simp at this
    rw [ih (elevate1D bs) hne', evalSB_elevate1D bs hne u]

theorem evalSB_pascalRow (n : Nat) (u : R) : evalSB (pascalRow n) u = 𝟙 := by
  induction n with
  | zero =>
    simp only [pascalRow, evalSB, evalSBGo, List.length_singleton, Nat.sub_self,
      ofIntR_one, powR, OCR.one_mul, add_zero_r]
  | succ m ih =>
    have hne : pascalRow m ≠ [] := by
      intro h; have := pascalRow_length m; rw [h] at this; simp at this
    show evalSB (elevate1D (pascalRow m)) u = 𝟙
    rw [evalSB_elevate1D (pascalRow m) hne u, ih]

theorem evalSB_toScaledBernstein1D (p : List Int) (u : R) :
    evalSB (toScaledBernstein1D p) u = evalPoly1 p u := by
  induction p with
  | nil =>
    simp [toScaledBernstein1D, evalSB, evalSBGo, evalPoly1, ofIntR_zero, zero_mul_r, add_zero_r]
  | cons c cs ih =>
    cases cs with
    | nil =>
      simp [toScaledBernstein1D, evalSB, evalSBGo, evalPoly1, powR, mul_one_r, mul_zero_r, add_zero_r]
    | cons d ds =>
      let cs := d :: ds
      show evalSB (zipAddInt (scaleIntList c (pascalRow cs.length)) (0 :: toScaledBernstein1D cs)) u
          = ofIntR c ⊞ (u ⊠ evalPoly1 cs u)
      have hlen_bs : (toScaledBernstein1D cs).length = cs.length := by
        have h := toScaledBernstein1D_length cs
        have hc : 1 ≤ cs.length := by simp [cs]
        omega
      have hlen_eq : (scaleIntList c (pascalRow cs.length)).length = (0 :: toScaledBernstein1D cs).length := by
        simp only [scaleIntList_length, pascalRow_length, List.length_cons, hlen_bs]
      unfold evalSB
      rw [zipAddInt_length _ _ hlen_eq, scaleIntList_length, pascalRow_length]
      have hdeg : cs.length + 1 - 1 = cs.length := by omega
      rw [hdeg, evalSBGo_zipAdd u cs.length 0 _ _ hlen_eq,
          evalSBGo_scale c u cs.length 0 (pascalRow cs.length)]
      have hpasc : evalSBGo u cs.length 0 (pascalRow cs.length) = 𝟙 := by
        have h := evalSB_pascalRow (R := R) cs.length u
        unfold evalSB at h
        rw [pascalRow_length] at h
        simpa using h
      rw [hpasc, mul_one_r]
      have hshift : evalSBGo u cs.length 0 (0 :: toScaledBernstein1D cs)
          = u ⊠ evalSB (toScaledBernstein1D cs) u := by
        unfold evalSB
        rw [hlen_bs]
        have hcs_eq : cs.length = ds.length + 1 := rfl
        rw [hcs_eq]
        exact evalSBGo_cons_zero u ds.length 0 (toScaledBernstein1D cs)
      rw [hshift, ih]

/-- **SOUNDNESS OF FAST 1D SCALED BERNSTEIN CHECKER:**
If `checkScaledBernstein1D p extra = true`, then `0 ≤ evalPoly1 p u` for EVERY `u ∈ [0, 1]`
in ANY `OrderedCommRing R`! -/
theorem checkScaledBernstein1D_sound (p : List Int) (extra : Nat)
    (hok : checkScaledBernstein1D p extra = true)
    {u : R} (hu0 : 𝟘 ≼ u) (hu1 : u ≼ 𝟙) :
    𝟘 ≼ evalPoly1 p u := by
  simp only [checkScaledBernstein1D, List.all_eq_true, decide_eq_true_eq] at hok
  have hne : toScaledBernstein1D p ≠ [] := by
    intro h; have := toScaledBernstein1D_length p; rw [h] at this; simp at this; omega
  have hpos : 𝟘 ≼ evalSB (elevate1DN extra (toScaledBernstein1D p)) u :=
    evalSBGo_nonneg u _ 0 hu0 hu1 _ hok
  rw [evalSB_elevate1DN extra (toScaledBernstein1D p) hne u, evalSB_toScaledBernstein1D p u] at hpos
  exact hpos

/-! ### 3. Fast Separable 2D Scaled Bernstein Soundness (`∀ u, v ∈ [0, 1], 0 ≤ evalPoly2 A u v`) -/

/-- Bivariate integer polynomial `A = [row_0, ..., row_{dx}]`, evaluating
`∑_{i=0}^{dx} (evalPoly1 row_i v) * u^i`. -/
def evalPoly2 (A : List Poly1) (u v : R) : R :=
  match A with
  | [] => 𝟘
  | row :: rows => evalPoly1 row v ⊞ (u ⊠ evalPoly2 rows u v)

/-- Pad/elevate a scaled Bernstein row to exact length `targetLen`. -/
def padRowToSB (targetLen : Nat) (row : List Int) : List Int :=
  let sb := toScaledBernstein1D row
  if sb.length ≤ targetLen then elevate1DN (targetLen - sb.length) sb else sb

/-- Extract column `q` from a rectangular list of rows. -/
def getCol (rows : List (List Int)) (q : Nat) : List Int :=
  rows.map (fun r => r.getD q 0)

/-- Decidable separable 2D scaled Bernstein positivity checker on `[0, 1] × [0, 1]`:
Converts each row to scaled Bernstein of common length `dy + 1`, then converts each column `q`
to scaled Bernstein in `u` and checks all entries are `≥ 0`! -/
def checkScaledBernstein2D (A : List Poly1) (dy : Nat) : Bool :=
  let targetLen := dy + 1
  let rowsOk := A.all (fun r => decide ((toScaledBernstein1D r).length ≤ targetLen))
  let B1 := A.map (padRowToSB targetLen)
  let colsOk := (List.range targetLen).all fun q =>
    (toScaledBernstein1D (getCol B1 q)).all (fun g => decide (0 ≤ g))
  rowsOk && colsOk

theorem evalSB_padRowToSB (targetLen : Nat) (row : List Int)
    (hle : (toScaledBernstein1D row).length ≤ targetLen) (v : R) :
    evalSB (padRowToSB targetLen row) v = evalPoly1 row v := by
  unfold padRowToSB
  simp only [hle, ↓reduceIte]
  have hne : toScaledBernstein1D row ≠ [] := by
    intro h; have := toScaledBernstein1D_length row; rw [h] at this; simp at this; omega
  rw [evalSB_elevate1DN _ _ hne v, evalSB_toScaledBernstein1D]

theorem padRowToSB_length (targetLen : Nat) (row : List Int)
    (hle : (toScaledBernstein1D row).length ≤ targetLen) :
    (padRowToSB targetLen row).length = targetLen := by
  unfold padRowToSB
  simp only [hle, ↓reduceIte, elevate1DN_length]
  omega

/-- Key separable summation lemma: swapping `u`-Horner evaluation with `v`-scaled Bernstein sum! -/
def evalColsSB (B1 : List (List Int)) (d idx : Nat) (u v : R) : Nat → R
  | 0 => 𝟘
  | k + 1 =>
    let q := idx
    (evalPoly1 (getCol B1 q) u ⊠ (powR v q ⊠ powR (𝟙 ⊞ (⊖ v)) (d - q)))
      ⊞ evalColsSB B1 d (idx + 1) u v k

theorem evalColsSB_cons (row : List Int) (rows : List (List Int)) (d idx : Nat) (u v : R) :
    ∀ k : Nat,
    evalColsSB (row :: rows) d idx u v k
    = evalSBGo v d idx ((row.drop idx).take k) ⊞ (u ⊠ evalColsSB rows d idx u v k)
  | 0 => by simp [evalColsSB, evalSBGo, mul_zero_r, add_zero_r]
  | k + 1 => by
    simp only [evalColsSB, getCol, List.map_cons, evalPoly1, right_distrib_r]
    rw [evalColsSB_cons row rows d (idx + 1) u v k]
    -- Show (row.drop idx).take (k+1) relates to row.getD idx 0
    by_cases hlt : idx < row.length
    · have hdrop : row.drop idx = row[idx] :: row.drop (idx + 1) := List.drop_eq_getElem_cons hlt
      have hgetD : row.getD idx 0 = row[idx] := by
        simp [List.getD, hlt]
      rw [hdrop, List.take_succ_cons, evalSBGo, hgetD, OCR.left_distrib]
      have hm : (u ⊠ evalPoly1 (rows.map (fun r => r.getD idx 0)) u) ⊠ (powR v idx ⊠ powR (𝟙 ⊞ (⊖ v)) (d - idx))
          = u ⊠ (evalPoly1 (rows.map (fun r => r.getD idx 0)) u ⊠ (powR v idx ⊠ powR (𝟙 ⊞ (⊖ v)) (d - idx))) := by ac_rfl
      rw [hm]; ac_rfl
    · have hge : row.length ≤ idx := by omega
      have hdrop1 : row.drop idx = [] := List.drop_eq_nil_of_le hge
      have hdrop2 : row.drop (idx + 1) = [] := List.drop_eq_nil_of_le (by omega)
      have hgetD : row.getD idx 0 = 0 := by simp [List.getD, hlt]
      rw [hdrop1, hdrop2, List.take_nil, List.take_nil, hgetD, evalSBGo, ofIntR_zero,
          zero_mul_r, OCR.zero_add, OCR.zero_add]
      have hm : (u ⊠ evalPoly1 (rows.map (fun r => r.getD idx 0)) u) ⊠ (powR v idx ⊠ powR (𝟙 ⊞ (⊖ v)) (d - idx))
          = u ⊠ (evalPoly1 (rows.map (fun r => r.getD idx 0)) u ⊠ (powR v idx ⊠ powR (𝟙 ⊞ (⊖ v)) (d - idx))) := by ac_rfl
      rw [hm, ← OCR.left_distrib]
      simp only [evalSBGo, OCR.zero_add]

theorem evalColsSB_nil (d idx : Nat) (u v : R) :
    ∀ k : Nat, evalColsSB [] d idx u v k = 𝟘
  | 0 => rfl
  | k + 1 => by
    simp only [evalColsSB, getCol, List.map_nil, evalPoly1, zero_mul_r, OCR.zero_add]
    exact evalColsSB_nil d (idx + 1) u v k

theorem evalColsSB_eq_evalPoly2 (A : List Poly1) (dy : Nat)
    (hlen : ∀ r ∈ A, (toScaledBernstein1D r).length ≤ dy + 1) (u v : R) :
    evalColsSB (A.map (padRowToSB (dy + 1))) dy 0 u v (dy + 1) = evalPoly2 A u v := by
  induction A with
  | nil => exact evalColsSB_nil dy 0 u v (dy + 1)
  | cons row rows ih =>
    have hhd := hlen row (List.Mem.head _)
    have htl : ∀ r ∈ rows, (toScaledBernstein1D r).length ≤ dy + 1 := fun r hr => hlen r (List.Mem.tail _ hr)
    simp only [List.map_cons, evalPoly2]
    rw [evalColsSB_cons _ _ dy 0 u v (dy + 1), ih htl]
    have hrlen : (padRowToSB (dy + 1) row).length = dy + 1 := padRowToSB_length (dy + 1) row hhd
    have htake : ((padRowToSB (dy + 1) row).drop 0).take (dy + 1) = padRowToSB (dy + 1) row := by
      simp [List.take_of_length_le (Nat.le_of_eq hrlen)]
    rw [htake]
    have hev : evalSBGo v dy 0 (padRowToSB (dy + 1) row) = evalSB (padRowToSB (dy + 1) row) v := by
      unfold evalSB; rw [hrlen]; rfl
    rw [hev, evalSB_padRowToSB (dy + 1) row hhd v]

/-- **SOUNDNESS OF FAST SEPARABLE 2D SCALED BERNSTEIN CHECKER:**
If `checkScaledBernstein2D A dy = true`, then `0 ≤ evalPoly2 A u v` for EVERY `(u, v) ∈ [0, 1] × [0, 1]`
in ANY `OrderedCommRing R`! -/
theorem checkScaledBernstein2D_sound (A : List Poly1) (dy : Nat)
    (hok : checkScaledBernstein2D A dy = true)
    {u v : R} (hu0 : 𝟘 ≼ u) (hu1 : u ≼ 𝟙) (hv0 : 𝟘 ≼ v) (hv1 : v ≼ 𝟙) :
    𝟘 ≼ evalPoly2 A u v := by
  simp only [checkScaledBernstein2D, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hok
  obtain ⟨hrows, hcols⟩ := hok
  let B1 := A.map (padRowToSB (dy + 1))
  rw [← evalColsSB_eq_evalPoly2 A dy hrows u v]
  have h1mv : 𝟘 ≼ 𝟙 ⊞ (⊖ v) := sub_nonneg_of_le hv1
  have hrec : ∀ (idx k : Nat), idx + k ≤ dy + 1 →
      𝟘 ≼ evalColsSB B1 dy idx u v k := by
    intro idx k
    induction k generalizing idx with
    | zero => intro _; exact OCR.le_refl 𝟘
    | succ m ih =>
      intro hlt
      simp only [evalColsSB]
      have hq_mem : idx ∈ List.range (dy + 1) := List.mem_range.mpr (by omega)
      have hcol_ok : ∀ g ∈ toScaledBernstein1D (getCol B1 idx), 0 ≤ g := hcols idx hq_mem
      have hcol_pos : 𝟘 ≼ evalPoly1 (getCol B1 idx) u := by
        have hpos : 𝟘 ≼ evalSB (toScaledBernstein1D (getCol B1 idx)) u :=
          evalSBGo_nonneg u ((toScaledBernstein1D (getCol B1 idx)).length - 1) 0 hu0 hu1 _ hcol_ok
        rw [evalSB_toScaledBernstein1D (getCol B1 idx) u] at hpos
        exact hpos
      exact add_nonneg_r
        (OCR.mul_nonneg hcol_pos (OCR.mul_nonneg (powR_nonneg hv0 idx) (powR_nonneg h1mv (dy - idx))))
        (ih (idx + 1) (by omega))
  exact hrec 0 (dy + 1) (by omega)

/-! ### 3.3 Coefficientwise Integer Floor Enclosure Soundness (1D and 2D) -/

/-- Evaluate a univariate polynomial with coefficients in an arbitrary `OrderedCommRing R`. -/
def evalPoly1R : List R → R → R
  | [], _ => 𝟘
  | c :: cs, x => c ⊞ (x ⊠ evalPoly1R cs x)

/-- Evaluate a bivariate polynomial with coefficients in `R`, outer index in `u`, inner index in `v`. -/
def evalPoly2R : List (List R) → R → R → R
  | [], _, _ => 𝟘
  | row :: rows, u, v => evalPoly1R row v ⊞ (u ⊠ evalPoly2R rows u v)

/-- **1D Integer Floor Enclosure Soundness:**
If `a_k ≤ S * c_k` for every coefficient `k` (with `S : Nat` positive) and `0 ≤ u`, then
`evalPoly1 P_int u ≤ S * evalPoly1R P_target u`. Hence nonnegativity of `P_int(u)` implies
nonnegativity of `P_target(u)` via `nonneg_of_nat_pos_mul`. -/
theorem floor_enclosure_1D_sound (S : Nat) :
    ∀ (pInt : Poly1) (pTarget : List R),
      pInt.length = pTarget.length →
      (∀ i (hi1 : i < pInt.length) (hi2 : i < pTarget.length),
        ofIntR (R := R) (pInt[i]'hi1) ≼ ofNatR (R := R) S ⊠ (pTarget[i]'hi2)) →
      ∀ {u : R}, 𝟘 ≼ u →
        evalPoly1 pInt u ≼ ofNatR (R := R) S ⊠ evalPoly1R pTarget u
  | [], [], _, _, _, _ => by
      simp only [evalPoly1, evalPoly1R, mul_zero_r]
      exact OCR.le_refl 𝟘
  | [], _ :: _, hlen, _, _, _ => by simp at hlen
  | _ :: _, [], hlen, _, _, _ => by simp at hlen
  | a :: as, c :: cs, hlen, hcoeff, u, hu => by
      have hlen' : as.length = cs.length := by simpa using hlen
      have h0 : ofIntR (R := R) a ≼ ofNatR (R := R) S ⊠ c := hcoeff 0 (by simp) (by simp)
      have htail : ∀ i (hi1 : i < as.length) (hi2 : i < cs.length),
          ofIntR (R := R) (as[i]'hi1) ≼ ofNatR (R := R) S ⊠ (cs[i]'hi2) := by
        intro i hi1 hi2
        exact hcoeff (i + 1) (by simpa using Nat.succ_lt_succ hi1) (by simpa using Nat.succ_lt_succ hi2)
      have ih := floor_enclosure_1D_sound S as cs hlen' htail hu
      have hmul : u ⊠ evalPoly1 as u ≼ u ⊠ (ofNatR (R := R) S ⊠ evalPoly1R cs u) :=
        mul_le_mul_of_nonneg_left ih hu
      have hsum := add_le_add_r h0 hmul
      simp only [evalPoly1, evalPoly1R]
      have hrhs : (ofNatR (R := R) S ⊠ c) ⊞ (u ⊠ (ofNatR (R := R) S ⊠ evalPoly1R cs u))
          = ofNatR (R := R) S ⊠ (c ⊞ (u ⊠ evalPoly1R cs u)) := by
        rw [OCR.left_distrib]
        have hm : u ⊠ (ofNatR (R := R) S ⊠ evalPoly1R cs u) = ofNatR (R := R) S ⊠ (u ⊠ evalPoly1R cs u) := by ac_rfl
        rw [hm]
      rw [hrhs] at hsum
      exact hsum

/-- **2D Integer Floor Enclosure Soundness:**
If every row has matching length and every integer entry satisfies `a_{i,j} ≤ S * c_{i,j}` for
`0 ≤ u, 0 ≤ v`, then `evalPoly2 P_int u v ≤ S * evalPoly2R P_target u v`. -/
theorem floor_enclosure_2D_sound (S : Nat) :
    ∀ (pInt : List Poly1) (pTarget : List (List R)),
      pInt.length = pTarget.length →
      (∀ i (hi1 : i < pInt.length) (hi2 : i < pTarget.length),
        (pInt[i]'hi1).length = (pTarget[i]'hi2).length ∧
        ∀ j (hj1 : j < (pInt[i]'hi1).length) (hj2 : j < (pTarget[i]'hi2).length),
          ofIntR (R := R) ((pInt[i]'hi1)[j]'hj1) ≼ ofNatR (R := R) S ⊠ ((pTarget[i]'hi2)[j]'hj2)) →
      ∀ {u v : R}, 𝟘 ≼ u → 𝟘 ≼ v →
        evalPoly2 pInt u v ≼ ofNatR (R := R) S ⊠ evalPoly2R pTarget u v
  | [], [], _, _, _, _, _, _ => by
      simp only [evalPoly2, evalPoly2R, mul_zero_r]
      exact OCR.le_refl 𝟘
  | [], _ :: _, hlen, _, _, _, _, _ => by simp at hlen
  | _ :: _, [], hlen, _, _, _, _, _ => by simp at hlen
  | r :: rs, t :: ts, hlen, hcoeff, u, v, hu, hv => by
      have hlen' : rs.length = ts.length := by simpa using hlen
      have hrow0 := hcoeff 0 (by simp) (by simp)
      have h0 : evalPoly1 r v ≼ ofNatR (R := R) S ⊠ evalPoly1R t v :=
        floor_enclosure_1D_sound S r t hrow0.1 hrow0.2 hv
      have htail : ∀ i (hi1 : i < rs.length) (hi2 : i < ts.length),
          (rs[i]'hi1).length = (ts[i]'hi2).length ∧
          ∀ j (hj1 : j < (rs[i]'hi1).length) (hj2 : j < (ts[i]'hi2).length),
            ofIntR (R := R) ((rs[i]'hi1)[j]'hj1) ≼ ofNatR (R := R) S ⊠ ((ts[i]'hi2)[j]'hj2) := by
        intro i hi1 hi2
        exact hcoeff (i + 1) (by simpa using Nat.succ_lt_succ hi1) (by simpa using Nat.succ_lt_succ hi2)
      have ih := floor_enclosure_2D_sound S rs ts hlen' htail hu hv
      have hmul : u ⊠ evalPoly2 rs u v ≼ u ⊠ (ofNatR (R := R) S ⊠ evalPoly2R ts u v) :=
        mul_le_mul_of_nonneg_left ih hu
      have hsum := add_le_add_r h0 hmul
      simp only [evalPoly2, evalPoly2R]
      have hrhs : (ofNatR (R := R) S ⊠ evalPoly1R t v) ⊞ (u ⊠ (ofNatR (R := R) S ⊠ evalPoly2R ts u v))
          = ofNatR (R := R) S ⊠ (evalPoly1R t v ⊞ (u ⊠ evalPoly2R ts u v)) := by
        rw [OCR.left_distrib]
        have hm : u ⊠ (ofNatR (R := R) S ⊠ evalPoly2R ts u v) = ofNatR (R := R) S ⊠ (u ⊠ evalPoly2R ts u v) := by ac_rfl
        rw [hm]
      rw [hrhs] at hsum
      exact hsum

/-- Combining `checkScaledBernstein1D_sound` with `floor_enclosure_1D_sound`:
if `S > 0`, `checkScaledBernstein1D pInt = true`, and `pInt ≤ S * pTarget` coefficientwise,
then `0 ≤ evalPoly1R pTarget u` for all `u ∈ [0, 1]`. -/
theorem target_poly1_nonneg_of_floor_bernstein (S extra : Nat) (hS : 0 < S)
    (pInt : Poly1) (pTarget : List R)
    (hlen : pInt.length = pTarget.length)
    (hcoeff : ∀ i (hi1 : i < pInt.length) (hi2 : i < pTarget.length),
      ofIntR (R := R) (pInt[i]'hi1) ≼ ofNatR (R := R) S ⊠ (pTarget[i]'hi2))
    (hok : checkScaledBernstein1D pInt extra = true)
    {u : R} (hu0 : 𝟘 ≼ u) (hu1 : u ≼ 𝟙) :
    𝟘 ≼ evalPoly1R pTarget u := by
  have h1 : 𝟘 ≼ evalPoly1 pInt u := checkScaledBernstein1D_sound pInt extra hok hu0 hu1
  have h2 : evalPoly1 pInt u ≼ ofNatR (R := R) S ⊠ evalPoly1R pTarget u :=
    floor_enclosure_1D_sound S pInt pTarget hlen hcoeff hu0
  exact nonneg_of_nat_pos_mul hS (OCR.le_trans h1 h2)

end AlgebraicToolsSec

/-! ## 4. Exact Rational Arithmetic (`Q`) with Positive-Denominator Invariant & Semantics -/

structure Q where
  num : Int
  den : Nat
deriving Repr, DecidableEq

namespace Q

/-- Well-formedness predicate: strictly positive denominator. -/
def Valid (x : Q) : Prop := 0 < x.den

/-- Decidable check for positive denominator. -/
def validB (x : Q) : Bool := decide (0 < x.den)

theorem validB_iff (x : Q) : x.validB = true ↔ x.Valid := by
  simp [validB, Valid]

def mkNorm (n : Int) (d : Nat) : Q :=
  let g := Nat.gcd n.natAbs d
  if g ≤ 1 then ⟨n, d⟩ else ⟨n / Int.ofNat g, d / g⟩

def ofInt (n : Int) : Q := ⟨n, 1⟩
def ofNat (n : Nat) : Q := ⟨Int.ofNat n, 1⟩

def add (x y : Q) : Q :=
  mkNorm (x.num * Int.ofNat y.den + y.num * Int.ofNat x.den) (x.den * y.den)

def neg (x : Q) : Q := ⟨-x.num, x.den⟩
def sub (x y : Q) : Q := add x (neg y)
def mul (x y : Q) : Q := mkNorm (x.num * y.num) (x.den * y.den)

def div (x y : Q) : Q :=
  if y.num > 0 then
    mkNorm (x.num * Int.ofNat y.den) (x.den * y.num.natAbs)
  else if y.num < 0 then
    mkNorm (-(x.num * Int.ofNat y.den)) (x.den * y.num.natAbs)
  else ofInt 0

def sq (x : Q) : Q := mul x x
def cube (x : Q) : Q := mul (sq x) x
def pow4 (x : Q) : Q := sq (sq x)
def powNat (x : Q) : Nat → Q
  | 0 => ofNat 1
  | n + 1 => mul (powNat x n) x

def leB (x y : Q) : Bool := decide (x.num * Int.ofNat y.den ≤ y.num * Int.ofNat x.den)
def ltB (x y : Q) : Bool := decide (x.num * Int.ofNat y.den < y.num * Int.ofNat x.den)
def eqB (x y : Q) : Bool := decide (x.num * Int.ofNat y.den = y.num * Int.ofNat x.den)
def minQ (x y : Q) : Q := if leB x y then x else y
def maxQ (x y : Q) : Q := if leB x y then y else x

instance : Add Q := ⟨add⟩
instance : Sub Q := ⟨sub⟩
instance : Mul Q := ⟨mul⟩
instance : Div Q := ⟨div⟩
instance : Neg Q := ⟨neg⟩

theorem ofNat_valid (n : Nat) : (ofNat n).Valid := Nat.zero_lt_one
theorem ofInt_valid (n : Int) : (ofInt n).Valid := Nat.zero_lt_one
theorem neg_valid {x : Q} (hx : x.Valid) : (neg x).Valid := hx

theorem mkNorm_valid (n : Int) {d : Nat} (hd : 0 < d) : (mkNorm n d).Valid := by
  unfold mkNorm Valid
  dsimp only
  split
  · exact hd
  · rename_i hgt
    have hg_le : Nat.gcd n.natAbs d ≤ d := Nat.le_of_dvd hd (Nat.gcd_dvd_right _ _)
    have hg_pos : 0 < Nat.gcd n.natAbs d := by omega
    exact Nat.div_pos hg_le hg_pos

theorem add_valid {x y : Q} (hx : x.Valid) (hy : y.Valid) : (add x y).Valid :=
  mkNorm_valid _ (Nat.mul_pos hx hy)

theorem sub_valid {x y : Q} (hx : x.Valid) (hy : y.Valid) : (sub x y).Valid :=
  add_valid hx (neg_valid hy)

theorem mul_valid {x y : Q} (hx : x.Valid) (hy : y.Valid) : (mul x y).Valid :=
  mkNorm_valid _ (Nat.mul_pos hx hy)

theorem sq_valid {x : Q} (hx : x.Valid) : (sq x).Valid := mul_valid hx hx

theorem powNat_valid {x : Q} (hx : x.Valid) : ∀ k : Nat, (powNat x k).Valid
  | 0 => ofNat_valid 1
  | k + 1 => mul_valid (powNat_valid hx k) hx

theorem leB_iff (x y : Q) :
    x.leB y = true ↔ x.num * Int.ofNat y.den ≤ y.num * Int.ofNat x.den := by
  simp [leB]

theorem ltB_iff (x y : Q) :
    x.ltB y = true ↔ x.num * Int.ofNat y.den < y.num * Int.ofNat x.den := by
  simp [ltB]

theorem eqB_iff (x y : Q) :
    x.eqB y = true ↔ x.num * Int.ofNat y.den = y.num * Int.ofNat x.den := by
  simp [eqB]

end Q

/-! ## 5. Concrete Verified Linearly Ordered Ring Realization of `ℚ` (`RatQ : OrderedCommRing`)

Provides a concrete, linearly ordered integral-domain / ring realization of `ℚ` implementing
`OrderedCommRing` with `0 ≠ 1`, order antisymmetry, and totality — demonstrating that quantification
over `t ∈ [0, 1]` in `OrderedCommRing R` is realized over rational numbers (not only `ℤ`).
-/

structure PreRat where
  num : Int
  den : Nat
  den_pos : 0 < den

def PreRat.equiv (a b : PreRat) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

private theorem preRat_equiv_refl (a : PreRat) : a.equiv a := rfl
private theorem preRat_equiv_symm {a b : PreRat} (h : a.equiv b) : b.equiv a := h.symm
private theorem preRat_equiv_trans {a b c : PreRat} (h1 : a.equiv b) (h2 : b.equiv c) : a.equiv c := by
  unfold PreRat.equiv at *
  have hb : (b.den : Int) ≠ 0 := by have := b.den_pos; omega
  have hmul : (a.num * (c.den : Int)) * (b.den : Int) = (c.num * (a.den : Int)) * (b.den : Int) := by
    calc (a.num * (c.den : Int)) * (b.den : Int)
        = (a.num * (b.den : Int)) * (c.den : Int) := by ac_rfl
      _ = (b.num * (a.den : Int)) * (c.den : Int) := by rw [h1]
      _ = (b.num * (c.den : Int)) * (a.den : Int) := by ac_rfl
      _ = (c.num * (b.den : Int)) * (a.den : Int) := by rw [h2]
      _ = (c.num * (a.den : Int)) * (b.den : Int) := by ac_rfl
  exact Int.eq_of_mul_eq_mul_right hb hmul

instance preRatSetoid : Setoid PreRat where
  r := PreRat.equiv
  iseqv := ⟨preRat_equiv_refl, preRat_equiv_symm, preRat_equiv_trans⟩

/-- Verified quotient rational numbers `ℚ` built from scratch without external dependencies. -/
abbrev RatQ : Type := Quotient preRatSetoid

namespace RatQ

def mk (n : Int) (d : Nat) (hd : 0 < d) : RatQ := Quotient.mk preRatSetoid ⟨n, d, hd⟩
def zero : RatQ := mk 0 1 Nat.zero_lt_one
def one : RatQ := mk 1 1 Nat.zero_lt_one

def addPre (a b : PreRat) : PreRat :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def negPre (a : PreRat) : PreRat := ⟨-a.num, a.den, a.den_pos⟩

def mulPre (a b : PreRat) : PreRat :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def lePre (a b : PreRat) : Prop :=
  a.num * (b.den : Int) ≤ b.num * (a.den : Int)

private theorem addPre_resp {a₁ a₂ b₁ b₂ : PreRat}
    (ha : a₁.equiv a₂) (hb : b₁.equiv b₂) : (addPre a₁ b₁).equiv (addPre a₂ b₂) := by
  unfold PreRat.equiv addPre at *
  dsimp only
  rw [Int.natCast_mul, Int.natCast_mul, Int.add_mul, Int.add_mul]
  have t1 : (a₁.num * (b₁.den : Int)) * ((a₂.den : Int) * (b₂.den : Int))
      = (a₂.num * (b₂.den : Int)) * ((a₁.den : Int) * (b₁.den : Int)) := by
    calc (a₁.num * (b₁.den : Int)) * ((a₂.den : Int) * (b₂.den : Int))
        = (a₁.num * (a₂.den : Int)) * ((b₁.den : Int) * (b₂.den : Int)) := by ac_rfl
      _ = (a₂.num * (a₁.den : Int)) * ((b₁.den : Int) * (b₂.den : Int)) := by rw [ha]
      _ = (a₂.num * (b₂.den : Int)) * ((a₁.den : Int) * (b₁.den : Int)) := by ac_rfl
  have t2 : (b₁.num * (a₁.den : Int)) * ((a₂.den : Int) * (b₂.den : Int))
      = (b₂.num * (a₂.den : Int)) * ((a₁.den : Int) * (b₁.den : Int)) := by
    calc (b₁.num * (a₁.den : Int)) * ((a₂.den : Int) * (b₂.den : Int))
        = (b₁.num * (b₂.den : Int)) * ((a₁.den : Int) * (a₂.den : Int)) := by ac_rfl
      _ = (b₂.num * (b₁.den : Int)) * ((a₁.den : Int) * (a₂.den : Int)) := by rw [hb]
      _ = (b₂.num * (a₂.den : Int)) * ((a₁.den : Int) * (b₁.den : Int)) := by ac_rfl
  rw [t1, t2]

private theorem negPre_resp {a₁ a₂ : PreRat} (ha : a₁.equiv a₂) : (negPre a₁).equiv (negPre a₂) := by
  unfold PreRat.equiv negPre at *
  dsimp only
  rw [Int.neg_mul, Int.neg_mul, ha]

private theorem mulPre_resp {a₁ a₂ b₁ b₂ : PreRat}
    (ha : a₁.equiv a₂) (hb : b₁.equiv b₂) : (mulPre a₁ b₁).equiv (mulPre a₂ b₂) := by
  unfold PreRat.equiv mulPre at *
  dsimp only
  rw [Int.natCast_mul, Int.natCast_mul]
  calc (a₁.num * b₁.num) * ((a₂.den : Int) * (b₂.den : Int))
      = (a₁.num * (a₂.den : Int)) * (b₁.num * (b₂.den : Int)) := by ac_rfl
    _ = (a₂.num * (a₁.den : Int)) * (b₂.num * (b₁.den : Int)) := by rw [ha, hb]
    _ = (a₂.num * b₂.num) * ((a₁.den : Int) * (b₁.den : Int)) := by ac_rfl

private theorem lePre_imp {a₁ a₂ b₁ b₂ : PreRat}
    (ha : a₁.equiv a₂) (hb : b₁.equiv b₂) (hle : lePre a₁ b₁) : lePre a₂ b₂ := by
  unfold PreRat.equiv lePre at *
  have hpos : (0 : Int) < (a₁.den : Int) * (b₁.den : Int) := by
    have ha1 := a₁.den_pos; have hb1 := b₁.den_pos
    exact Int.mul_pos (by omega) (by omega)
  have hpos2 : (0 : Int) ≤ (a₂.den : Int) * (b₂.den : Int) := by
    have ha2 := a₂.den_pos; have hb2 := b₂.den_pos
    exact Int.mul_nonneg (by omega) (by omega)
  have hmul : (a₁.num * (b₁.den : Int)) * ((a₂.den : Int) * (b₂.den : Int))
      ≤ (b₁.num * (a₁.den : Int)) * ((a₂.den : Int) * (b₂.den : Int)) :=
    Int.mul_le_mul_of_nonneg_right hle hpos2
  have hlhs : (a₁.num * (b₁.den : Int)) * ((a₂.den : Int) * (b₂.den : Int))
      = (a₂.num * (b₂.den : Int)) * ((a₁.den : Int) * (b₁.den : Int)) := by
    calc (a₁.num * (b₁.den : Int)) * ((a₂.den : Int) * (b₂.den : Int))
        = (a₁.num * (a₂.den : Int)) * ((b₁.den : Int) * (b₂.den : Int)) := by ac_rfl
      _ = (a₂.num * (a₁.den : Int)) * ((b₁.den : Int) * (b₂.den : Int)) := by rw [ha]
      _ = (a₂.num * (b₂.den : Int)) * ((a₁.den : Int) * (b₁.den : Int)) := by ac_rfl
  have hrhs : (b₁.num * (a₁.den : Int)) * ((a₂.den : Int) * (b₂.den : Int))
      = (b₂.num * (a₂.den : Int)) * ((a₁.den : Int) * (b₁.den : Int)) := by
    calc (b₁.num * (a₁.den : Int)) * ((a₂.den : Int) * (b₂.den : Int))
        = (b₁.num * (b₂.den : Int)) * ((a₁.den : Int) * (a₂.den : Int)) := by ac_rfl
      _ = (b₂.num * (b₁.den : Int)) * ((a₁.den : Int) * (a₂.den : Int)) := by rw [hb]
      _ = (b₂.num * (a₂.den : Int)) * ((a₁.den : Int) * (b₁.den : Int)) := by ac_rfl
  rw [hlhs, hrhs] at hmul
  exact Int.le_of_mul_le_mul_right hmul hpos

def add : RatQ → RatQ → RatQ :=
  Quotient.lift₂ (fun a b => Quotient.mk preRatSetoid (addPre a b))
    (fun _ _ _ _ ha hb => Quotient.sound (addPre_resp ha hb))

def neg : RatQ → RatQ :=
  Quotient.lift (fun a => Quotient.mk preRatSetoid (negPre a))
    (fun _ _ ha => Quotient.sound (negPre_resp ha))

def mul : RatQ → RatQ → RatQ :=
  Quotient.lift₂ (fun a b => Quotient.mk preRatSetoid (mulPre a b))
    (fun _ _ _ _ ha hb => Quotient.sound (mulPre_resp ha hb))

def le : RatQ → RatQ → Prop :=
  Quotient.lift₂ lePre
    (fun _ _ _ _ ha hb => propext ⟨lePre_imp ha hb, lePre_imp ha.symm hb.symm⟩)

theorem zero_ne_one : zero ≠ one := by
  intro h
  have heq : (⟨0, 1, Nat.zero_lt_one⟩ : PreRat).equiv ⟨1, 1, Nat.zero_lt_one⟩ := Quotient.exact h
  unfold PreRat.equiv at heq
  dsimp only at heq
  omega

theorem le_antisymm {x y : RatQ} (h1 : le x y) (h2 : le y x) : x = y := by
  refine Quotient.inductionOn₂ x y (fun a b h1 h2 => ?_) h1 h2
  apply Quotient.sound
  change PreRat.equiv a b
  change lePre a b at h1
  change lePre b a at h2
  unfold PreRat.equiv lePre at *
  omega

theorem le_total (x y : RatQ) : le x y ∨ le y x := by
  refine Quotient.inductionOn₂ x y (fun a b => ?_)
  change lePre a b ∨ lePre b a
  unfold lePre
  exact Int.le_total _ _

end RatQ

instance instOrderedCommRingRatQ : OrderedCommRing RatQ where
  zero := RatQ.zero
  one := RatQ.one
  add := RatQ.add
  neg := RatQ.neg
  mul := RatQ.mul
  le := RatQ.le
  add_assoc := fun x y z => Quotient.inductionOn₃ x y z (fun a b c => by
    apply Quotient.sound
    change PreRat.equiv (RatQ.addPre (RatQ.addPre a b) c) (RatQ.addPre a (RatQ.addPre b c))
    unfold PreRat.equiv RatQ.addPre
    dsimp only
    simp only [Int.natCast_mul, Int.add_mul, Int.add_assoc]
    have h1 : a.num * (b.den : Int) * (c.den : Int) * ((a.den : Int) * ((b.den : Int) * (c.den : Int)))
        = a.num * ((b.den : Int) * (c.den : Int)) * ((a.den : Int) * (b.den : Int) * (c.den : Int)) := by ac_rfl
    have h2 : b.num * (a.den : Int) * (c.den : Int) * ((a.den : Int) * ((b.den : Int) * (c.den : Int)))
        = b.num * (c.den : Int) * (a.den : Int) * ((a.den : Int) * (b.den : Int) * (c.den : Int)) := by ac_rfl
    have h3 : c.num * ((a.den : Int) * (b.den : Int)) * ((a.den : Int) * ((b.den : Int) * (c.den : Int)))
        = c.num * (b.den : Int) * (a.den : Int) * ((a.den : Int) * (b.den : Int) * (c.den : Int)) := by ac_rfl
    rw [h1, h2, h3])
  add_comm := fun x y => Quotient.inductionOn₂ x y (fun a b => by
    apply Quotient.sound
    change PreRat.equiv (RatQ.addPre a b) (RatQ.addPre b a)
    unfold PreRat.equiv RatQ.addPre
    dsimp only
    rw [Int.add_comm, Nat.mul_comm a.den b.den])
  zero_add := fun x => Quotient.inductionOn x (fun a => by
    apply Quotient.sound
    change PreRat.equiv (RatQ.addPre ⟨0, 1, Nat.zero_lt_one⟩ a) a
    unfold PreRat.equiv RatQ.addPre
    dsimp only
    simp)
  add_neg_cancel := fun x => Quotient.inductionOn x (fun a => by
    apply Quotient.sound
    change PreRat.equiv (RatQ.addPre a (RatQ.negPre a)) ⟨0, 1, Nat.zero_lt_one⟩
    unfold PreRat.equiv RatQ.addPre RatQ.negPre
    dsimp only
    rw [Int.neg_mul, Int.add_right_neg]
    simp)
  mul_assoc := fun x y z => Quotient.inductionOn₃ x y z (fun a b c => by
    apply Quotient.sound
    change PreRat.equiv (RatQ.mulPre (RatQ.mulPre a b) c) (RatQ.mulPre a (RatQ.mulPre b c))
    unfold PreRat.equiv RatQ.mulPre
    dsimp only
    simp only [Int.natCast_mul]; ac_rfl)
  mul_comm := fun x y => Quotient.inductionOn₂ x y (fun a b => by
    apply Quotient.sound
    change PreRat.equiv (RatQ.mulPre a b) (RatQ.mulPre b a)
    unfold PreRat.equiv RatQ.mulPre
    dsimp only
    simp only [Int.natCast_mul]; ac_rfl)
  one_mul := fun x => Quotient.inductionOn x (fun a => by
    apply Quotient.sound
    change PreRat.equiv (RatQ.mulPre ⟨1, 1, Nat.zero_lt_one⟩ a) a
    unfold PreRat.equiv RatQ.mulPre
    dsimp only
    simp)
  left_distrib := fun x y z => Quotient.inductionOn₃ x y z (fun a b c => by
    apply Quotient.sound
    change PreRat.equiv (RatQ.mulPre a (RatQ.addPre b c)) (RatQ.addPre (RatQ.mulPre a b) (RatQ.mulPre a c))
    unfold PreRat.equiv RatQ.mulPre RatQ.addPre
    dsimp only
    rw [Int.natCast_mul, Int.natCast_mul, Int.natCast_mul, Int.natCast_mul, Int.natCast_mul]
    rw [Int.mul_add, Int.add_mul, Int.add_mul]
    have h1 : a.num * (b.num * (c.den : Int)) * ((a.den : Int) * (b.den : Int) * ((a.den : Int) * (c.den : Int)))
        = a.num * b.num * ((a.den : Int) * (c.den : Int)) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) := by ac_rfl
    have h2 : a.num * (c.num * (b.den : Int)) * ((a.den : Int) * (b.den : Int) * ((a.den : Int) * (c.den : Int)))
        = a.num * c.num * ((a.den : Int) * (b.den : Int)) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) := by ac_rfl
    rw [h1, h2])
  le_refl := fun x => Quotient.inductionOn x (fun a => Int.le_refl _)
  le_trans := fun {x y z} hxy hyz => by
    refine Quotient.inductionOn₃ x y z (fun a b c h1 h2 => ?_) hxy hyz
    change RatQ.lePre a c
    unfold RatQ.lePre at *
    have hb : (0 : Int) < (b.den : Int) := by have := b.den_pos; omega
    have ha : (0 : Int) ≤ (a.den : Int) := by omega
    have hc : (0 : Int) ≤ (c.den : Int) := by omega
    have h1' : (a.num * (b.den : Int)) * (c.den : Int) ≤ (b.num * (a.den : Int)) * (c.den : Int) :=
      Int.mul_le_mul_of_nonneg_right h1 hc
    have h2' : (b.num * (c.den : Int)) * (a.den : Int) ≤ (c.num * (b.den : Int)) * (a.den : Int) :=
      Int.mul_le_mul_of_nonneg_right h2 ha
    have hmid : (b.num * (a.den : Int)) * (c.den : Int) = (b.num * (c.den : Int)) * (a.den : Int) := by ac_rfl
    have hcomb : (a.num * (c.den : Int)) * (b.den : Int) ≤ (c.num * (a.den : Int)) * (b.den : Int) := by
      have hl : (a.num * (c.den : Int)) * (b.den : Int) = (a.num * (b.den : Int)) * (c.den : Int) := by ac_rfl
      have hr : (c.num * (a.den : Int)) * (b.den : Int) = (c.num * (b.den : Int)) * (a.den : Int) := by ac_rfl
      rw [hl, hr]
      exact Int.le_trans h1' (hmid ▸ h2')
    exact Int.le_of_mul_le_mul_right hcomb hb
  add_le_add_left := fun {x y} hxy z => by
    refine Quotient.inductionOn₃ x y z (fun a b c h => ?_) hxy
    change RatQ.lePre (RatQ.addPre c a) (RatQ.addPre c b)
    unfold RatQ.lePre RatQ.addPre at *
    dsimp only
    rw [Int.natCast_mul, Int.natCast_mul, Int.add_mul, Int.add_mul]
    have h1 : c.num * (a.den : Int) * ((c.den : Int) * (b.den : Int))
        = c.num * (b.den : Int) * ((c.den : Int) * (a.den : Int)) := by ac_rfl
    have hc2 : (0 : Int) ≤ (c.den : Int) * (c.den : Int) := by
      have := c.den_pos; exact Int.mul_nonneg (by omega) (by omega)
    have h2 : a.num * (c.den : Int) * ((c.den : Int) * (b.den : Int))
        ≤ b.num * (c.den : Int) * ((c.den : Int) * (a.den : Int)) := by
      have hl : a.num * (c.den : Int) * ((c.den : Int) * (b.den : Int))
          = (a.num * (b.den : Int)) * ((c.den : Int) * (c.den : Int)) := by ac_rfl
      have hr : b.num * (c.den : Int) * ((c.den : Int) * (a.den : Int))
          = (b.num * (a.den : Int)) * ((c.den : Int) * (c.den : Int)) := by ac_rfl
      rw [hl, hr]
      exact Int.mul_le_mul_of_nonneg_right h hc2
    rw [h1]
    exact Int.add_le_add_left h2 _
  mul_nonneg := fun {x y} hx hy => by
    refine Quotient.inductionOn₂ x y (fun a b ha hb => ?_) hx hy
    change RatQ.lePre ⟨0, 1, Nat.zero_lt_one⟩ (RatQ.mulPre a b)
    change RatQ.lePre ⟨0, 1, Nat.zero_lt_one⟩ a at ha
    change RatQ.lePre ⟨0, 1, Nat.zero_lt_one⟩ b at hb
    unfold RatQ.lePre RatQ.mulPre at *
    dsimp only at *
    simp only [Int.zero_mul, Int.natCast_one, Int.mul_one] at ha hb ⊢
    exact Int.mul_nonneg ha hb
  zero_le_one := by
    change RatQ.lePre ⟨0, 1, Nat.zero_lt_one⟩ ⟨1, 1, Nat.zero_lt_one⟩
    unfold RatQ.lePre; dsimp only; omega
  sq_nonneg := fun x => Quotient.inductionOn x (fun a => by
    change RatQ.lePre ⟨0, 1, Nat.zero_lt_one⟩ (RatQ.mulPre a a)
    unfold RatQ.lePre RatQ.mulPre
    dsimp only
    simp only [Int.zero_mul, Int.natCast_one, Int.mul_one]
    cases Int.le_total 0 a.num with
    | inl h => exact Int.mul_nonneg h h
    | inr h =>
      have h' : 0 ≤ -a.num := by omega
      have hs := Int.mul_nonneg h' h'
      rw [Int.neg_mul_neg] at hs
      exact hs)
  cancel_nat_pos := fun {n x} hn hx => by
    refine Quotient.inductionOn x (fun a h => ?_) hx
    have hrec : ∀ k : Nat,
        Nat.rec RatQ.zero (fun _ acc => RatQ.add acc (Quotient.mk preRatSetoid a)) k
        = Quotient.mk preRatSetoid ⟨(k : Int) * a.num, a.den, a.den_pos⟩ := by
      intro k
      induction k with
      | zero =>
        apply Quotient.sound
        change PreRat.equiv ⟨0, 1, Nat.zero_lt_one⟩ ⟨(0 : Int) * a.num, a.den, a.den_pos⟩
        unfold PreRat.equiv; dsimp only; simp
      | succ m ih =>
        show RatQ.add (Nat.rec RatQ.zero (fun _ acc => RatQ.add acc (Quotient.mk preRatSetoid a)) m)
            (Quotient.mk preRatSetoid a) = _
        rw [ih]
        apply Quotient.sound
        change PreRat.equiv (RatQ.addPre ⟨(m : Int) * a.num, a.den, a.den_pos⟩ a)
          ⟨((m + 1 : Nat) : Int) * a.num, a.den, a.den_pos⟩
        unfold PreRat.equiv RatQ.addPre
        dsimp only
        rw [Int.natCast_mul]
        have h1 : ((m + 1 : Nat) : Int) = (m : Int) + 1 := by omega
        rw [h1, Int.add_mul (a := (m : Int)), Int.one_mul, Int.add_mul]
        have t1 : (m : Int) * a.num * (a.den : Int) * (a.den : Int)
            = (m : Int) * a.num * ((a.den : Int) * (a.den : Int)) := by ac_rfl
        have t2 : a.num * (a.den : Int) * (a.den : Int)
            = a.num * ((a.den : Int) * (a.den : Int)) := by ac_rfl
        rw [t1, t2, ← Int.add_mul]
    have h' : RatQ.le RatQ.zero (Quotient.mk preRatSetoid ⟨(n : Int) * a.num, a.den, a.den_pos⟩) := by
      rw [← hrec n]; exact h
    change RatQ.lePre ⟨0, 1, Nat.zero_lt_one⟩ a
    change RatQ.lePre ⟨0, 1, Nat.zero_lt_one⟩ ⟨(n : Int) * a.num, a.den, a.den_pos⟩ at h'
    unfold RatQ.lePre at h' ⊢
    dsimp only at h' ⊢
    simp only [Int.zero_mul, Int.natCast_one, Int.mul_one] at h' ⊢
    cases Int.le_total 0 a.num with
    | inl ha => exact ha
    | inr ha =>
      by_cases ha0 : a.num = 0
      · rw [ha0]; exact Int.le_refl 0
      · have hneg : a.num ≤ -1 := by omega
        have hn1 : (0 : Int) ≤ (n : Int) := by omega
        have hle1 : (n : Int) * a.num ≤ (n : Int) * (-1) :=
          Int.mul_le_mul_of_nonneg_left hneg hn1
        have h2 : (n : Int) * (-1) = -(n : Int) := by omega
        omega

/-- Linked Region III box certificate binding exact rational domain bounds `(x0, x1) × (s0, s1)`
directly to the compressed integer 2D Bernstein matrix `mat` and column degree `dy`. -/
structure Reg3BoxCert where
  x0 : Q
  x1 : Q
  s0 : Q
  s1 : Q
  dy : Nat
  mat : List Poly1

/-- Contiguous exact-rational domain tiling predicate over a linked list of `Reg3BoxCert` records:
verifies positive denominators (`Q.validB`) on all endpoints, `0 < sMax`, non-emptiness, exact start
`xMin`, contiguous strictly increasing `x0 < x1` ending at `xMax`, and `[0, sMax]` vertical coverage
on every box. -/
def checkReg3DomainTiling (xMin xMax sMax : Q) (bs : List Reg3BoxCert) : Bool :=
  xMin.validB && xMax.validB && sMax.validB && Q.ltB (Q.ofNat 0) sMax &&
  match bs with
  | [] => false
  | b0 :: rest =>
    b0.x0.validB && b0.x1.validB && b0.s0.validB && b0.s1.validB &&
    Q.eqB b0.x0 xMin && Q.ltB b0.x0 b0.x1 &&
    Q.eqB b0.s0 (Q.ofNat 0) && Q.eqB b0.s1 sMax &&
    let rec go (prevX : Q) : List Reg3BoxCert → Bool
      | [] => Q.eqB prevX xMax
      | b :: bs =>
        b.x0.validB && b.x1.validB && b.s0.validB && b.s1.validB &&
        Q.eqB b.x0 prevX && Q.ltB b.x0 b.x1 &&
        Q.eqB b.s0 (Q.ofNat 0) && Q.eqB b.s1 sMax &&
        go b.x1 bs
    go b0.x1 rest

end EftGrav4DStripped1Loop
