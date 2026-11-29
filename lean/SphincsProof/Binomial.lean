/-!
# The binomial theorem over `Rat`

`(x + y) ^ n = ∑ k in range (n + 1), (choose n k : Rat) * x ^ (n - k) * y ^ k`

Binomial coefficients are built from Pascal's rule (core has no `Nat.choose`),
and finite sums by a rational `sum_rat` (core has no `Finset` sums). The theorem
is stated over `Rat` rather than `Nat` because the coefficient ring must carry
subtraction and fractions; exponents stay natural. Ring arithmetic is closed by
`grind`, using core's `Lean.Grind.Field Rat` instance; reassociation of sums is
handled by `ac_rfl`.
-/

namespace SphincsProof

/-! ## Binomial coefficients -/

/-- Number of `k`-element subsets of an `n`-element set, via Pascal's rule. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

/-- Choosing zero elements gives one subset. -/
theorem choose_zero_right (n : Nat) : choose n 0 = 1 := by cases n <;> rfl

/-- Pascal's rule: `choose (n+1) (k+1) = choose n k + choose n (k+1)`. -/
theorem choose_succ_succ (n k : Nat) : choose (n + 1) (k + 1) = choose n k + choose n (k + 1) := rfl

/-- A binomial coefficient is zero when the lower index exceeds the upper. -/
theorem choose_eq_zero_of_lt {n k : Nat} (h : n < k) : choose n k = 0 := by
  induction n generalizing k with
  | zero => cases k <;> simp_all [choose]
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k => rw [choose_succ_succ, ih (by omega), ih (by omega)]

/-- `choose n n` is one. -/
theorem choose_self (n : Nat) : choose n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [choose_succ_succ, ih, choose_eq_zero_of_lt (Nat.lt_succ_self n), Nat.add_zero]

/-- `choose (n + 1) (n + 1)` is one. -/
theorem choose_succ_self (n : Nat) : choose (n + 1) (n + 1) = 1 := choose_self (n + 1)

/-! ## Finite rational sums -/

/-- `sum_rat n f` is the rational sum `f 0 + f 1 + … + f (n - 1)`. -/
def sum_rat (n : Nat) (f : Nat → Rat) : Rat :=
  match n with
  | 0 => 0
  | n + 1 => sum_rat n f + f n

/--
Notation for `sum_rat`: `∑ i in range n, f i` is the finite sum
`f 0 + f 1 + … + f (n - 1)` over `i = 0 … n - 1` (exclusive upper bound,
as with `Finset.range` in Mathlib). A `_` binder is allowed for constant
terms: `∑ _ in range n, c`.
-/
syntax "∑ " ident " in " "range " term ", " term:60 : term
syntax "∑ " "_ " " in " "range " term ", " term:60 : term
macro_rules
  | `(term| ∑ $i:ident in range $n:term, $b:term) => `(sum_rat $n (fun $i => $b))
macro "∑ " "_ " " in " "range " n:term ", " b:term:60 : term => `(sum_rat $n (fun _ => $b))

/-- The empty sum is zero. -/
theorem sum_rat_zero (f : Nat → Rat) : sum_rat 0 f = 0 := rfl

/-- Peel off the last term. -/
theorem sum_rat_succ (n : Nat) (f : Nat → Rat)
    : ∑ i in range (n + 1), f i = (∑ i in range n, f i) + f n :=
  rfl

/-- A sum of zero terms is zero. -/
theorem sum_rat_zero_fun (n : Nat) : ∑ _ in range n, 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum_rat_succ, ih, Rat.add_zero]

/-- Pointwise equal terms give equal sums. -/
theorem sum_rat_congr {n : Nat} {f g : Nat → Rat} (h : ∀ k, k < n → f k = g k)
    : ∑ i in range n, f i = ∑ i in range n, g i := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sum_rat_succ, ih fun k hk => h k (by omega), h n (by omega)]

/-- A left constant factors out of a sum. -/
theorem sum_rat_mul_const (n : Nat) (f : Nat → Rat) (c : Rat)
    : ∑ i in range n, c * f i = c * ∑ i in range n, f i := by
  induction n with
  | zero => simp only [sum_rat_zero, Rat.mul_zero]
  | succ n ih =>
    simp only [sum_rat_succ]
    rw [ih, Rat.mul_add]

/-- A sum of pointwise sums splits into two sums. -/
theorem sum_rat_add (n : Nat) (f g : Nat → Rat)
    : ∑ i in range n, f i + g i = (∑ i in range n, f i) + (∑ i in range n, g i) := by
  induction n with
  | zero => simp only [sum_rat_zero, Rat.zero_add]
  | succ n ih =>
    simp only [sum_rat_succ]
    rw [ih]
    ac_rfl

/-- Peel off the first term. -/
theorem sum_rat_shift (n : Nat) (f : Nat → Rat)
    : ∑ i in range (n + 1), f i = f 0 + ∑ i in range n, f (i + 1) := by
  induction n with
  | zero => simp only [sum_rat_succ, sum_rat_zero, Rat.zero_add, Rat.add_zero]
  | succ n ih =>
    simp only [sum_rat_succ (n + 1) f, sum_rat_succ n (fun k => f (k + 1))]
    rw [ih, Rat.add_assoc]

/-- A sum of zero terms is zero. -/
theorem sum_rat_zero_of_zero (n : Nat) (f : Nat → Rat) (h : ∀ k, k < n → f k = 0)
    : ∑ i in range n, f i = 0 := by
  exact (sum_rat_congr fun k hk => h k hk).trans (sum_rat_zero_fun n)

/-- Dropping a zero first term and reindexing recovers the full sum. -/
theorem sum_rat_shift_back (F : Nat → Rat) (n : Nat) (hF : F 0 = 0)
    : ∑ i in range n, F (i + 1) = ∑ i in range (n + 1), F i := by
  rw [sum_rat_shift, hF, Rat.zero_add]

/-- Dropping a zero last term recovers the shorter sum. -/
theorem sum_rat_drop_last (F : Nat → Rat) (n : Nat) (hF : F (n + 1) = 0)
    : ∑ i in range (n + 2), F i = ∑ i in range (n + 1), F i := by
  rw [sum_rat_succ (n + 1) F, hF, Rat.add_zero]

/-- Interchanging two finite sums (Fubini for `sum_rat`). -/
theorem sum_rat_fubini (m n : Nat) (f : Nat → Nat → Rat)
    : ∑ γ in range m, ∑ i in range n, f γ i = ∑ i in range n, ∑ γ in range m, f γ i := by
  induction m with
  | zero =>
    calc
      ∑ γ in range 0, ∑ i in range n, f γ i
        = 0 := sum_rat_zero _
      _ = ∑ i in range n, ∑ γ in range 0, f γ i := by
        rw [sum_rat_congr (fun i _ => sum_rat_zero (fun γ => f γ i)), sum_rat_zero_fun]
  | succ m ih =>
    rw [sum_rat_succ, ih, ← sum_rat_add,
      sum_rat_congr (fun i _ => (sum_rat_succ m (fun γ => f γ i)).symm)]

/-!
## Power laws

`grind` handles the ring arithmetic but not power laws with symbolic
exponents, so each is proved by induction on the exponent.
-/

/-- One to any power is one. -/
theorem one_pow (n : Nat) : (1 : Rat) ^ n = 1 := by
  induction n with
  | zero => exact Rat.pow_zero 1
  | succ n ih => rw [Rat.pow_succ, ih, Rat.mul_one]

/-- Zero to a positive power is zero. -/
theorem zero_pow (n : Nat) (hn : n ≠ 0) : (0 : Rat) ^ n = 0 := by
  cases n with
  | zero => exact absurd rfl hn
  | succ n => rw [Rat.pow_succ, Rat.mul_zero]

/-- Exponents add when powers multiply. -/
theorem pow_add (x : Rat) (m n : Nat) : x ^ (m + n) = x ^ m * x ^ n := by
  induction n with
  | zero => rw [Nat.add_zero, Rat.pow_zero, Rat.mul_one]
  | succ n ih => rw [Nat.add_succ, Rat.pow_succ, ih, Rat.pow_succ, Rat.mul_assoc]

/-- Powers compose by multiplying exponents. -/
theorem pow_mul (x : Rat) (m n : Nat) : x ^ (m * n) = (x ^ m) ^ n := by
  induction n with
  | zero => rw [Nat.mul_zero, Rat.pow_zero, Rat.pow_zero]
  | succ n ih => rw [Nat.mul_succ, pow_add x (m * n) m, ih, Rat.pow_succ]

/-- A product raised to a power is the product of powers. -/
theorem mul_pow (x y : Rat) (n : Nat) : (x * y) ^ n = x ^ n * y ^ n := by
  induction n with
  | zero => rw [Rat.pow_zero, Rat.pow_zero, Rat.pow_zero, Rat.one_mul]
  | succ n ih =>
    rw [Rat.pow_succ, Rat.pow_succ, Rat.pow_succ, ih]
    grind

/-- A negation raised to a power factors as `(-1)^n · x^n`. -/
theorem neg_pow (x : Rat) (n : Nat) : (-x) ^ n = (-1 : Rat) ^ n * x ^ n := by
  induction n with
  | zero => rw [Rat.pow_zero, Rat.pow_zero, Rat.pow_zero, Rat.one_mul]
  | succ n ih =>
    rw [Rat.pow_succ, Rat.pow_succ, Rat.pow_succ, ih]
    grind

/-- Multiplication by the base advances the exponent by one. -/
theorem mul_pow_succ (x : Rat) (m : Nat) : x * x ^ m = x ^ (m + 1) := by
  rw [Rat.mul_comm, Rat.pow_succ]

/-- The natural-number one casts to the rational one. -/
theorem natCast_one : ((1 : Nat) : Rat) = 1 := rfl

/--
**The binomial theorem over `Rat`**: `(x + y) ^ n` expands as a sum
weighted by the binomial coefficients `choose n k`, cast into `Rat`.
-/
theorem binomial_theorem (x y : Rat)
    : ∀ n : Nat, (x + y) ^ n = ∑ k in range (n + 1), (choose n k : Rat) * x ^ (n - k) * y ^ k := by
  intro n
  induction n with
  | zero => simp [choose, sum_rat, Rat.zero_add]
  | succ n ih =>
    let t := fun k => (choose n k : Rat) * x ^ (n - k) * y ^ k
    let u := fun k => (choose (n + 1) k : Rat) * x ^ (n + 1 - k) * y ^ k
    have shift_x (k : Nat) (hk : k < n)
        : x * t (k + 1) = (choose n (k + 1) : Rat) * x ^ (n - k) * y ^ (k + 1) := by
      dsimp [t]
      have hp : x * x ^ (n - (k + 1)) = x ^ (n - k) := by
        rw [mul_pow_succ]
        congr 1
        omega
      grind
    have shift_y (k : Nat) (_ : k < n)
        : y * t k = (choose n k : Rat) * x ^ (n - k) * y ^ (k + 1) := by
      dsimp [t]
      have hp : y * y ^ k = y ^ (k + 1) := by rw [mul_pow_succ]
      grind
    have pascal_step (k : Nat) (hk : k < n)
        : u (k + 1) = (choose n k : Rat) * x ^ (n - k) * y ^ (k + 1)
            + (choose n (k + 1) : Rat) * x ^ (n - k) * y ^ (k + 1) := by
      dsimp [u]
      have e : n + 1 - (k + 1) = n - k := by omega
      rw [choose_succ_succ, e, Rat.natCast_add]
      grind
    change (x + y) ^ (n + 1) = ∑ k in range (n + 2), u k
    rw [← mul_pow_succ (x + y) n, ih, Rat.add_mul]
    change x * (∑ k in range (n + 1), t k) + y * (∑ k in range (n + 1), t k)
      = ∑ k in range (n + 2), u k
    rw [← sum_rat_mul_const (n + 1) t x, ← sum_rat_mul_const (n + 1) t y]
    rw [sum_rat_shift n (fun k => x * t k), sum_rat_succ n (fun k => y * t k)]
    rw [sum_rat_congr shift_x, sum_rat_congr shift_y]
    have hx0 : x * t 0 = x ^ (n + 1) := by
      dsimp [t]
      simp [choose_zero_right, mul_pow_succ]
    have hyn : y * t n = y ^ (n + 1) := by
      dsimp [t]
      simp [choose_self, mul_pow_succ]
    rw [hx0, hyn, sum_rat_succ (n + 1) u, sum_rat_shift n u]
    have hu0 : u 0 = x ^ (n + 1) := by dsimp [u]; simp [choose_zero_right]
    have hun : u (n + 1) = y ^ (n + 1) := by dsimp [u]; simp [choose_succ_self]
    rw [hu0, hun, sum_rat_congr pascal_step, sum_rat_add]
    ac_rfl

end SphincsProof
