import SphincsProof.Binomial

/-!
# SPHINCS+ FORS security

The major definitions:

* `sigma_naive` - the naive `q_s`-term probability sum.
* `fors_closed` - the `k + 1`-term closed form.

The main result is `sigma_naive_eq_extended` - adjoining the `γ = 0` term
(which vanishes for `k ≥ 1`) gives the extended sum that the derivation in
`SphincsProof.Instance` equates to `fors_closed`.

The FORS Security Formula `fors_closed_eq_sigma_naive` is assembled from this
in `SphincsProof.Theorem`.

Parameters:

* `a` : height of each of the `k` FORS trees (`2^a` leaves per tree)
* `k` : number of FORS trees
* `h` : height of the SPHINCS+ hypertree
* `q` : number of signatures issued under the key (`q_s` in SPHINCS+)

All probabilities are rational; `2^(-n)` is represented by `p2 n`.
-/

namespace SphincsProof

/-- `2^(-n)` as a rational number. -/
def p2 (n : Nat) : Rat := 1 / (2 : Rat) ^ n

/--
The probability that all `k` FORS trees have revealed a target leaf,
given that exactly `γ` of the `q_s` signatures issued under the key hit the
attacked FORS address: `(1 - (1 - 2^(-a))^γ)^k`.
-/
def dark_side (a k γ : Nat) : Rat := (1 - (1 - p2 a) ^ γ) ^ k

/--
The binomial PMF for exactly `γ` of the `q_s` signatures issued under the key
to hit the FORS address under attack, each with probability `2^(-h)`.
-/
def p_select (h q γ : Nat) : Rat := (choose q γ : Rat) * (1 - p2 h) ^ (q - γ) * p2 h ^ γ

/--
The base of the `i`-th term of the closed form,
`1 - (1 - (1 - 2^(-a))^i) / 2^h`.
-/
def fors_base (a h i : Nat) : Rat := 1 - (1 - (1 - p2 a) ^ i) / (2 : Rat) ^ h

/-- Rewrite the closed-form base with the hit probability `p2 h`. -/
theorem fors_base_eq_mul (a h i : Nat) : fors_base a h i = 1 - p2 h * (1 - (1 - p2 a) ^ i) := by
  unfold fors_base p2
  grind

/--
The naive sum `∑_{γ=1}^{q_s} dark_side a k γ · p_select h q γ`, written
with a `γ + 1` shift so that the sum ranges over `γ = 0 … q_s - 1`.
-/
def sigma_naive (a k h q : Nat) : Rat :=
  ∑ γ in range q, dark_side a k (γ + 1) * p_select h q (γ + 1)

/-- The closed form `∑_{i=0}^{k} (k choose i) · (-1)^i · (1 - (1 - (1 - 2^(-a))^i) / 2^h)^{q_s}`. -/
def fors_closed (a k h q : Nat) : Rat :=
  ∑ i in range (k + 1), (choose k i : Rat) * (-1 : Rat) ^ i * fors_base a h i ^ q

/--
Extending the naive sum by a `γ = 0` term: for `k ≥ 1` the added term is
`dark_side a k 0 · p_select h q 0 = 0^k · … = 0`.
-/
theorem sigma_naive_eq_extended (a k h q : Nat) (hk : 0 < k)
    : sigma_naive a k h q = ∑ γ in range (q + 1), dark_side a k γ * p_select h q γ := by
  unfold sigma_naive
  refine sum_rat_shift_back (fun γ => dark_side a k γ * p_select h q γ) q ?_
  simp only [dark_side, Rat.pow_zero, Rat.sub_self, zero_pow k (Nat.ne_of_gt hk), Rat.zero_mul]

end SphincsProof
