import SphincsProof.Security
import SphincsProof.ExpPoly

/-!
# SPHINCS+ FORS

...as an instance of the general formula.

We use two facts so that `exp_poly_binomial_closed` specializes to SPHINCS+ FORS:

* `p_select_eq_binom_pmf` - the count `γ` of the `q_s` signatures whose
  randomness hits the selected FORS address is binomially distributed.
* `dark_side_exp_poly` - `DarkSide_γ^k = (1 - (1 - 2^(-a))^γ)^k` is an exponential
  polynomial in `γ` with bases `(1 - 2^(-a))^i` and coefficients `(k choose i) · (-1)^i`.

Their consequence is the `sigma_ext_eq_closed` theorem: The sum
`∑ γ in range (q + 1), dark_side a k γ * p_select h q γ` equals the closed
form, derived from the general formula rather than by hand.
-/

namespace SphincsProof

/--
The PMF of the count `γ` of the `q_s` signatures whose randomness hits the
FORS address under attack is the binomial PMF at `p = 2^(-h)`.
-/
theorem p_select_eq_binom_pmf (h q γ : Nat) : p_select h q γ = binom_pmf (p2 h) q γ := rfl

/--
The dark-side factor is an exponential polynomial in `γ`: expanding
`(1 - x^γ)^k` with the binomial theorem gives mode bases `z i = x^i` and
coefficients `c i = (k choose i) · (-1)^i`.
-/
theorem dark_side_exp_poly (a k γ : Nat)
    : dark_side a k γ
      = ∑ i in range (k + 1),
          (choose k i : Rat) * (-1 : Rat) ^ i * ((1 - p2 a) ^ i) ^ γ := by
  unfold dark_side
  rw [show 1 - (1 - p2 a) ^ γ = 1 + - (1 - p2 a) ^ γ by grind,
    binomial_theorem 1 (- (1 - p2 a) ^ γ) k]
  refine sum_rat_congr (fun i _ => ?_)
  have hneg : (- (1 - p2 a) ^ γ) ^ i = (-1 : Rat) ^ i * ((1 - p2 a) ^ i) ^ γ := by
    rw [neg_pow, ← pow_mul, ← pow_mul, Nat.mul_comm γ i]
  rw [one_pow, hneg, Rat.mul_one, Rat.mul_assoc]

/--
The sum `∑ γ in range (q + 1), dark_side a k γ * p_select h q γ` equals the
closed formula, for all `k` (including the degenerate `k = 0`): the general
formula applied to the DarkSide exponential polynomial, with `p = 2^(-h)`
and one coefficient layer.
-/
theorem sigma_ext_eq_closed (a k h q : Nat)
    : ∑ γ in range (q + 1), dark_side a k γ * p_select h q γ = fors_closed a k h q := by
  have hstep (γ : Nat) (_ : γ < q + 1)
      : dark_side a k γ * p_select h q γ
        = binom_pmf (p2 h) q γ
          * ∑ i in range (k + 1),
              (choose k i : Rat) * (-1 : Rat) ^ i * ((1 - p2 a) ^ i) ^ γ := by
    rw [p_select_eq_binom_pmf, dark_side_exp_poly]
    exact Rat.mul_comm _ _
  rw [sum_rat_congr hstep,
    exp_poly_zero_layer (p2 h) (k + 1) q
      (fun i => (choose k i : Rat) * (-1 : Rat) ^ i)
      (fun i => (1 - p2 a) ^ i)]
  refine sum_rat_congr (fun i _ => ?_)
  rw [fors_base_eq_mul]
  congr 1
  grind

end SphincsProof
