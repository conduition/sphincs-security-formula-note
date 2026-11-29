import SphincsProof.Security
import SphincsProof.ExpPoly
import SphincsProof.Instance

/-!
# The security formulas

**The general formula.** For *any* generic FTS scheme whose per-signature
forgery factor is an exponential polynomial in γ, the number of signatures
issued under the key, the naive binomial sum admits an exact closed form
(`exp_poly_binomial_closed`).

**The SPHINCS+ instance.** FORS forgery in SPHINCS+ satisfies the hypothesis:
the signature-hit count is binomially distributed and the all-trees-miss
factor is an exponential polynomial (both shown in `SphincsProof.Instance`).
Consequently the naive `q_s`-term probability sum `sigma_naive` equals the
`k + 1`-term closed form `fors_closed` exactly, for every parameter set with
`k ≥ 1` (`fors_closed_eq_sigma_naive`).
-/

namespace SphincsProof

/--
**Generalized security formula.** Let a generic FTS scheme's per-signature
forgery factor be an exponential polynomial in γ, the number of signatures
issued under the key,

    g γ = ∑_{i < m} ∑_{j ≤ d i} c i j · (γ choose j) · (z i)^γ,

with degree bounds `d : Nat → Nat`, bases `z : Nat → Rat` and rational
coefficients `c : Nat → Nat → Rat`. Then the expected forgery probability
over γ ~ Binomial(q_s, p),

    ∑_{γ = 0}^{q_s} P(γ) · g γ,

has the closed form

    ∑_{i < m} ∑_{j ≤ d i} c i j · (q_s choose j) · (p·z i)^j · (1 - p + p·z i)^(q_s - j).

Both sides are exact for every coefficient family: no structure of `c` or `z`
is used beyond the linearity of expectation and the partial PGF identity
`E[(X choose j) · z^X] = (q choose j) · (p·z)^j · (1 - p + p·z)^(q - j)`.
-/
theorem exp_poly_binomial_closed
    (p : Rat) (m q : Nat) (d : Nat → Nat) (c : Nat → Nat → Rat) (z : Nat → Rat)
    : ∑ γ in range (q + 1), binom_pmf p q γ
          * ∑ i in range m, ∑ j in range (d i + 1), c i j * ((choose γ j : Rat) * (z i) ^ γ)
      = ∑ i in range m, ∑ j in range (d i + 1),
        c i j * ((choose q j : Rat) * (p * z i) ^ j * (1 - p + p * z i) ^ (q - j)) := by
  rw [sum_rat_distribute]
  refine sum_rat_congr (fun i _ => ?_)
  rw [sum_rat_distribute]
  refine sum_rat_congr (fun j _ => ?_)
  exact choose_moment_mul_const p (c i j) (z i) q j

/--
**FORS Security Formula.** The naive forgery sum, over γ = 1 … q_s,

    ∑_{γ = 1}^{q_s} (1 - (1 - 1/2^a)^γ)^k · (q_s choose γ) · (1 - 1/2^h)^(q_s - γ) · (1/2^h)^γ

equals the closed form, over i = 0 … k,

    ∑_{i = 0}^{k} (k choose i) · (-1)^i · (1 - (1 - (1 - 1/2^a)^i) / 2^h)^(q_s).

Derived by the generalized security formula: `SphincsProof.Instance` shows
that SPHINCS+ FORS meets its hypothesis.
-/
theorem fors_closed_eq_sigma_naive (a k h q : Nat) (hk : 0 < k)
    : ∑ γ in range q, (1 - (1 - 1 / (2 : Rat) ^ a) ^ (γ + 1)) ^ k
          * ((choose q (γ + 1) : Rat) * (1 - 1 / (2 : Rat) ^ h) ^ (q - (γ + 1))
                * (1 / (2 : Rat) ^ h) ^ (γ + 1))
      = ∑ i in range (k + 1), (choose k i : Rat) * (-1 : Rat) ^ i
            * (1 - (1 - (1 - 1 / (2 : Rat) ^ a) ^ i) / (2 : Rat) ^ h) ^ q := by
  show sigma_naive a k h q = fors_closed a k h q
  rw [sigma_naive_eq_extended a k h q hk, sigma_ext_eq_closed]

-- Sanity checks: both sums are evaluated exactly, and the `native_decide` is
-- confined to these examples.
example : sigma_naive 1 2 1 3 = fors_closed 1 2 1 3 := by native_decide

-- SLH-DSA-128s FORS and hypertree parameters (a = 12, k = 14, h = 63), with
-- q_s reduced to 10: at the real q_s = 2^64 neither sum is exactly evaluable.
example : sigma_naive 12 14 63 10 = fors_closed 12 14 63 10 := by native_decide

-- A small parameter set from the comparison script (a = 24, k = 6, h = 22),
-- with q_s reduced from 2^24 to 8.
example : sigma_naive 24 6 22 8 = fors_closed 24 6 22 8 := by native_decide

#print axioms fors_closed_eq_sigma_naive
#print axioms exp_poly_binomial_closed

end SphincsProof
