import SphincsProof.Binomial

/-!
# Exponential-polynomial forgery probabilities

The expectation of a function of `X ~ Binomial(q, p)` under the binomial PMF
`binom_pmf p q γ = (q choose γ) · (1-p)^(q-γ) · p^γ` admits a closed form whenever
the function is an *exponential polynomial*: a sum of terms, each a polynomial
in γ written in the binomial basis (`c i j · (γ choose j)`) times an exponential
`z i ^ γ`. The heart of the computation is the partial-PGF identity
`choose_moment`:

`E[(X choose j) · z^X] = (q choose j) · (p·z)^j · (1 - p + p·z)^(q - j)`

proved by induction on `q` through the binomial PMF recursion `binom_pmf_succ`
and Pascal's rule.
-/

namespace SphincsProof

/-! ## The binomial PMF -/

/-- The binomial PMF `(q choose γ) · (1-p)^(q-γ) · p^γ` for `X ~ Binomial(q, p)`. -/
def binom_pmf (p : Rat) (q γ : Nat) : Rat := (choose q γ : Rat) * (1 - p) ^ (q - γ) * p ^ γ

/-- The algebraic identity closing the induction step of `choose_moment` for `j < q`. -/
theorem moment_step_identity (p z : Rat) (q j : Nat) (hjq : j < q)
    : p * z * ((choose q j : Rat) * (p * z) ^ j * (1 - p + p * z) ^ (q - j))
        + p * z * ((choose q (j + 1) : Rat) * (p * z) ^ (j + 1) * (1 - p + p * z) ^ (q - (j + 1)))
        + (1 - p) * ((choose q (j + 1) : Rat) * (p * z) ^ (j + 1) * (1 - p + p * z) ^ (q - (j + 1)))
      = (↑(choose q j + choose q (j + 1)) * (p * z) ^ (j + 1)
        * (1 - p + p * z) ^ (q + 1 - (j + 1))) := by
  have hE1 : q + 1 - (j + 1) = q - j := by omega
  have hE2 : q - (j + 1) + 1 = q - j := by omega
  simp only [hE1, Rat.natCast_add, ← hE2, Rat.pow_succ]
  grind

/--
Pascal's rule propagated through the PMF: shifting both the signature count
and the hit count up by one splits the PMF into the "hit" and "miss" branches.
-/
theorem binom_pmf_succ (p : Rat) (q δ : Nat)
    : binom_pmf p (q + 1) (δ + 1) = p * binom_pmf p q δ + (1 - p) * binom_pmf p q (δ + 1) := by
  unfold binom_pmf
  rw [choose_succ_succ q δ]
  by_cases h : δ < q
  · have h1 : q + 1 - (δ + 1) = q - δ := by omega
    have h2 : q - δ = (q - (δ + 1)) + 1 := by omega
    rw [h1, h2, Rat.pow_succ p δ, Rat.pow_succ (1 - p) (q - (δ + 1))]
    grind
  · have h1 : choose q (δ + 1) = 0 := choose_eq_zero_of_lt (by omega : q < δ + 1)
    have h2 : q + 1 - (δ + 1) = q - δ := by omega
    have h3 : q - δ = 0 := by omega
    rw [h1, Nat.add_zero, h2, h3, Rat.pow_succ p δ, Rat.pow_zero]
    grind

/-! ## Sum utilities -/

/--
Linearity of the sum: a weight on an inner sum distributes over it, and
the two sums commute (Fubini).
-/
theorem sum_rat_distribute (N M : Nat) (w : Nat → Rat) (F : Nat → Nat → Rat)
    : ∑ γ in range N, w γ * ∑ i in range M, F γ i
      = ∑ i in range M, ∑ γ in range N, w γ * F γ i := by
  rw [sum_rat_congr (fun γ _ => (sum_rat_mul_const M (fun i => F γ i) (w γ)).symm),
    sum_rat_fubini N M (fun γ i => w γ * F γ i)]

/-! ## The partial PGF identity -/

/--
**Partial PGF identity.** For `X ~ Binomial(q, p)` and any `z`,
`E[(X choose j) · z^X] = (q choose j) · (p·z)^j · (1 - p + p·z)^(q - j)`.
-/
theorem choose_moment (p z : Rat)
    : ∀ (q j : Nat),
      ∑ γ in range (q + 1), binom_pmf p q γ * ((choose γ j : Rat) * z ^ γ)
        = (choose q j : Rat) * (p * z) ^ j * (1 - p + p * z) ^ (q - j) := by
  intro q
  induction q with
  | zero =>
    intro j
    cases j <;> simp [binom_pmf, sum_rat, choose, Rat.zero_add, Rat.mul_one]
  | succ q ih =>
    intro j
    cases j with
    | zero =>
      -- (γ choose 0) = 1, so the moment reduces to the plain PGF E[z^X].
      have hz (γ : Nat) : binom_pmf p (q + 1) γ * ((choose γ 0 : Rat) * z ^ γ)
              = (choose (q + 1) γ : Rat) * (1 - p) ^ (q + 1 - γ) * (p * z) ^ γ := by
        simp only [binom_pmf, choose_zero_right, natCast_one]
        rw [mul_pow]
        grind
      rw [sum_rat_congr (fun γ _ => hz γ)]
      simpa [choose_zero_right] using (binomial_theorem (1 - p) (p * z) (q + 1)).symm
    | succ j =>
      by_cases hjq : q < j
      · -- j > q: every term carries a vanishing binomial coefficient.
        have hterm (γ : Nat) (_ : γ < q + 2)
            : binom_pmf p (q + 1) γ * ((choose γ (j + 1) : Rat) * z ^ γ) = 0 := by
          simp [binom_pmf, choose_eq_zero_of_lt (by omega : γ < j + 1)]
        rw [sum_rat_zero_of_zero (q + 2) _ hterm,
          choose_eq_zero_of_lt (by omega : q + 1 < j + 1)]
        simp
      · by_cases hqj : q = j
        · -- j = q: only the last term survives, on both sides.
          subst j
          have hterm (γ : Nat) (_ : γ < q + 1)
              : binom_pmf p (q + 1) γ * ((choose γ (q + 1) : Rat) * z ^ γ) = 0 := by
            simp [binom_pmf, choose_eq_zero_of_lt (by omega : γ < q + 1)]
          have hlast : binom_pmf p (q + 1) (q + 1)
                * ((choose (q + 1) (q + 1) : Rat) * z ^ (q + 1)) = (p * z) ^ (q + 1) := by
            simp [binom_pmf, choose_self, mul_pow]
          rw [sum_rat_succ (q + 1), sum_rat_zero_of_zero (q + 1) _ hterm, hlast]
          simp [choose_self, Rat.zero_add]
        · -- j < q: Pascal's rule and the two induction hypotheses.
          have hlt : j < q := by omega
          let G := fun γ => binom_pmf p (q + 1) γ * ((choose γ (j + 1) : Rat) * z ^ γ)
          let F := fun γ => binom_pmf p q γ * ((choose γ (j + 1) : Rat) * z ^ γ)
          have hG0 : G 0 = 0 := by
            simp [G, binom_pmf, choose_eq_zero_of_lt (Nat.zero_lt_succ j)]
          have hF0 : F 0 = 0 := by
            simp [F, binom_pmf, choose_eq_zero_of_lt (Nat.zero_lt_succ j)]
          have hFlast : F (q + 1) = 0 := by
            simp [F, binom_pmf, choose_eq_zero_of_lt (by omega : q < q + 1)]
          have pmf_step (δ : Nat) : G (δ + 1)
              = p * z * (binom_pmf p q δ * ((choose δ j : Rat) * z ^ δ))
                + p * z * F δ + (1 - p) * F (δ + 1) := by
            dsimp [G, F]
            rw [binom_pmf_succ, choose_succ_succ δ j, ← mul_pow_succ]
            grind
          change ∑ γ in range (q + 2), G γ
            = (choose (q + 1) (j + 1) : Rat) * (p * z) ^ (j + 1)
                * (1 - p + p * z) ^ (q + 1 - (j + 1))
          rw [sum_rat_shift (q + 1) G, hG0, Rat.zero_add,
            sum_rat_congr (fun δ _ => pmf_step δ), sum_rat_add, sum_rat_add,
            sum_rat_mul_const, sum_rat_mul_const, sum_rat_mul_const,
            sum_rat_shift_back F (q + 1) hF0, sum_rat_drop_last F q hFlast,
            ih j, ih (j + 1), choose_succ_succ q j]
          exact moment_step_identity p z q j hlt

/-- The partial PGF identity with an arbitrary constant coefficient. -/
theorem choose_moment_mul_const (p c z : Rat) (q j : Nat)
    : ∑ γ in range (q + 1), binom_pmf p q γ * (c * ((choose γ j : Rat) * z ^ γ))
      = c * ((choose q j : Rat) * (p * z) ^ j * (1 - p + p * z) ^ (q - j)) := by
  have hre (γ : Nat) (_ : γ < q + 1)
      : binom_pmf p q γ * (c * ((choose γ j : Rat) * z ^ γ))
        = c * (binom_pmf p q γ * ((choose γ j : Rat) * z ^ γ)) := by
    grind
  rw [sum_rat_congr hre, sum_rat_mul_const, choose_moment p z q j]

/--
The single-layer case of the general formula: every degree bound is
zero, i.e. coefficients `c i` with no binomial-coefficient factor. The
workhorse for instances whose forgery factor is a plain exponential sum
`∑ i in range m, c i · (z i)^γ`.
-/
theorem exp_poly_zero_layer (p : Rat) (m q : Nat) (c : Nat → Rat) (z : Nat → Rat)
    : ∑ γ in range (q + 1), binom_pmf p q γ * ∑ i in range m, c i * (z i) ^ γ
      = ∑ i in range m, c i * (1 - p + p * z i) ^ q := by
  rw [sum_rat_distribute]
  refine sum_rat_congr (fun i _ => ?_)
  simpa [choose_zero_right] using (choose_moment_mul_const p (c i) (z i) q 0)

end SphincsProof
