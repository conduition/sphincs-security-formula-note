# SPHINCS+ Security Formula Note

A note deriving an exact formula for the generic security of SPHINCS+.

Install dependencies:
```sh
$ apt install -y texlive texlive-latex-extra make
```

Build the PDF:
```sh
$ make
```

## Lean formalization

[The `lean` folder](./lean) contains a Lean 4 formalization, built from the Lean core library v4.36.0 only (no Mathlib). Its main results:

- [`SphincsProof.exp_poly_binomial_closed`](./lean/SphincsProof/Theorem.lean) proves that any generic FTS scheme whose per-signature forgery factor is an exponential polynomial in the number γ of issued signatures admits an exact closed-form security formula.
- [`SphincsProof.fors_closed_eq_sigma_naive`](./lean/SphincsProof/Theorem.lean) derives the SPHINCS+ FORS closed formula (`eq:fors-closed` in the note) as an exact restatement of the naive sum (`eq:sigma-naive`) from the SPHINCS+ paper (BHK+19), for every parameter set with at least one FORS tree, as an instance of the general formula (wiring in `SphincsProof.Instance`).

Two further results extend the formula beyond a binomial reuse count:

- [`SphincsProof.exp_poly_closed_of_law`](./lean/SphincsProof/Law.lean) states the general formula for any finite law of the reuse count, in terms of its binomial-moment sums; `choose_mgf_eq_pgf_deriv` identifies those with the derivatives of the law's probability generating function, and `fors_closed_of_law` shows that FORS needs only the generating function itself. The binomial formula above is the instance `exp_poly_binomial_closed_of_law`.
- [`SphincsProof.fors_grouped_closed_eq_naive`](./lean/SphincsProof/Grouped.lean) gives the exact `k + 1`-term formula when signatures are issued in independent groups whose members share a `b`-bit address prefix. Groups of one recover the original formula and the binomial law for `b ≤ h` (`fors_grouped_closed_one`, `grouped_pmf_one`), and `fors_grouped_list_closed_eq_naive` allows any list of group sizes, including a partial last group.

Verify it with:

```sh
$ make lean
```
