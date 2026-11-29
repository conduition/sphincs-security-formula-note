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

Verify it with:

```sh
$ make lean
```
