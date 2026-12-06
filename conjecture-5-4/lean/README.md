# Lean proof that Zhang's Conjecture 5.4 fails

A standalone Lake project. It machine-checks the counterexample
`λ = (3,3,3,3)`, `ν = (2,1)` in four variables: the normalization of the
Giambelli immanant is not Lorentzian, because one second-derivative Hessian
has two positive eigenvalues.

Toolchain: Lean `v4.36.0`. Mathlib: tag `v4.36.0` (`lakefile.toml`).

## Build

From this directory, with `elan` on `PATH`:

```bash
lake exe cache get
lake build
```

`lake build` succeeds with no `sorry` and no `axiom` declarations in the
sources. The only extra axioms are the sixteen introduced by `native_decide`
(see below).

## What “Lorentzian” means here

Mathlib has no theory of Lorentzian polynomials, and it does not formalize
Brändén–Huh’s theorem that the closure of the strictly Lorentzian polynomials
is cut out by M-convexity plus a Hessian bound (Ann. of Math. 192 (2020),
Theorem 2.25). That equivalence is **not** assumed and is **not** an axiom.

`IsLorentzian` in `ZhangConjecture54/Lorentzian.lean` is the combinatorial
characterization itself, which is how Conjecture 5.4 is stated in
`../paper/writeup.tex` and `../README.md`: a homogeneous degree-`d` polynomial
in four variables, with nonnegative coefficients, whose support is M-convex,
and such that every partial of order `d - 2` has a Hessian with at most one
positive eigenvalue. The eigenvalue count is the number of positive real roots
of the characteristic polynomial. For a real symmetric matrix that count equals
the number of positive eigenvalues with multiplicity
(`posRealEigenvalueCount_eq_spectral`, from
`Matrix.IsHermitian.roots_charpoly_eq_eigenvalues`).

The implication used in the disproof is a field projection, not an extra hypothesis:

```lean
theorem IsLorentzian.hessian_atMost_one_positive
    (h : IsLorentzian d f) (hd : 2 ≤ d) (hsum : (∑ i, α i) = d - 2) :
    posRealEigenvalueCount
      ((hessianMatrix (iteratedPartial f α)).map (algebraMap ℚ ℝ)) ≤ 1
```

## Main theorem

`immanantQ` is `Imm_{(2,1)} G_{(3,3,3,3)}` as an `MvPolynomial (Fin 4) ℚ`,
built from hook Schur functions (semistandard tableaux of shape `(a+1, 1^b)`)
and the Frobenius formula for `χ^{(2,1)}`. `normalize` is
`N(∑ c_α x^α) = ∑ c_α x^α / α!`. `alpha = (4,3,2,1)`.

```lean
theorem not_isLorentzian_normalize_immanant :
    ¬ IsLorentzian 12 (normalize immanantQ)
```

Proof. If the normalization were Lorentzian of degree 12, the Hessian of
`∂^alpha` would have at most one positive eigenvalue. That Hessian equals the
integer matrix

```text
[ 0  0  2  3 ]
[ 0  0  3  6 ]
[ 2  3  3 16 ]
[ 3  6 16 16 ]
```

because differentiation of `N(f)` cancels `α!` and leaves the raw coefficient
of `f` (`hessianEntry_normalize`). The same matrix, read over `ℝ`, has
characteristic polynomial `t^4 - 19 t^3 - 266 t^2 - 425 t + 9` and exactly two
positive roots, isolated by the intermediate-value theorem in `(0,1)` and
`(28,29)`.

## `#print axioms`

```text
'ZhangConjecture54.not_isLorentzian_normalize_immanant' depends on axioms:
[propext,
 Classical.choice,
 Quot.sound,
 ZhangConjecture54.sparse_hess._native.native_decide.ax_1_1,
 ZhangConjecture54.sparse_hess._native.native_decide.ax_1_2,
 ZhangConjecture54.sparse_hess._native.native_decide.ax_1_3,
 ZhangConjecture54.sparse_hess._native.native_decide.ax_1_4,
 ZhangConjecture54.sparse_hess._native.native_decide.ax_1_5,
 ZhangConjecture54.sparse_hess._native.native_decide.ax_1_6,
 ZhangConjecture54.sparse_hess._native.native_decide.ax_1_7,
 ZhangConjecture54.sparse_hess._native.native_decide.ax_1_8,
 ZhangConjecture54.sparse_hess._native.native_decide.ax_1_9,
 ZhangConjecture54.sparse_hess._native.native_decide.ax_1_10,
 ZhangConjecture54.sparse_hess._native.native_decide.ax_1_11,
 ZhangConjecture54.sparse_hess._native.native_decide.ax_1_12,
 ZhangConjecture54.sparse_hess._native.native_decide.ax_1_13,
 ZhangConjecture54.sparse_hess._native.native_decide.ax_1_14,
 ZhangConjecture54.sparse_hess._native.native_decide.ax_1_15,
 ZhangConjecture54.sparse_hess._native.native_decide.ax_1_16]
```

`propext`, `Classical.choice`, and `Quot.sound` are the standard axioms used by
the real-closed arguments (intermediate-value theorem and the spectral theorem
for real symmetric matrices). There is no `sorry` and no hand-written axiom.

**`native_decide` is used.** `sparse_hess` checks the sixteen Hessian
coefficients by compiling the tableau enumeration and the character sum to
native code. Lean 4.36 records each successful native evaluation as its own
axiom (`*.native_decide.ax_*`), of type `b = true` for the boolean that
decides that coefficient. Those sixteen axioms are exactly the ones above, one
per matrix entry. The older name `Lean.ofReduceBool` does **not** appear.

`decide` (kernel reduction, no extra axiom) is used for the character values
`χ(id) = 2`, the three transpositions `0`, the two 3-cycles `-1`, and for the
fact that the six listed maps are exactly the bijections `Fin 3 → Fin 3`.
The nine hook tableau counts are also checked, by `native_decide`; they are
not dependencies of the main theorem.

## Trust boundary

Checked in Lean, from the definitions:

- Hook Schur polynomials `s_{(a|b)}` in four variables, by listing semistandard
  tableaux (corner, weakly increasing arm, strictly increasing leg).
- `χ^{(2,1)}` by the Frobenius formula: an alternating sum of two Young
  permutation characters, on all of `S_3`.
- The Giambelli immanant `∑_{w ∈ S_3} χ(w) ∏_i s_{(α_i | β_{w(i)})}` with
  Frobenius coordinates `(2,1,0 | 3,2,1)`.
- The sixteen coefficients of that immanant at the exponents
  `(4,3,2,1) + e_i + e_j`. These are the only coefficients passed to
  `native_decide` in the main proof.
- The identity “Hessian entry of `∂_i ∂_j ∂^α N(f)` = coefficient of `f` at
  `α + e_i + e_j`”, proved algebraically (rising factorials cancel `α!`).
- The characteristic polynomial of `H`, by cofactor expansion, and the count of
  two positive real roots, with the spectral theorem for the symmetric matrix.

Not formalized:

- Brändén–Huh Theorem 2.25 (closure of strictly Lorentzian polynomials). The
  conjecture is refuted in the form stated in this repository, which uses the
  characterization as the definition.
- M-convexity, homogeneity, and nonnegativity of this particular polynomial.
  The negation of `IsLorentzian` only needs the Hessian bound to fail.
- Coefficients of the immanant other than those sixteen.
- The second Python method (Jacobi–Trudi determinants and the
  Murnaghan–Nakayama rule).
- The same failure in 5, 6, or 12 variables.
