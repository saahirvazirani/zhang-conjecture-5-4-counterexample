# A counterexample to Zhang's Lorentzian conjecture for immanants of Giambelli matrices

> **Status: First disproof**
> Conjecture 5.4 of C. X. T. Zhang, *Newton polytopes of immanants of some combinatorial matrices* (arXiv:2604.06615), is **false**.
> For λ = (3,3,3,3) (rank 3) and ν = (2,1), the normalization N(Imm<sub>ν</sub> G<sub>λ</sub>) is **not Lorentzian**: in 4 variables, the Hessian of ∂<sub>1</sub><sup>4</sup>∂<sub>2</sub><sup>3</sup>∂<sub>3</sub><sup>2</sup>∂<sub>4</sub> N(Imm<sub>(2,1)</sub> G<sub>(3,3,3,3)</sub>) has **two positive eigenvalues**. The same failure occurs in every n ≥ 4 variables, including n = 12 = |λ|.

## Statement

Let λ have rank k (Durfee square size), with Frobenius coordinates (α | β): α<sub>i</sub> = λ<sub>i</sub> − i and β<sub>i</sub> = λ′<sub>i</sub> − i.

- **Giambelli matrix:** G<sub>λ</sub> = (s<sub>(α<sub>i</sub> | β<sub>j</sub>)</sub>)<sub>i,j=1..k</sub>. Its entries are hook Schur functions s<sub>(a|b)</sub> = s<sub>(a+1, 1<sup>b</sup>)</sub>, and det G<sub>λ</sub> = s<sub>λ</sub>.
- **Immanant:** Imm<sub>ν</sub> A = Σ<sub>w ∈ S<sub>k</sub></sub> χ<sup>ν</sup>(w) Π<sub>i</sub> A<sub>i,w(i)</sub>.
- **Normalization:** N(Σ c<sub>α</sub> x<sup>α</sup>) = Σ c<sub>α</sub> x<sup>α</sup>/α!.
- **Lorentzian (Brändén–Huh):** a homogeneous polynomial g of degree d is Lorentzian if its support is M-convex and, for every i<sub>1</sub>, …, i<sub>d−2</sub>, the quadratic form ∂<sub>i<sub>1</sub></sub>⋯∂<sub>i<sub>d−2</sub></sub> g has at most one positive eigenvalue.

**Conjecture 5.4.** Given a positive integer k, let λ be a partition of rank k. Then for any partition ν of k, the polynomial N(Imm<sub>ν</sub> G<sub>λ</sub>) is Lorentzian.

The paper reads symmetric functions as symmetric polynomials in finitely many variables.

## Source

Candice X. T. Zhang, *Newton polytopes of immanants of some combinatorial matrices*, arXiv:2604.06615 (v1 April 2026, v2 May 13, 2026), <https://arxiv.org/abs/2604.06615>. The paper was also published in *Proceedings of the Edinburgh Mathematical Society* (2026), doi:[10.1017/S0013091526101503](https://doi.org/10.1017/S0013091526101503). See Section 5 ("Further work"), Conjecture 5.4.

## Prior work

The conjecture is stated as open in the source. The author verified it "for all possible partitions of size less than or equal to 9". For rank 3, that range contains only λ = (3,3,3).

OpenAlex lists no citations of the paper (checked Dec 6, 2026). A GitHub code search for the arXiv number and for Conjecture 5.4 on Dec 6, 2026 found only arXiv-RSS mirrors and this project's own files. Conjecture 5.4 first appears in arXiv v2; v1 has no Lorentzian section. Its *Conjecture 5.3*, about border-strip E-polynomials, was refuted separately in [infinityscroll/border-strip-lorentzian-counterexamples](https://github.com/infinityscroll/border-strip-lorentzian-counterexamples). That is a different conjecture. A note by Astrée Iriart (v1.0.0, 22 Oct 2026, astrelys.github.io, AIRP-S5NG-YS8L-3H5M) classifies Lorentzianity for a weighted rank-two Giambelli family and says that "the general Giambelli-immanant conjecture remains open". Our counterexample has rank 3.

## The counterexample

λ = (3,3,3,3) = (2,1,0 | 3,2,1), ν = (2,1), f = Imm<sub>(2,1)</sub> G<sub>λ</sub>, of degree 12. In 4 variables with I = (4,3,2,1), the Hessian of ∂<sup>I</sup> N(f) has entries H<sub>ij</sub> = [x<sup>I+e<sub>i</sub>+e<sub>j</sub></sup>] f:

    H = [ 0  0  2  3 ]
        [ 0  0  3  6 ]
        [ 2  3  3 16 ]
        [ 3  6 16 16 ]      charpoly  x^4 - 19x^3 - 266x^2 - 425x + 9

H has exactly 2 positive eigenvalues (about 28.76 and 0.0209). There are two certificates:

- **Structural:** the top-left 2×2 block is 0 and the off-diagonal block has det 3. So det H = 9 ≠ 0 and span(e₁, e₂) is isotropic, which forces inertia (2,2,0).
- **Descartes:** the charpoly above has two sign changes. Descartes' rule counts the positive roots exactly here, because H is symmetric and all its roots are real.

Setting variables to 0 preserves the Lorentzian property, so the failure persists in every n ≥ 4 variables. The script checks n = 5, 6, 12 directly, and finds 2 positive eigenvalues each time.

This example is minimal:

- No rank-2 or rank-3 λ with |λ| ≤ 11 fails the Hessian condition in any m ≤ |λ| variables.
- Rank 2 also passes the full Lorentzian test for |λ| ≤ 15 with m ≤ 6.
- Rank 3 with |λ| ≤ 15 has 18 failing pairs, all with ν = (2,1) (any m ≤ |λ|; 14 of them already fail with m ≤ 5).
- Rank 4 with |λ| ≤ 18 has 16 failing pairs, with ν = (2,2) or (2,1,1) (any m ≤ |λ|; 8 of them already fail with m ≤ 4).

See [`data/search_log.txt`](data/search_log.txt) (the capped Sage runs) and [`code/supplementary/search_hooks.py`](code/supplementary/search_hooks.py) (standard library only, all m ≤ |λ|).

## How to verify

From this folder:

    python3 code/verify_counterexample.py

The script prints the Hessians and ends with `RESULT: COUNTEREXAMPLE VERIFIED (...)`, exit code 0. It runs in under a second and uses only the Python 3 standard library, with exact integer arithmetic. Every coefficient is computed by two independent methods:

1. hook Schur polynomials by SSYT enumeration, with S<sub>3</sub> characters from the Murnaghan–Nakayama rule;
2. hook Schur polynomials as Jacobi–Trudi determinants in h<sub>r</sub>, with characters from the Frobenius determinantal formula (alternating sums of Young permutation characters).

The two methods agree on all 2661 monomials in 6 variables. The script also checks the Giambelli identity det G<sub>λ</sub> = s<sub>λ</sub>. It certifies the inertia in two ways: the exact Faddeev–LeVerrier charpoly with Descartes' rule, and the isotropic-block argument.

The search code (Sage/passagemath) is in [`code/supplementary/`](code/supplementary/): `lor.py` runs the full Lorentzian test, and `lor_hess.py` runs the Hessian test with up to |λ| variables. `check_size_le_9.py` (needs sympy) independently reproduces Zhang's claim that the conjecture holds for all |λ| ≤ 9: 148 (λ, ν) pairs, no Hessian failures. `lor.py` reproduces Zhang's own non-Lorentzian Jacobi–Trudi example (Problem 5.2: (3,2)/(1), ν = (2)).

- [`data/counterexample.json`](data/counterexample.json): λ, ν, I, the expected Hessian. The script reads this file.
- [`data/search_log.txt`](data/search_log.txt): search bounds and every failure found
- [`code/verify_counterexample.py`](code/verify_counterexample.py): the verifier
- [`code/requirements.txt`](code/requirements.txt): no third-party packages
- [`paper/writeup.tex`](paper/writeup.tex) / [`paper/writeup.pdf`](paper/writeup.pdf): the paper-style write-up with the proof

## Lean

[`lean/`](lean/) is a standalone Lean 4 + Mathlib project (Lean `v4.36.0`, Mathlib `v4.36.0`). `lake build` proves

```lean
theorem not_isLorentzian_normalize_immanant :
    ¬ IsLorentzian 12 (normalize immanantQ)
```

`IsLorentzian` is the Brändén–Huh characterization used in the write-up (M-convex support and at most one positive Hessian eigenvalue). The proof shows that the Hessian of `∂₁⁴∂₂³∂₃²∂₄ N(Imm_{(2,1)} G_{(3,3,3,3)})` is the matrix above and has two positive eigenvalues. The sixteen Hessian coefficients are identified with the immanant, defined from hook Schur functions (SSYT) and the Frobenius formula for `χ^{(2,1)}`, by `native_decide`. There is no `sorry`. `#print axioms` is `propext`, `Classical.choice`, `Quot.sound`, and sixteen `native_decide` axioms (one per coefficient). `Lean.ofReduceBool` does not appear. Build steps, the axiom list, and the trust boundary are in [`lean/README.md`](lean/README.md).

*Provenance: found with the help of AI tools; the computations were checked by the author (Saahir Vazirani). Not externally peer reviewed.*
