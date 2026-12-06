/-
Lorentzian polynomials in four variables, in the sense used by Zhang's Conjecture 5.4.

Brändén–Huh (Ann. of Math. 192 (2020), Theorem 2.25) characterize the homogeneous
polynomials of degree `d` with nonnegative coefficients that lie in the closure of
the strictly Lorentzian polynomials: the support is M-convex, and every partial
derivative of order `d - 2` has a Hessian with at most one positive eigenvalue.
Mathlib has no formalization of that closure. This file takes the characterization
itself as the definition of `IsLorentzian`, which is how the conjecture is stated
in this repository (see `paper/writeup.tex`). The implication
"Lorentzian ⇒ Hessian condition" is then the projection `IsLorentzian.hessian_atMost_one_positive`.
The closure equivalence is not assumed and is not an axiom.
-/

import ZhangConjecture54.Normalize

namespace ZhangConjecture54

/-- M-convexity of a set of exponent vectors (Brändén–Huh exchange). -/
def MConvex (S : Set (Fin 4 → ℕ)) : Prop :=
  ∀ α ∈ S, ∀ β ∈ S, ∀ i, β i < α i →
    ∃ j, α j < β j ∧
      (fun k => α k - (if k = i then 1 else 0) + (if k = j then 1 else 0)) ∈ S

/-- A homogeneous degree-`d` polynomial with nonnegative coefficients is Lorentzian
when its support is M-convex and every order-`(d - 2)` partial has a Hessian with
at most one positive eigenvalue. The eigenvalue count is
`posRealEigenvalueCount`: the number of positive real roots of the characteristic
polynomial, which for a real symmetric matrix equals the number of positive
eigenvalues counted with multiplicity. -/
structure IsLorentzian (d : ℕ) (f : MvPolynomial (Fin 4) ℚ) : Prop where
  homogeneous : f.IsHomogeneous d
  nonneg_coeff : ∀ e : Fin 4 → ℕ, 0 ≤ f.coeff (expF e)
  mConvex_support : MConvex {e | f.coeff (expF e) ≠ 0}
  hessian_one_pos :
    ∀ α : Fin 4 → ℕ, 2 ≤ d → (∑ i, α i) = d - 2 →
      posRealEigenvalueCount
        ((hessianMatrix (iteratedPartial f α)).map (algebraMap ℚ ℝ)) ≤ 1

/-- Lorentzian polynomials satisfy the Hessian eigenvalue bound.
This is the direction of the Brändén–Huh criterion used in the disproof. -/
theorem IsLorentzian.hessian_atMost_one_positive {d : ℕ} {f : MvPolynomial (Fin 4) ℚ}
    (h : IsLorentzian d f) {α : Fin 4 → ℕ} (hd : 2 ≤ d) (hsum : (∑ i, α i) = d - 2) :
    posRealEigenvalueCount
      ((hessianMatrix (iteratedPartial f α)).map (algebraMap ℚ ℝ)) ≤ 1 :=
  h.hessian_one_pos α hd hsum

end ZhangConjecture54
