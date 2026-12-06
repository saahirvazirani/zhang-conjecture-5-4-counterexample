/-
Zhang's Conjecture 5.4 fails for `λ = (3,3,3,3)` and `ν = (2,1)`.

`N(Imm_{(2,1)} G_{(3,3,3,3)})`, read in four variables, is not Lorentzian:
the Hessian of `∂₁⁴ ∂₂³ ∂₃² ∂₄` of the normalization has two positive eigenvalues.
-/

import ZhangConjecture54.Immanant
import ZhangConjecture54.Lorentzian

namespace ZhangConjecture54

open MvPolynomial

lemma hessianMatrix_alpha :
    hessianMatrix (iteratedPartial (normalize immanantQ) alpha) = H := by
  ext i j
  rw [hessianMatrix, hessianEntry_normalize, immanantQ_hess]

lemma hessianMatrix_alpha_real :
    (hessianMatrix (iteratedPartial (normalize immanantQ) alpha)).map (algebraMap ℚ ℝ) = HR := by
  rw [hessianMatrix_alpha, HR]

/-- `N(Imm_{(2,1)} G_{(3,3,3,3)})` in four variables is not Lorentzian.

`IsLorentzian` is the Brändén–Huh characterization (M-convex support and the
Hessian bound). The bound fails at the multi-index `(4,3,2,1)`: that Hessian is
the matrix `H`, which has two positive eigenvalues. -/
theorem not_isLorentzian_normalize_immanant :
    ¬ IsLorentzian 12 (normalize immanantQ) := by
  intro h
  have hcount :=
    h.hessian_atMost_one_positive (α := alpha) (by norm_num) alpha_weight
  rw [hessianMatrix_alpha_real, HR_posRealEigenvalueCount] at hcount
  omega

end ZhangConjecture54

#print axioms ZhangConjecture54.not_isLorentzian_normalize_immanant
