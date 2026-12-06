/-
Normalization `N(∑ c_α x^α) = ∑ c_α x^α / α!` and the Hessian of an iterated partial.

For a multi-index `α` and indices `i, j`, the Hessian entry `∂_i ∂_j ∂^α N(f)` equals the
raw coefficient of `f` at `α + e_i + e_j`. The factorials in `N` cancel the rising
factorials produced by differentiation.
-/

import ZhangConjecture54.Hessian

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

namespace ZhangConjecture54

open MvPolynomial

/-- Ascending product `(a + 1)(a + 2)⋯(a + k)`, with value `1` when `k = 0`. -/
def rising (a k : ℕ) : ℕ := (a + 1).ascFactorial k

lemma rising_zero (k : ℕ) : rising 0 k = k.factorial :=
  Nat.one_ascFactorial k

lemma rising_one (k : ℕ) : rising 1 k = (k + 1).factorial := by
  simpa [rising, Nat.factorial_one, Nat.add_comm] using Nat.factorial_mul_ascFactorial 1 k

lemma rising_two_mul (k : ℕ) : 2 * rising 2 k = (k + 2).factorial := by
  simpa [rising, Nat.factorial_two, Nat.add_comm] using Nat.factorial_mul_ascFactorial 2 k

/-- `(a + 1) * rising (a + 1) k = rising a (k + 1)`. -/
lemma rising_succ_mul (a k : ℕ) : (a + 1) * rising (a + 1) k = rising a (k + 1) := by
  unfold rising
  induction k with
  | zero => simp [Nat.ascFactorial_zero, Nat.ascFactorial_succ]
  | succ k ih =>
    rw [Nat.ascFactorial_succ, Nat.ascFactorial_succ]
    calc
      (a + 1) * ((a + 2 + k) * (a + 2).ascFactorial k)
          = (a + k + 2) * ((a + 1) * (a + 2).ascFactorial k) := by ring
      _ = (a + k + 2) * (a + 1).ascFactorial (k + 1) := by rw [ih]
      _ = (a + 1 + (k + 1)) * (a + 1).ascFactorial (k + 1) := by ring

lemma rising_two_cast (n : ℕ) : (rising 2 n : ℚ) * 2 = ((n + 2).factorial : ℚ) := by
  rw [mul_comm, ← Nat.cast_two, ← Nat.cast_mul, rising_two_mul]

lemma rising_two_div (n : ℕ) : (rising 2 n : ℚ) = ((n + 2).factorial : ℚ) / 2 := by
  rw [eq_div_iff (by norm_num : (2 : ℚ) ≠ 0), rising_two_cast]

/-- Exponent vector of a function `Fin 4 → ℕ`. -/
noncomputable def expF (e : Fin 4 → ℕ) : Fin 4 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm e

lemma expF_apply (e : Fin 4 → ℕ) (i : Fin 4) : expF e i = e i := by
  simp [expF]

lemma expF_injective : Function.Injective expF := fun e e' h => by
  ext i
  simpa [expF_apply] using congrArg (fun f : Fin 4 →₀ ℕ => f i) h

/-- `α! = ∏_i (α i)!`. -/
def multiFact (m : Fin 4 →₀ ℕ) : ℚ := ∏ i, (m i).factorial

lemma multiFact_ne_zero (m : Fin 4 →₀ ℕ) : multiFact m ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
  exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m i))

/-- `N(f) = ∑_m coeff(f, m) / m!  · x^m`. -/
noncomputable def normalize (f : MvPolynomial (Fin 4) ℚ) : MvPolynomial (Fin 4) ℚ :=
  ∑ m ∈ f.support, monomial m (f.coeff m / multiFact m)

lemma normalize_coeff (f : MvPolynomial (Fin 4) ℚ) (m : Fin 4 →₀ ℕ) :
    (normalize f).coeff m = f.coeff m / multiFact m := by
  classical
  rw [normalize, coeff_sum]
  by_cases hm : m ∈ f.support
  · rw [Finset.sum_eq_single m]
    · simp [coeff_monomial]
    · intro m' _ hne
      simp [coeff_monomial, hne]
    · intro h
      exact False.elim (h hm)
  · rw [MvPolynomial.notMem_support_iff.mp hm, zero_div]
    apply Finset.sum_eq_zero
    intro m' hm'
    by_cases h : m' = m
    · exact False.elim (hm (h ▸ hm'))
    · simp [coeff_monomial, h]

/-- Iterate `∂/∂x_i`, `k` times. -/
noncomputable def derivIter (f : MvPolynomial (Fin 4) ℚ) (i : Fin 4) :
    ℕ → MvPolynomial (Fin 4) ℚ
  | 0 => f
  | k + 1 => pderiv i (derivIter f i k)

lemma single_shift (m : Fin 4 →₀ ℕ) (i : Fin 4) (k : ℕ) :
    (m + Finsupp.single (M := ℕ) i 1) + Finsupp.single (M := ℕ) i k =
      m + Finsupp.single (M := ℕ) i (k + 1) := by
  ext j
  simp only [Finsupp.add_apply]
  by_cases hj : j = i
  · simp [hj, Finsupp.single_eq_same]
    omega
  · simp [Finsupp.single_eq_of_ne hj]

lemma single_coord (m : Fin 4 →₀ ℕ) (i : Fin 4) :
    (m + Finsupp.single (M := ℕ) i 1) i = m i + 1 := by
  simp [Finsupp.add_apply, Finsupp.single_eq_same]

lemma coeff_derivIter (f : MvPolynomial (Fin 4) ℚ) (i : Fin 4) (k : ℕ) (m : Fin 4 →₀ ℕ) :
    (derivIter f i k).coeff m =
      f.coeff (m + Finsupp.single i k) * (rising (m i) k : ℚ) := by
  induction k generalizing m with
  | zero =>
    simp [derivIter, rising, Nat.ascFactorial_zero]
  | succ k ih =>
    rw [derivIter, coeff_pderiv, ih, single_shift, single_coord]
    suffices hmul : (rising (m i + 1) k : ℚ) * (↑(m i) + 1) = (rising (m i) (k + 1) : ℚ) by
      calc
        f.coeff (m + Finsupp.single i (k + 1)) * (rising (m i + 1) k : ℚ) * (↑(m i) + 1)
            = f.coeff (m + Finsupp.single i (k + 1)) *
                ((rising (m i + 1) k : ℚ) * (↑(m i) + 1)) := by ring
        _ = f.coeff (m + Finsupp.single i (k + 1)) * (rising (m i) (k + 1) : ℚ) := by rw [hmul]
    rw [mul_comm, ← Nat.cast_add_one, ← Nat.cast_mul]
    exact congrArg Nat.cast (rising_succ_mul (m i) k)

/-- `∂^α = ∂_0^{α 0} ∂_1^{α 1} ∂_2^{α 2} ∂_3^{α 3}`. -/
noncomputable def iteratedPartial (f : MvPolynomial (Fin 4) ℚ) (α : Fin 4 → ℕ) :
    MvPolynomial (Fin 4) ℚ :=
  derivIter (derivIter (derivIter (derivIter f 0 (α 0)) 1 (α 1)) 2 (α 2)) 3 (α 3)

lemma other_coord (m : Fin 4 →₀ ℕ) {i j : Fin 4} (hij : i ≠ j) (n : ℕ) :
    (m + Finsupp.single (M := ℕ) i n) j = m j := by
  simp [Finsupp.add_apply, Finsupp.single_eq_of_ne' hij]

lemma expF_sum_single (α : Fin 4 → ℕ) :
    expF α =
      Finsupp.single 0 (α 0) + Finsupp.single 1 (α 1) + Finsupp.single 2 (α 2) +
        Finsupp.single 3 (α 3) := by
  ext i
  fin_cases i <;> simp [expF_apply]

lemma coeff_iteratedPartial (f : MvPolynomial (Fin 4) ℚ) (α : Fin 4 → ℕ) (m : Fin 4 →₀ ℕ) :
    (iteratedPartial f α).coeff m =
      f.coeff (m + expF α) * ∏ i, (rising (m i) (α i) : ℚ) := by
  unfold iteratedPartial
  rw [coeff_derivIter, coeff_derivIter, coeff_derivIter, coeff_derivIter]
  have h2 := other_coord m (by decide : (3 : Fin 4) ≠ 2) (α 3)
  have h1a :=
    other_coord (m + Finsupp.single (M := ℕ) 3 (α 3)) (by decide : (2 : Fin 4) ≠ 1) (α 2)
  have h1b := other_coord m (by decide : (3 : Fin 4) ≠ 1) (α 3)
  have h0a :=
    other_coord
      (m + Finsupp.single (M := ℕ) 3 (α 3) + Finsupp.single (M := ℕ) 2 (α 2))
      (by decide : (1 : Fin 4) ≠ 0) (α 1)
  have h0b :=
    other_coord (m + Finsupp.single (M := ℕ) 3 (α 3)) (by decide : (2 : Fin 4) ≠ 0) (α 2)
  have h0c := other_coord m (by decide : (3 : Fin 4) ≠ 0) (α 3)
  rw [h2, h1a, h1b, h0a, h0b, h0c]
  have hexp :
      m + Finsupp.single (M := ℕ) 3 (α 3) + Finsupp.single (M := ℕ) 2 (α 2) +
          Finsupp.single (M := ℕ) 1 (α 1) + Finsupp.single (M := ℕ) 0 (α 0) =
        m + expF α := by
    rw [expF_sum_single]
    abel
  rw [hexp, Fin.prod_univ_four]
  ring

/-- Constant term of `∂_i ∂_j q`. -/
noncomputable def hessianEntry (q : MvPolynomial (Fin 4) ℚ) (i j : Fin 4) : ℚ :=
  ((q.pderiv i).pderiv j).coeff 0

noncomputable def hessianMatrix (q : MvPolynomial (Fin 4) ℚ) : Matrix (Fin 4) (Fin 4) ℚ :=
  fun i j => hessianEntry q i j

lemma coeff_second_partial (q : MvPolynomial (Fin 4) ℚ) (i j : Fin 4) :
    hessianEntry q i j =
      q.coeff (Finsupp.single (M := ℕ) i 1 + Finsupp.single (M := ℕ) j 1) *
        ((Finsupp.single (M := ℕ) j 1) i + 1 : ℚ) := by
  unfold hessianEntry
  rw [coeff_pderiv, coeff_pderiv]
  simp [Finsupp.single_apply, add_comm]

/-- The factorial prefactor of `∂_i ∂_j ∂^α N(f)` is `1`. -/
lemma multiFact_hessian (α : Fin 4 → ℕ) (i j : Fin 4) :
    (∏ k, (rising ((Finsupp.single (M := ℕ) i 1 + Finsupp.single (M := ℕ) j 1) k) (α k) : ℚ)) *
        ((Finsupp.single (M := ℕ) j 1) i + 1 : ℚ) =
      multiFact (expF α + Finsupp.single (M := ℕ) i 1 + Finsupp.single (M := ℕ) j 1) := by
  fin_cases i <;> fin_cases j <;>
    simp [Fin.prod_univ_four, Finsupp.add_apply, Finsupp.single_apply, expF_apply, multiFact,
      rising_zero, rising_one, mul_assoc, mul_left_comm, mul_comm]
  all_goals
    rw [rising_two_div]
    rw [show (1 + 1 : ℚ) = 2 by norm_num]
    simp only [Nat.add_assoc, one_add_one_eq_two]
    field_simp

/-- Hessian entries of `∂^α N(f)` are the coefficients of `f`. -/
lemma hessianEntry_normalize (f : MvPolynomial (Fin 4) ℚ) (α : Fin 4 → ℕ) (i j : Fin 4) :
    hessianEntry (iteratedPartial (normalize f) α) i j =
      f.coeff (expF α + Finsupp.single i 1 + Finsupp.single j 1) := by
  rw [coeff_second_partial, coeff_iteratedPartial, normalize_coeff]
  have hshift :
      Finsupp.single (M := ℕ) i 1 + Finsupp.single (M := ℕ) j 1 + expF α =
        expF α + Finsupp.single (M := ℕ) i 1 + Finsupp.single (M := ℕ) j 1 := by
    abel
  rw [hshift]
  set β := expF α + Finsupp.single (M := ℕ) i 1 + Finsupp.single (M := ℕ) j 1
  have hfac :
      (∏ k, (rising ((Finsupp.single (M := ℕ) i 1 + Finsupp.single (M := ℕ) j 1) k) (α k) : ℚ)) *
          ((Finsupp.single (M := ℕ) j 1) i + 1 : ℚ) =
        multiFact β := by
    simpa [β] using multiFact_hessian α i j
  have hne : multiFact β ≠ 0 := multiFact_ne_zero β
  calc
    f.coeff β / multiFact β *
        (∏ k, (rising
          ((Finsupp.single (M := ℕ) i 1 + Finsupp.single (M := ℕ) j 1) k) (α k) : ℚ)) *
        ((Finsupp.single (M := ℕ) j 1) i + 1 : ℚ)
        = f.coeff β / multiFact β *
            ((∏ k, (rising
              ((Finsupp.single (M := ℕ) i 1 + Finsupp.single (M := ℕ) j 1) k) (α k) : ℚ)) *
              ((Finsupp.single (M := ℕ) j 1) i + 1 : ℚ)) := by ring
    _ = f.coeff β / multiFact β * multiFact β := by rw [hfac]
    _ = f.coeff β := div_mul_cancel₀ _ hne

/-- The multi-index `I = (4, 3, 2, 1)`, so `|I| = 10 = 12 - 2`. -/
def alpha : Fin 4 → ℕ := ![4, 3, 2, 1]

lemma alpha_weight : (∑ i : Fin 4, alpha i) = 12 - 2 := by
  simp [alpha, Fin.sum_univ_four]

end ZhangConjecture54
