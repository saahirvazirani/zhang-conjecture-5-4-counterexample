/-
The Hessian matrix of the counterexample, and a proof that it has exactly two
positive eigenvalues.

`H` is the matrix recorded in `data/counterexample.json`:

```
[ 0  0  2  3 ]
[ 0  0  3  6 ]
[ 2  3  3 16 ]
[ 3  6 16 16 ]
```

Its characteristic polynomial is `t^4 - 19 t^3 - 266 t^2 - 425 t + 9`.
That polynomial has four distinct real roots, two positive and two negative,
isolated by the intermediate-value theorem. For a real symmetric matrix the
roots of the characteristic polynomial are the eigenvalues, counted with
algebraic multiplicity (`Matrix.IsHermitian.roots_charpoly_eq_eigenvalues`).
-/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.RCLike.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

namespace ZhangConjecture54

open Polynomial Matrix

/-- The Hessian matrix of
`∂₁⁴ ∂₂³ ∂₃² ∂₄ N(Imm_{(2,1)} G_{(3,3,3,3)})` in four variables. -/
def H : Matrix (Fin 4) (Fin 4) ℚ :=
  !![0, 0, 2, 3;
     0, 0, 3, 6;
     2, 3, 3, 16;
     3, 6, 16, 16]

/-- `H` as a real symmetric matrix. -/
noncomputable def HR : Matrix (Fin 4) (Fin 4) ℝ := H.map (algebraMap ℚ ℝ)

lemma H_transpose : Hᵀ = H := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [H]

lemma HR_isHermitian : HR.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [HR, H, Matrix.conjTranspose_apply, Matrix.transpose_apply, star_trivial]

/-- Characteristic polynomial `det(t I - H)`, computed by cofactor expansion. -/
noncomputable def charPoly : ℚ[X] :=
  X ^ 4 + C (-19) * X ^ 3 + C (-266) * X ^ 2 + C (-425) * X + C 9

lemma charPoly_eval (t : ℚ) :
    charPoly.eval t = t ^ 4 - 19 * t ^ 3 - 266 * t ^ 2 - 425 * t + 9 := by
  simp [charPoly, eval_add, eval_mul, eval_pow, eval_X, eval_C]
  ring

lemma charPoly_natDegree : charPoly.natDegree = 4 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [charPoly, coeff_add, coeff_add, coeff_add, coeff_add, coeff_X_pow, coeff_C_mul_X_pow,
      coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
    simp [show N ≠ 4 by omega, show N ≠ 3 by omega, show N ≠ 2 by omega, show N ≠ 1 by omega,
      show N ≠ 0 by omega]
  · rw [charPoly, coeff_add, coeff_add, coeff_add, coeff_add, coeff_X_pow, coeff_C_mul_X_pow,
      coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
    norm_num

/-! ### Determinant of `t I - H` -/

private lemma det_minor00 (t : ℚ) :
    (Matrix.det !![t, (-3 : ℚ), -6; -3, t - 3, -16; -6, -16, t - 16]) =
      t ^ 3 - 19 * t ^ 2 - 253 * t - 324 := by
  rw [det_fin_three]
  simp
  ring

private lemma det_minor02 (t : ℚ) :
    (Matrix.det !![(0 : ℚ), t, -6; -2, -3, -16; -3, -6, t - 16]) =
      2 * t ^ 2 + 16 * t - 18 := by
  rw [det_fin_three]
  simp
  ring

private lemma det_minor03 (t : ℚ) :
    (Matrix.det !![(0 : ℚ), t, -3; -2, -3, t - 3; -3, -6, -16]) =
      -3 * t ^ 2 - 23 * t - 9 := by
  rw [det_fin_three]
  simp
  ring

private lemma submatrix00 (t : ℚ) :
    ((scalar (Fin 4) t - H).submatrix Fin.succ (Fin.succAbove (0 : Fin 4))) =
      !![t, (-3 : ℚ), -6; -3, t - 3, -16; -6, -16, t - 16] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [submatrix_apply, sub_apply, scalar_apply, H, diagonal_apply_eq, diagonal_apply_ne]

private lemma submatrix02 (t : ℚ) :
    ((scalar (Fin 4) t - H).submatrix Fin.succ (Fin.succAbove (2 : Fin 4))) =
      !![(0 : ℚ), t, -6; -2, -3, -16; -3, -6, t - 16] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [submatrix_apply, sub_apply, scalar_apply, H, Fin.succAbove, Fin.mk_lt_mk,
      Fin.castSucc, Fin.succ] <;>
    (first | split_ifs <;> ring | ring)

private lemma submatrix03 (t : ℚ) :
    ((scalar (Fin 4) t - H).submatrix Fin.succ (Fin.succAbove (3 : Fin 4))) =
      !![(0 : ℚ), t, -3; -2, -3, t - 3; -3, -6, -16] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [submatrix_apply, sub_apply, scalar_apply, H, Fin.succAbove, Fin.mk_lt_mk,
      Fin.castSucc, Fin.succ] <;>
    (first | split_ifs <;> ring | ring)

/-- `det(t I - H) = t^4 - 19 t^3 - 266 t^2 - 425 t + 9`. -/
lemma det_scalar_sub (t : ℚ) :
    (scalar (Fin 4) t - H).det =
      t ^ 4 - 19 * t ^ 3 - 266 * t ^ 2 - 425 * t + 9 := by
  rw [det_succ_row_zero, Fin.sum_univ_four]
  have h00 : (scalar (Fin 4) t - H) 0 0 = t := by simp [sub_apply, scalar_apply, H]
  have h01 : (scalar (Fin 4) t - H) 0 1 = 0 := by simp [sub_apply, scalar_apply, H]
  have h02 : (scalar (Fin 4) t - H) 0 2 = -2 := by simp [sub_apply, scalar_apply, H]
  have h03 : (scalar (Fin 4) t - H) 0 3 = -3 := by simp [sub_apply, scalar_apply, H]
  rw [h00, h01, h02, h03, submatrix00, submatrix02, submatrix03, det_minor00, det_minor02,
    det_minor03]
  have hs0 : (-1 : ℚ) ^ ((0 : Fin 4) : ℕ) = 1 := by norm_num
  have hs2 : (-1 : ℚ) ^ ((2 : Fin 4) : ℕ) = 1 := by norm_num
  have hs3 : (-1 : ℚ) ^ ((3 : Fin 4) : ℕ) = -1 := by norm_num
  simp only [hs0, hs2, hs3]
  ring

lemma fin5_cast_injective : Function.Injective (fun i : Fin 5 => (i.val : ℚ)) := by
  intro i j h
  exact Fin.ext (Nat.cast_injective h)

lemma H_charpoly : H.charpoly = charPoly := by
  apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq (f := fun i : Fin 5 => (i.val : ℚ))
  · exact fin5_cast_injective
  · intro i
    rw [eval_charpoly, det_scalar_sub, charPoly_eval]
  · rw [charpoly_natDegree_eq_dim, charPoly_natDegree, Fintype.card_fin]
    norm_num

lemma HR_charpoly : HR.charpoly = charPoly.map (algebraMap ℚ ℝ) := by
  rw [HR, charpoly_map, H_charpoly]

lemma HR_charpoly_natDegree : HR.charpoly.natDegree = 4 := by
  rw [HR_charpoly, Polynomial.natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℚ ℝ),
    charPoly_natDegree]

lemma HR_charpoly_ne_zero : HR.charpoly ≠ 0 :=
  ne_of_apply_ne natDegree (by rw [HR_charpoly_natDegree]; decide)

lemma eval_HR_cast (t : ℚ) :
    HR.charpoly.eval (algebraMap ℚ ℝ t) = algebraMap ℚ ℝ (charPoly.eval t) := by
  rw [HR_charpoly]
  exact eval_map_apply (f := algebraMap ℚ ℝ) (p := charPoly) t

/-- Number of positive real roots of `det(t I - A)`, counted with multiplicity.
For a real symmetric matrix these are exactly the positive eigenvalues of the
spectral theorem; see `posRealEigenvalueCount_eq_spectral`. -/
noncomputable def posRealEigenvalueCount {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) : ℕ :=
  Multiset.card (A.charpoly.roots.filter fun r => 0 < r)

lemma exists_isRoot_Ioo_pos_neg {a b : ℝ} (hab : a < b) {p : ℝ[X]}
    (ha : 0 < p.eval a) (hb : p.eval b < 0) :
    ∃ r, r ∈ Set.Ioo a b ∧ p.IsRoot r := by
  have h0 : (0 : ℝ) ∈ Set.Ioo (p.eval b) (p.eval a) := ⟨hb, ha⟩
  obtain ⟨r, hr, hr0⟩ :=
    intermediate_value_Ioo' hab.le (Polynomial.continuousOn _) h0
  exact ⟨r, hr, hr0⟩

lemma exists_isRoot_Ioo_neg_pos {a b : ℝ} (hab : a < b) {p : ℝ[X]}
    (ha : p.eval a < 0) (hb : 0 < p.eval b) :
    ∃ r, r ∈ Set.Ioo a b ∧ p.IsRoot r := by
  have h0 : (0 : ℝ) ∈ Set.Ioo (p.eval a) (p.eval b) := ⟨ha, hb⟩
  obtain ⟨r, hr, hr0⟩ :=
    intermediate_value_Ioo hab.le (Polynomial.continuousOn _) h0
  exact ⟨r, hr, hr0⟩

private lemma evalR (t : ℚ) :
    HR.charpoly.eval (algebraMap ℚ ℝ t) =
      algebraMap ℚ ℝ (t ^ 4 - 19 * t ^ 3 - 266 * t ^ 2 - 425 * t + 9) := by
  rw [eval_HR_cast, charPoly_eval]

lemma eval_neg8_pos : 0 < HR.charpoly.eval (algebraMap ℚ ℝ (-8)) := by
  rw [evalR]; norm_num

lemma eval_neg7_neg : HR.charpoly.eval (algebraMap ℚ ℝ (-7)) < 0 := by
  rw [evalR]; norm_num

lemma eval_neg2_neg : HR.charpoly.eval (algebraMap ℚ ℝ (-2)) < 0 := by
  rw [evalR]; norm_num

lemma eval_neg1_pos : 0 < HR.charpoly.eval (algebraMap ℚ ℝ (-1)) := by
  rw [evalR]; norm_num

lemma eval_zero_pos : 0 < HR.charpoly.eval (algebraMap ℚ ℝ 0) := by
  rw [evalR]; norm_num

lemma eval_one_neg : HR.charpoly.eval (algebraMap ℚ ℝ 1) < 0 := by
  rw [evalR]; norm_num

lemma eval_28_neg : HR.charpoly.eval (algebraMap ℚ ℝ 28) < 0 := by
  rw [evalR]; norm_num

lemma eval_29_pos : 0 < HR.charpoly.eval (algebraMap ℚ ℝ 29) := by
  rw [evalR]; norm_num

/-- `HR` has exactly two positive eigenvalues, counted with algebraic multiplicity. -/
theorem HR_posRealEigenvalueCount : posRealEigenvalueCount HR = 2 := by
  classical
  obtain ⟨r1, hr1, hroot1⟩ :=
    exists_isRoot_Ioo_pos_neg (a := algebraMap ℚ ℝ (-8)) (b := algebraMap ℚ ℝ (-7)) (by norm_num)
      eval_neg8_pos eval_neg7_neg
  obtain ⟨r2, hr2, hroot2⟩ :=
    exists_isRoot_Ioo_neg_pos (a := algebraMap ℚ ℝ (-2)) (b := algebraMap ℚ ℝ (-1)) (by norm_num)
      eval_neg2_neg eval_neg1_pos
  obtain ⟨r3, hr3, hroot3⟩ :=
    exists_isRoot_Ioo_pos_neg (a := algebraMap ℚ ℝ 0) (b := algebraMap ℚ ℝ 1) (by norm_num)
      eval_zero_pos eval_one_neg
  obtain ⟨r4, hr4, hroot4⟩ :=
    exists_isRoot_Ioo_neg_pos (a := algebraMap ℚ ℝ 28) (b := algebraMap ℚ ℝ 29) (by norm_num)
      eval_28_neg eval_29_pos
  have hr1_lt : r1 < -7 := hr1.2
  have hr1_gt : -8 < r1 := hr1.1
  have hr2_lt : r2 < -1 := hr2.2
  have hr2_gt : -2 < r2 := hr2.1
  have hr3_lt : r3 < 1 := hr3.2
  have hr3_gt : 0 < r3 := hr3.1
  have hr4_lt : r4 < 29 := hr4.2
  have hr4_gt : 28 < r4 := hr4.1
  have hne12 : r1 ≠ r2 := by linarith
  have hne13 : r1 ≠ r3 := by linarith
  have hne14 : r1 ≠ r4 := by linarith
  have hne23 : r2 ≠ r3 := by linarith
  have hne24 : r2 ≠ r4 := by linarith
  have hne34 : r3 ≠ r4 := by linarith
  let s : Finset ℝ := {r1, r2, r3, r4}
  have hs_card : s.card = 4 := by
    simp [s, Finset.card_insert_of_notMem, hne12, hne13, hne14, hne23, hne24, hne34]
  have hs_sub : s.val ⊆ HR.charpoly.roots := by
    intro x hx
    simp only [s, Finset.mem_val, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact (mem_roots HR_charpoly_ne_zero).2 hroot1
    · exact (mem_roots HR_charpoly_ne_zero).2 hroot2
    · exact (mem_roots HR_charpoly_ne_zero).2 hroot3
    · exact (mem_roots HR_charpoly_ne_zero).2 hroot4
  have hs_le : s.val ≤ HR.charpoly.roots := (Finset.val_le_iff_val_subset).2 hs_sub
  have hcard_roots : HR.charpoly.roots.card ≤ 4 := by
    simpa [HR_charpoly_natDegree] using card_roots' HR.charpoly
  have hroots : s.val = HR.charpoly.roots :=
    Multiset.eq_of_le_of_card_le hs_le (by simpa [← hs_card] using hcard_roots)
  have hneg1 : r1 < 0 := by linarith
  have hneg2 : r2 < 0 := by linarith
  have hpos3 : 0 < r3 := hr3_gt
  have hpos4 : 0 < r4 := by linarith
  have hfilter : HR.charpoly.roots.filter (fun r => 0 < r) = ({r3, r4} : Finset ℝ).val := by
    rw [← hroots, ← Finset.filter_val]
    congr
    ext x
    simp only [s, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hx, hxpos⟩
      rcases hx with rfl | rfl | rfl | rfl
      · exact absurd hxpos (not_lt_of_gt hneg1)
      · exact absurd hxpos (not_lt_of_gt hneg2)
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hpos3⟩
      · exact ⟨Or.inr (Or.inr (Or.inr rfl)), hpos4⟩
  have htwo : ({r3, r4} : Finset ℝ).card = 2 := by
    simp [Finset.card_insert_of_notMem, hne34]
  rw [posRealEigenvalueCount, hfilter]
  have hcard : Multiset.card (({r3, r4} : Finset ℝ).val) = ({r3, r4} : Finset ℝ).card := by
    rw [Finset.card_def]
  exact hcard.trans htwo

/-- For a real symmetric matrix, `posRealEigenvalueCount` is the number of
strictly positive spectral eigenvalues, counted with multiplicity. -/
theorem posRealEigenvalueCount_eq_spectral {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    posRealEigenvalueCount A =
      (Finset.univ.filter fun i => 0 < hA.eigenvalues i).card := by
  classical
  rw [posRealEigenvalueCount, hA.roots_charpoly_eq_eigenvalues, RCLike.ofReal_real_eq_id,
    Function.id_comp, Multiset.filter_map, Multiset.card_map, ← Finset.filter_val,
    ← Finset.card_def]
  simp [Function.comp]

end ZhangConjecture54
