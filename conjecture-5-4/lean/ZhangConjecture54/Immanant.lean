/-
The immanant `Imm_{(2,1)} G_{(3,3,3,3)}` in four variables.

Hook Schur functions `s_{(a|b)} = s_{(a+1, 1^b)}` are summed over semistandard
Young tableaux of hook shape. The character `χ^{(2,1)}` is the Frobenius formula
`∑_{σ ∈ S_2} sgn(σ) · ξ_{ν - id + σ}`, where `ξ` is the Young permutation
character. The Giambelli matrix is `G_{ij} = s_{(α_i | β_j)}` with Frobenius
coordinates `α = (2,1,0)`, `β = (3,2,1)`, and
`Imm = ∑_{w ∈ S_3} χ(w) ∏_i G_{i, w(i)}`.

The sixteen coefficients that appear in the Hessian are checked by decision
procedures (`decide`, or `native_decide` if the product is too large for the
kernel). Everything else — the identification of those coefficients with the
Hessian of `∂^I N(Imm)`, and the eigenvalue count — is proved without it.
-/

import ZhangConjecture54.Normalize

import Mathlib.Data.Fintype.Basic
import Mathlib.LinearAlgebra.Matrix.Notation

namespace ZhangConjecture54

open MvPolynomial

abbrev E := Fin 4 → ℕ

def coeffStep (m : E) (a : ℤ) (t : E × ℤ) : ℤ :=
  a + if t.1 = m then t.2 else 0

def sCoeff (p : List (E × ℤ)) (e : E) : ℤ :=
  p.foldl (coeffStep e) 0

def sMul (p q : List (E × ℤ)) : List (E × ℤ) :=
  p.flatMap fun a => q.map fun b => (fun i => a.1 i + b.1 i, a.2 * b.2)

def sScale (c : ℤ) (p : List (E × ℤ)) : List (E × ℤ) :=
  p.map fun t => (t.1, c * t.2)

/-- Weakly increasing sequences of length `k` drawn from a list, in order.
`fuel` is a structural bound so the recursion reduces in the kernel. -/
def combsWithRep : ℕ → List (Fin 4) → ℕ → List (List (Fin 4))
  | 0, _, _ => []
  | _ + 1, _, 0 => [[]]
  | _ + 1, [], _ + 1 => []
  | fuel + 1, x :: xs, k + 1 =>
      (combsWithRep fuel (x :: xs) k).map (fun t => x :: t) ++ combsWithRep fuel xs (k + 1)

/-- Strictly increasing sequences of length `k` drawn from a list, in order. -/
def combs : ℕ → List (Fin 4) → ℕ → List (List (Fin 4))
  | 0, _, _ => []
  | _ + 1, _, 0 => [[]]
  | _ + 1, [], _ + 1 => []
  | fuel + 1, x :: xs, k + 1 =>
      (combs fuel xs k).map (fun t => x :: t) ++ combs fuel xs (k + 1)

def enumFuel : ℕ := 32

def vals : List (Fin 4) := [0, 1, 2, 3]

def content (cells : List (Fin 4)) : E :=
  fun i => (cells.filter (· = i)).length

/-- Exponent vectors of the SSYT of hook shape `(a + 1, 1^b)` in four variables.
The corner entry is `c`, the arm is weakly increasing and at least `c`, and the
leg is strictly increasing and greater than `c`. -/
def hookExps (a b : ℕ) : List E :=
  vals.flatMap fun c =>
    let armSrc := vals.filter (fun x => c ≤ x)
    let legSrc := vals.filter (fun x => c < x)
    (combsWithRep enumFuel armSrc a).flatMap fun arm =>
      (combs enumFuel legSrc b).map fun leg => content (c :: (arm ++ leg))

def hookSparse (a b : ℕ) : List (E × ℤ) :=
  (hookExps a b).map fun e => (e, 1)

/-- Tableau counts for the nine hooks that occur in `G_{(3,3,3,3)}`. -/
theorem hookExps_length_23 : (hookExps 2 3).length = 10 := by native_decide

theorem hookExps_length_12 : (hookExps 1 2).length = 15 := by native_decide

theorem hookExps_length_01 : (hookExps 0 1).length = 6 := by native_decide

theorem hookExps_length_22 : (hookExps 2 2).length = 36 := by native_decide

theorem hookExps_length_11 : (hookExps 1 1).length = 20 := by native_decide

theorem hookExps_length_03 : (hookExps 0 3).length = 1 := by native_decide

theorem hookExps_length_21 : (hookExps 2 1).length = 45 := by native_decide

theorem hookExps_length_13 : (hookExps 1 3).length = 4 := by native_decide

theorem hookExps_length_02 : (hookExps 0 2).length = 4 := by native_decide

/-! ### Frobenius character of the partition `(2, 1)` -/

def colors : List (Fin 3 → Fin 2) :=
  [0, 1].flatMap fun a =>
    [0, 1].flatMap fun b =>
      [0, 1].map fun c => ![a, b, c]

def countColor (lab : Fin 3 → Fin 2) (t : Fin 2) : ℕ :=
  ([0, 1, 2] : List (Fin 3)).foldl (fun acc i => acc + if lab i = t then 1 else 0) 0

/-- Young permutation character: colorings with the given color counts fixed by `w`. -/
def youngPerm (comp : Fin 2 → ℕ) (w : Fin 3 → Fin 3) : ℤ :=
  (colors.filter fun lab =>
      countColor lab 0 = comp 0 ∧ countColor lab 1 = comp 1 ∧
        lab (w 0) = lab 0 ∧ lab (w 1) = lab 1 ∧ lab (w 2) = lab 2).length

/-- `χ^{(2,1)}(w) = ξ_{(2,1)}(w) - ξ_{(3,0)}(w)`, the `L = 2` Frobenius formula. -/
def chi (w : Fin 3 → Fin 3) : ℤ :=
  let comp (s : Fin 2 → Fin 2) : Fin 2 → ℕ := fun i =>
    (if i = 0 then 2 else 1) - i.val + (s i).val
  youngPerm (comp id) w + (-1) * youngPerm (comp ![1, 0]) w

/-- The six permutations of `Fin 3`, listed as functions. -/
def perms : List (Fin 3 → Fin 3) :=
  [id, ![1, 0, 2], ![2, 1, 0], ![0, 2, 1], ![1, 2, 0], ![2, 0, 1]]

theorem perms_nodup : perms.Nodup := by decide

theorem mem_perms_iff (w : Fin 3 → Fin 3) : w ∈ perms ↔ Function.Bijective w := by
  decide +revert

theorem chi_id : chi id = 2 := by decide

theorem chi_transpositions :
    chi ![1, 0, 2] = 0 ∧ chi ![2, 1, 0] = 0 ∧ chi ![0, 2, 1] = 0 := by decide

theorem chi_three_cycles : chi ![1, 2, 0] = -1 ∧ chi ![2, 0, 1] = -1 := by decide

/-! ### Giambelli immanant -/

def alphaF : Fin 3 → ℕ := ![2, 1, 0]

def betaF : Fin 3 → ℕ := ![3, 2, 1]

def giambelli (i j : Fin 3) : List (E × ℤ) :=
  hookSparse (alphaF i) (betaF j)

/-- `∑_{w ∈ S_3} χ^{(2,1)}(w) ∏_{i=0}^{2} s_{(α_i | β_{w i})}`. -/
def immanantSparse : List (E × ℤ) :=
  perms.flatMap fun w =>
    sScale (chi w)
      (sMul (sMul (giambelli 0 (w 0)) (giambelli 1 (w 1))) (giambelli 2 (w 2)))

def HZ : Matrix (Fin 4) (Fin 4) ℤ :=
  !![0, 0, 2, 3;
     0, 0, 3, 6;
     2, 3, 3, 16;
     3, 6, 16, 16]

def hessE (i j : Fin 4) : E :=
  fun k => alpha k + (if k = i then 1 else 0) + (if k = j then 1 else 0)

/-- The sixteen Hessian coefficients of `Imm_{(2,1)} G_{(3,3,3,3)}`. -/
theorem sparse_hess : ∀ i j : Fin 4, sCoeff immanantSparse (hessE i j) = HZ i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> native_decide

/-! ### Passage to `MvPolynomial` -/

noncomputable def toMv : List (E × ℤ) → MvPolynomial (Fin 4) ℤ
  | [] => 0
  | (e, c) :: tl => monomial (expF e) c + toMv tl

lemma sCoeff_nil (e : E) : sCoeff [] e = 0 := rfl

lemma sCoeff_foldl (tl : List (E × ℤ)) (m : E) (acc : ℤ) :
    List.foldl (coeffStep m) acc tl = acc + List.foldl (coeffStep m) 0 tl := by
  induction tl generalizing acc with
  | nil =>
    rw [List.foldl_nil, List.foldl_nil, add_zero]
  | cons t tl ih =>
    calc
      List.foldl (coeffStep m) acc (t :: tl)
          = List.foldl (coeffStep m) (coeffStep m acc t) tl := by rw [List.foldl_cons]
      _ = coeffStep m acc t + List.foldl (coeffStep m) 0 tl := ih _
      _ = acc + (coeffStep m 0 t + List.foldl (coeffStep m) 0 tl) := by
        simp [coeffStep, zero_add]; ring
      _ = acc + List.foldl (coeffStep m) (coeffStep m 0 t) tl := by rw [← ih]
      _ = acc + List.foldl (coeffStep m) 0 (t :: tl) := by rw [← List.foldl_cons]

lemma sCoeff_cons (hd : E × ℤ) (tl : List (E × ℤ)) (m : E) :
    sCoeff (hd :: tl) m = (if hd.1 = m then hd.2 else 0) + sCoeff tl m := by
  unfold sCoeff
  rw [List.foldl_cons, sCoeff_foldl, coeffStep, zero_add]

lemma coeff_toMv (p : List (E × ℤ)) (e : E) :
    (toMv p).coeff (expF e) = sCoeff p e := by
  induction p with
  | nil => simp [toMv, sCoeff]
  | cons hd tl ih =>
    obtain ⟨e', c⟩ := hd
    rw [toMv, MvPolynomial.coeff_add, ih, coeff_monomial, sCoeff_cons]
    by_cases h : expF e' = expF e
    · have he : e' = e := expF_injective h
      simp [he, h]
    · have he : e' ≠ e := fun h' => h (congrArg expF h')
      simp [he, h]

noncomputable def immanantMv : MvPolynomial (Fin 4) ℤ := toMv immanantSparse

noncomputable def immanantQ : MvPolynomial (Fin 4) ℚ :=
  immanantMv.map (Int.castRingHom ℚ)

lemma immanantQ_coeff (e : E) :
    immanantQ.coeff (expF e) = (sCoeff immanantSparse e : ℚ) := by
  simp [immanantQ, immanantMv, coeff_map, coeff_toMv]

lemma hessMonom (i j : Fin 4) :
    expF alpha + Finsupp.single i 1 + Finsupp.single j 1 = expF (hessE i j) := by
  ext k
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [expF_apply, Finsupp.single_apply, hessE, alpha]

lemma H_of_HZ (i j : Fin 4) : (HZ i j : ℚ) = H i j := by
  fin_cases i <;> fin_cases j <;> simp [HZ, H]

theorem immanantQ_hess (i j : Fin 4) :
    immanantQ.coeff (expF alpha + Finsupp.single i 1 + Finsupp.single j 1) = H i j := by
  rw [hessMonom, immanantQ_coeff, sparse_hess, H_of_HZ]

end ZhangConjecture54
