module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Data.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Basic.Complex.Basic

@[expose] public section

/-!
# Traço parcial (marco M1)

`THEOREM` (M1 do plano). Matrizes indexadas por `r × e` (sistema `R` ⊗ sistema `E`).

* `traceE X` = `Tr_E X`, matriz em `R`:  `(Tr_E X) i j = ∑ a, X (i,a) (j,a)`.
* `traceR X` = `Tr_R X`, matriz em `E`:  `(Tr_R X) a b = ∑ i, X (i,a) (i,b)`.

Propriedades provadas aqui (ver `docs/MATEMATICA.md`, seção 3):

* `trace_traceR`, `trace_traceE`: o traço parcial preserva o traço total;
* `trace_mul_traceR`: `Tr(Y · Tr_R X) = Tr((1 ⊗ Y) X)`  — a identidade que liga o
  canal complementar ao operador `V†(1 ⊗ Y)V` de Knill–Laflamme;
* `trace_mul_traceE`: `Tr(A · Tr_E X) = Tr((A ⊗ 1) X)`;
* `traceR_kronecker`: `Tr_R(A ⊗ B) = Tr(A) • B`  e  `traceE_kronecker`: `Tr_E(A ⊗ B) = Tr(B) • A`;
* `posSemidef_traceR`: o traço parcial de uma matriz semidefinida positiva é semidefinida positiva.
-/

open Matrix Kronecker
open scoped ComplexOrder

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Horizon

variable {r e : Type*} [Fintype r] [Fintype e]

/-- Traço sobre `E`: `(Tr_E X) i j = ∑ a, X (i,a) (j,a)`. -/
def traceE (X : Matrix (r × e) (r × e) ℂ) : Matrix r r ℂ :=
  Matrix.of fun i j => ∑ a, X (i, a) (j, a)

/-- Traço sobre `R`: `(Tr_R X) a b = ∑ i, X (i,a) (i,b)`. -/
def traceR (X : Matrix (r × e) (r × e) ℂ) : Matrix e e ℂ :=
  Matrix.of fun a b => ∑ i, X (i, a) (i, b)

@[simp] lemma traceE_apply (X : Matrix (r × e) (r × e) ℂ) (i j : r) :
    traceE X i j = ∑ a, X (i, a) (j, a) := rfl

@[simp] lemma traceR_apply (X : Matrix (r × e) (r × e) ℂ) (a b : e) :
    traceR X a b = ∑ i, X (i, a) (i, b) := rfl

lemma traceE_add (X Y : Matrix (r × e) (r × e) ℂ) :
    traceE (X + Y) = traceE X + traceE Y := by
  ext i j; simp [Finset.sum_add_distrib]

lemma traceR_add (X Y : Matrix (r × e) (r × e) ℂ) :
    traceR (X + Y) = traceR X + traceR Y := by
  ext a b; simp [Finset.sum_add_distrib]

lemma traceE_smul (c : ℂ) (X : Matrix (r × e) (r × e) ℂ) :
    traceE (c • X) = c • traceE X := by
  ext i j; simp [Finset.mul_sum]

lemma traceR_smul (c : ℂ) (X : Matrix (r × e) (r × e) ℂ) :
    traceR (c • X) = c • traceR X := by
  ext a b; simp [Finset.mul_sum]

/-- O traço parcial sobre `R` preserva o traço total. -/
lemma trace_traceR (X : Matrix (r × e) (r × e) ℂ) : (traceR X).trace = X.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, traceR_apply, Fintype.sum_prod_type]
  exact Finset.sum_comm

/-- O traço parcial sobre `E` preserva o traço total. -/
lemma trace_traceE (X : Matrix (r × e) (r × e) ℂ) : (traceE X).trace = X.trace := by
  simp [Matrix.trace, Fintype.sum_prod_type]

variable [DecidableEq r] [DecidableEq e]

/-- Permutação de somas triplas (usada nas provas de traço parcial). -/
private lemma sum3_perm (F : e → e → r → ℂ) :
    ∑ a, ∑ b, ∑ i, F a b i = ∑ i, ∑ a, ∑ b, F a b i := by
  calc ∑ a, ∑ b, ∑ i, F a b i = ∑ a, ∑ i, ∑ b, F a b i :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ i, ∑ a, ∑ b, F a b i := Finset.sum_comm

/-- Identidade central: `Tr(Y · Tr_R X) = Tr((1 ⊗ Y) X)`. -/
lemma trace_mul_traceR (Y : Matrix e e ℂ) (X : Matrix (r × e) (r × e) ℂ) :
    (Y * traceR X).trace = (((1 : Matrix r r ℂ) ⊗ₖ Y) * X).trace := by
  simp [Matrix.trace, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply,
    Finset.mul_sum, ite_mul, mul_comm]
  exact sum3_perm (fun a b i => Y a b * X (i, b) (i, a))

/-- `Tr(A · Tr_E X) = Tr((A ⊗ 1) X)`. -/
lemma trace_mul_traceE (A : Matrix r r ℂ) (X : Matrix (r × e) (r × e) ℂ) :
    (A * traceE X).trace = ((A ⊗ₖ (1 : Matrix e e ℂ)) * X).trace := by
  simp [Matrix.trace, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply,
    Finset.mul_sum, mul_ite]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm

lemma traceR_kronecker (A : Matrix r r ℂ) (B : Matrix e e ℂ) :
    traceR (A ⊗ₖ B) = A.trace • B := by
  ext a b
  simp [Matrix.trace, Finset.sum_mul]

lemma traceE_kronecker (A : Matrix r r ℂ) (B : Matrix e e ℂ) :
    traceE (A ⊗ₖ B) = B.trace • A := by
  ext i j
  simp [Matrix.trace, Finset.mul_sum, mul_comm]

/-- Um traço parcial é determinado pelos seus "testes" `Y ↦ Tr(Y · Tr_R X)`. -/
lemma eq_of_trace_mul_eq {n : Type*} [Fintype n] [DecidableEq n]
    {M N : Matrix n n ℂ} (h : ∀ Y : Matrix n n ℂ, (Y * M).trace = (Y * N).trace) :
    M = N := by
  ext a b
  have := h (Matrix.single b a 1)
  simpa [Matrix.trace_single_mul] using this

/-- Isometria "fatia `i`": `B i : ℂ^e → ℂ^r ⊗ ℂ^e`, `|b⟩ ↦ |i⟩|b⟩`. -/
def sliceR (i : r) : Matrix (r × e) e ℂ :=
  Matrix.of fun p b => if p = (i, b) then 1 else 0

lemma traceR_eq_sum_slices (X : Matrix (r × e) (r × e) ℂ) :
    traceR X = ∑ i, (sliceR i)ᴴ * X * sliceR i := by
  ext a b
  simp [sliceR, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]

/-- O traço parcial `Tr_R` de uma matriz semidefinida positiva é semidefinida positiva. -/
lemma posSemidef_traceR {X : Matrix (r × e) (r × e) ℂ} (hX : X.PosSemidef) :
    (traceR X).PosSemidef := by
  rw [traceR_eq_sum_slices]
  exact Matrix.posSemidef_sum _ fun i _ => hX.conjTranspose_mul_mul_same _

end Horizon

#print axioms Horizon.trace_mul_traceR
#print axioms Horizon.posSemidef_traceR
