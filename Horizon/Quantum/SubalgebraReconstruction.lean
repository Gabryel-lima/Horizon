module

public import Horizon.Quantum.Reconstruction

@[expose] public section

/-!
# Reconstrução de subálgebras: marcos A0 e A1

`THEOREM` (ver `PLANO_DE_PESQUISA.md` §22.3 e `docs/MATEMATICA.md` §6.33).

Enunciado-alvo (Harlow, arXiv:1607.03901, Teorema 5.1; Bény–Kempf–Kribs, arXiv:quant-ph/0608071,
Teorema 2): uma álgebra `𝒜` de operadores do interior é reconstruível em `R` se, e somente se,
tudo o que `E` enxerga, os operadores `V† (1 ⊗ y) V`, comuta com `𝒜`.

* **A0 (ida):** `Reconstructible V a → ∀ y, Commute a (seenByE V y)`. Não usa que `V` é isometria.
* **A1 (exemplo que separa):** no **código de cópia clássica** `|i⟩ ↦ |i⟩_R |i⟩_E`, toda matriz
  diagonal é reconstruível em `R`, mas nenhum `|i⟩⟨j|` com `i ≠ j` é. Logo, para `|L| ≥ 2`, `E` **não** é
  cego (pelo Teorema 1), e o teorema de subálgebras não é o teorema antigo.

`Reconstructible V a` é a forma **forte, com o mesmo `R` para `a` e `a†`**, igual à usada em
`reconstruction_iff_blind`. Não é a forma fraca `V† (R ⊗ 1) V = a`.
-/

open Matrix Kronecker

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Horizon

variable {l r e : Type*} [Fintype l] [Fintype r] [Fintype e]
  [DecidableEq l] [DecidableEq r] [DecidableEq e]

/-- O que `E` enxerga, vendo como operador no interior: `V† (1 ⊗ y) V`. -/
def seenByE (V : Matrix (r × e) l ℂ) (y : Matrix e e ℂ) : Matrix l l ℂ :=
  Vᴴ * ((1 : Matrix r r ℂ) ⊗ₖ y) * V

/-- `a` é reconstruível em `R`: existe `R` com `(R ⊗ 1) V = V a` e, com o **mesmo** `R`,
`(R† ⊗ 1) V = V a†`. -/
def Reconstructible (V : Matrix (r × e) l ℂ) (a : Matrix l l ℂ) : Prop :=
  ∃ R : Matrix r r ℂ,
    (R ⊗ₖ (1 : Matrix e e ℂ)) * V = V * a ∧ (Rᴴ ⊗ₖ (1 : Matrix e e ℂ)) * V = V * aᴴ

/-- **A0.** Reconstruível em `R` ⇒ comuta com tudo o que `E` enxerga. (Sem hipótese de isometria.) -/
theorem commute_seenByE_of_reconstructible {V : Matrix (r × e) l ℂ} {a : Matrix l l ℂ}
    (h : Reconstructible V a) (y : Matrix e e ℂ) : Commute a (seenByE V y) := by
  obtain ⟨R, h1, h2⟩ := h
  have h3 : Vᴴ * (R ⊗ₖ (1 : Matrix e e ℂ)) = a * Vᴴ := by
    have := congrArg Matrix.conjTranspose h2
    simpa [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker] using this
  have hc : (R ⊗ₖ (1 : Matrix e e ℂ)) * ((1 : Matrix r r ℂ) ⊗ₖ y)
      = ((1 : Matrix r r ℂ) ⊗ₖ y) * (R ⊗ₖ (1 : Matrix e e ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    simp
  unfold seenByE
  show a * (Vᴴ * ((1 : Matrix r r ℂ) ⊗ₖ y) * V) = Vᴴ * ((1 : Matrix r r ℂ) ⊗ₖ y) * V * a
  calc a * (Vᴴ * ((1 : Matrix r r ℂ) ⊗ₖ y) * V)
      = (a * Vᴴ) * ((1 : Matrix r r ℂ) ⊗ₖ y) * V := by simp only [Matrix.mul_assoc]
    _ = Vᴴ * ((R ⊗ₖ (1 : Matrix e e ℂ)) * ((1 : Matrix r r ℂ) ⊗ₖ y)) * V := by
        rw [← h3]; simp only [Matrix.mul_assoc]
    _ = Vᴴ * (((1 : Matrix r r ℂ) ⊗ₖ y) * (R ⊗ₖ (1 : Matrix e e ℂ))) * V := by rw [hc]
    _ = Vᴴ * ((1 : Matrix r r ℂ) ⊗ₖ y) * ((R ⊗ₖ (1 : Matrix e e ℂ)) * V) := by
        simp only [Matrix.mul_assoc]
    _ = Vᴴ * ((1 : Matrix r r ℂ) ⊗ₖ y) * V * a := by rw [h1]; simp only [Matrix.mul_assoc]

/-! ### A1: código de cópia clássica -/

/-- Código de cópia clássica `|i⟩ ↦ |i⟩_R |i⟩_E`. -/
def copyCode (l : Type*) [DecidableEq l] : Matrix (l × l) l ℂ :=
  Matrix.of fun p m => if p.1 = m ∧ p.2 = m then 1 else 0

lemma copyCode_isometry : (copyCode l)ᴴ * copyCode l = 1 := by
  ext m m'
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, copyCode, Matrix.of_apply,
    Fintype.sum_prod_type, ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq', Matrix.one_apply]
  by_cases h : m = m'
  · subst h; simp
  · simp [h, Ne.symm h]

/-- No código de cópia, `E` enxerga a diagonal de `y`: `V† (1 ⊗ y) V = diag (y_{mm})`. -/
lemma seenByE_copyCode (y : Matrix l l ℂ) :
    seenByE (copyCode l) y = Matrix.diagonal fun m => y m m := by
  ext m m'
  simp [seenByE, Matrix.mul_apply, Matrix.conjTranspose_apply, copyCode, Matrix.of_apply,
    Fintype.sum_prod_type, ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.diagonal_apply]
  by_cases h : m = m'
  · subst h; simp
  · simp [h, Ne.symm h]

lemma kron_diagonal_copyCode (f : l → ℂ) :
    (Matrix.diagonal f ⊗ₖ (1 : Matrix l l ℂ)) * copyCode l = copyCode l * Matrix.diagonal f := by
  ext ⟨i, j⟩ m
  simp [Matrix.mul_apply, copyCode, Matrix.of_apply, Fintype.sum_prod_type, ite_and,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.diagonal_apply]
  by_cases hi : i = m <;> by_cases hj : j = m <;> simp [hi, hj]

/-- **A1 (positivo).** No código de cópia, toda matriz diagonal é reconstruível em `R`. -/
theorem copyCode_diagonal_reconstructible (f : l → ℂ) :
    Reconstructible (copyCode l) (Matrix.diagonal f) := by
  refine ⟨Matrix.diagonal f, kron_diagonal_copyCode f, ?_⟩
  rw [Matrix.diagonal_conjTranspose]
  exact kron_diagonal_copyCode (star f)

/-- **A1 (negativo).** No código de cópia, nenhum `|i⟩⟨j|` com `i ≠ j` é reconstruível em `R`. -/
theorem copyCode_offdiagonal_not_reconstructible {i j : l} (hij : i ≠ j) :
    ¬ Reconstructible (copyCode l) (Matrix.single i j (1 : ℂ)) := by
  intro h
  have hc := commute_seenByE_of_reconstructible h (Matrix.single i i (1 : ℂ))
  rw [seenByE_copyCode] at hc
  have := congrFun (congrFun hc.eq i) j
  simp [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.single_apply, hij, hij.symm] at this

/-- **A1 (síntese).** No código de cópia com `|L| ≥ 2`: a subálgebra das diagonais é reconstruível,
a álgebra inteira não é, e `E` **não** é cego. Separa o teorema de subálgebras do Teorema 1. -/
theorem copyCode_separates [Nontrivial l] :
    (∀ f : l → ℂ, Reconstructible (copyCode l) (Matrix.diagonal f)) ∧
    ¬ (∀ a : Matrix l l ℂ, Reconstructible (copyCode l) a) ∧
    ¬ ∃ ω : Matrix l l ℂ, IsBlind (copyCode l) ω := by
  obtain ⟨i, j, hij⟩ := exists_pair_ne l
  have hnot : ¬ (∀ a : Matrix l l ℂ, Reconstructible (copyCode l) a) :=
    fun h => copyCode_offdiagonal_not_reconstructible hij (h _)
  refine ⟨copyCode_diagonal_reconstructible, hnot, fun hb => hnot ?_⟩
  have := (reconstruction_iff_blind (copyCode_isometry (l := l))).2 hb
  exact fun a => this a

end Horizon

#print axioms Horizon.commute_seenByE_of_reconstructible
#print axioms Horizon.copyCode_diagonal_reconstructible
#print axioms Horizon.copyCode_offdiagonal_not_reconstructible
#print axioms Horizon.copyCode_separates
