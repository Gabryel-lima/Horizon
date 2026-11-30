module

public import Mathlib

@[expose] public section

/-!
# Exercício: Lema 0

Roteiro sugerido (prove cada passo como um `have`):

1. Entrada a entrada: `(A ⊗ₖ 1) (i,k) (j,l) = A i j * (1 : Matrix n n ℂ) k l`
   (`Matrix.kroneckerMap_apply`, `Matrix.one_apply`).
2. Fora da diagonal de `A`: se `i ≠ j`, avalie `h` em `((i,k),(j,k))` ⇒ `A i j = 0`.
3. Fora da diagonal de `B`: se `k ≠ l`, avalie `h` em `((i,k),(i,l))` ⇒ `B k l = 0`.
4. Diagonal: `A i i = B k k` para todo `i, k` ⇒ todas iguais a uma constante `c`.
   Escolha `c := A i₀ i₀` com `i₀ : m` vindo de `Nonempty m`.
5. Conclua com `Matrix.ext` (ou `ext i j`) e `Matrix.smul_apply`.

Pergunta para pensar: em qual passo você usa `Nonempty n`?
-/

open Matrix Kronecker

namespace Horizon.Exercises

example {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [Nonempty m] [Nonempty n]
    (A : Matrix m m ℂ) (B : Matrix n n ℂ)
    (h : A ⊗ₖ (1 : Matrix n n ℂ) = (1 : Matrix m m ℂ) ⊗ₖ B) :
    ∃ c : ℂ, A = c • (1 : Matrix m m ℂ) ∧ B = c • (1 : Matrix n n ℂ) := by
  sorry

end Horizon.Exercises
