module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Basic.Complex.Basic

@[expose] public section

/-!
# Exercício: Lema 0 — `A ⊗ 1 = 1 ⊗ B` força `A = c·1` e `B = c·1`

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
  -- 1. entrada a entrada
  have key : ∀ i j : m, ∀ k l : n,
      A i j * (1 : Matrix n n ℂ) k l = (1 : Matrix m m ℂ) i j * B k l := by
    intro i j k l
    have := congrFun (congrFun h (i, k)) (j, l)
    simpa [Matrix.kroneckerMap_apply] using this
  -- 2. A é diagonal (aqui se usa `Nonempty n`, para escolher um k)
  obtain ⟨k₀⟩ := ‹Nonempty n›
  have hA : ∀ i j : m, i ≠ j → A i j = 0 := by
    intro i j hij
    have := key i j k₀ k₀
    simpa [Matrix.one_apply, hij] using this
  -- 3. B é diagonal
  obtain ⟨i₀⟩ := ‹Nonempty m›
  have hB : ∀ k l : n, k ≠ l → B k l = 0 := by
    intro k l hkl
    have := key i₀ i₀ k l
    simpa [Matrix.one_apply, hkl] using this.symm
  -- 4. diagonais iguais a uma constante
  have hd : ∀ i : m, ∀ k : n, A i i = B k k := by
    intro i k
    simpa using key i i k k
  refine ⟨A i₀ i₀, ?_, ?_⟩
  · ext i j
    by_cases hij : i = j
    · subst hij
      simp [hd i k₀, hd i₀ k₀]
    · simp [hA i j hij, hij]
  · ext k l
    by_cases hkl : k = l
    · subst hkl
      simp [← hd i₀ k]
    · simp [hB k l hkl, hkl]

end Horizon.Exercises
