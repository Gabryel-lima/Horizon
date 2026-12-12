module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Basic.Complex.Basic

@[expose] public section

/-!
# Lema 0 — impossibilidade de reconstruir um fator tensorial

`THEOREM-alvo` (PLANO_DE_PESQUISA.md, seção 6).

Se `A ⊗ 1 = 1 ⊗ B` em `ℂ^m ⊗ ℂ^n`, então `A` e `B` são o mesmo múltiplo
da identidade. Leitura física: um operador num fator que não acessamos (`B`)
não tem representante não trivial no fator que acessamos (`A`).

Note as hipóteses `Nonempty m` e `Nonempty n`: sem elas o enunciado é FALSO
(se `m` é vazio, os dois lados são a matriz vazia e `B` é arbitrário).
Este é um exemplo de "hipótese escondida" que o Lean obriga a explicitar.

Prova em cinco passos (versão comentada para estudo; o roteiro do exercício
está em `Horizon/Exercises/KroneckerIdentidade.lean`):

1. entrada a entrada: `A i j * δ_{kl} = δ_{ij} * B k l`;
2. `i ≠ j` (com `k = l`) dá `A i j = 0`   — usa `Nonempty n`;
3. `k ≠ l` (com `i = j`) dá `B k l = 0`   — usa `Nonempty m`;
4. `i = j`, `k = l` dá `A i i = B k k`, logo todas as diagonais são iguais;
5. conclui-se `A = c • 1` e `B = c • 1` com `c := A i₀ i₀`.
-/

open Matrix Kronecker

namespace Horizon

theorem kron_one_eq_one_kron {m n : Type*} [Fintype m] [Fintype n]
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

end Horizon

#print axioms Horizon.kron_one_eq_one_kron
