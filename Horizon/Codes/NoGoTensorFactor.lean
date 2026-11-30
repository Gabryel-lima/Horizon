module

public import Mathlib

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

A prova fica como exercício em `Horizon/Exercises/NoGoTensorFactor.lean`.
Quando estiver pronta, mova-a para cá e remova o `sorry`.
-/

open Matrix Kronecker

namespace Horizon

theorem noGo_tensorFactor {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [Nonempty m] [Nonempty n]
    (A : Matrix m m ℂ) (B : Matrix n n ℂ)
    (h : A ⊗ₖ (1 : Matrix n n ℂ) = (1 : Matrix m m ℂ) ⊗ₖ B) :
    ∃ c : ℂ, A = c • (1 : Matrix m m ℂ) ∧ B = c • (1 : Matrix n n ℂ) := by
  sorry

end Horizon
