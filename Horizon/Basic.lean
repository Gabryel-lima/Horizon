module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Basic.Complex.Basic

@[expose] public section

/-!
# Horizon.Basic

Teste de fumaça do ambiente: confirma que Mathlib, matrizes complexas e o
produto de Kronecker estão disponíveis. Nenhum `sorry` aqui.
-/

open Matrix Kronecker

namespace Horizon

/-- `1 ⊗ 1 = 1`: o produto de Kronecker de identidades é a identidade. -/
theorem one_kron_one (m n : Type*) [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] :
    (1 : Matrix m m ℂ) ⊗ₖ (1 : Matrix n n ℂ) = 1 :=
  Matrix.one_kronecker_one

end Horizon
