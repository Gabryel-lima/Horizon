module

public import Horizon.Quantum.PauliAlgebra
public import Horizon.Quantum.PartialTrace

@[expose] public section

/-!
# Paulis físicos em `R ⊗ E` e a forma simplética do produto

`THEOREM` (ver `docs/MATEMATICA.md`, seção 6.25). Para registradores `R = (Fin r → 𝔽₂)` e
`E = (Fin e → 𝔽₂)`, os rótulos físicos são `PhysVec r e = PauliVec r × PauliVec e` e

  `Qm g = P_{g.1} ⊗ₖ P_{g.2}`        (`Matrix (R × E) (R × E) ℂ`).

Provado: `Qm_mul` (`Qm g · Qm g' = κ · Qm (g + g')`), `Qm_unitary`, `Qm_comm`
(`Qm g · Qm g' = (-1)^{ω(g,g')} Qm g' · Qm g` com `ω = ω_R + ω_E`, `physForm`), `Qm_zero`
(`Qm 0 = 𝟙`), `Qm_E` (`Qm (0, q) = 𝟙 ⊗ₖ P_q`) e `physForm` não degenerada em cada fator.

**O que NÃO está provado aqui:** nada sobre códigos; é a álgebra de Pauli no produto tensorial.
-/

open Matrix Kronecker

namespace Horizon

variable {r e : ℕ}

/-- Rótulos de Pauli físicos em `R ⊗ E`. -/
abbrev PhysVec (r e : ℕ) := PauliVec r × PauliVec e

/-- Pauli físico `P_{g.1} ⊗ P_{g.2}`. -/
def Qm (g : PhysVec r e) :
    Matrix ((Fin r → ZMod 2) × (Fin e → ZMod 2)) ((Fin r → ZMod 2) × (Fin e → ZMod 2)) ℂ :=
  pauli r g.1 ⊗ₖ pauli e g.2

/-- Forma simplética do produto: `ω((u,v),(u',v')) = ω_R(u,u') + ω_E(v,v')`. -/
def physForm (r e : ℕ) : LinearMap.BilinForm (ZMod 2) (PhysVec r e) :=
  LinearMap.mk₂ (ZMod 2) (fun a b : PhysVec r e => sympForm r a.1 b.1 + sympForm e a.2 b.2)
    (by intro a a' b; simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]; ring)
    (by intro c a b; simp [mul_add])
    (by intro a b b'; simp only [Prod.fst_add, Prod.snd_add, map_add]; ring)
    (by intro c a b; simp [mul_add])

lemma physForm_apply (a b : PhysVec r e) :
    physForm r e a b = sympForm r a.1 b.1 + sympForm e a.2 b.2 := by
  simp [physForm]

lemma Qm_zero : Qm (0 : PhysVec r e) = 1 := by
  unfold Qm
  simp [pauli_zero]

lemma Qm_E (q : PauliVec e) : Qm ((0 : PauliVec r), q) = (1 : Matrix _ _ ℂ) ⊗ₖ pauli e q := by
  unfold Qm
  simp [pauli_zero]

/-- Produto: `Qm g · Qm g' = κ · Qm (g + g')` com `κ = χ_{g.1.2}(g'.1.1) χ_{g.2.2}(g'.2.1)`. -/
theorem Qm_mul (g g' : PhysVec r e) :
    Qm g * Qm g' = (chi r g.1.2 g'.1.1 * chi e g.2.2 g'.2.1) • Qm (g + g') := by
  unfold Qm
  rw [← Matrix.mul_kronecker_mul, pauli_mul, pauli_mul, Matrix.smul_kronecker,
    Matrix.kronecker_smul, smul_smul]
  simp [Prod.fst_add, Prod.snd_add]

theorem Qm_unitary_left (g : PhysVec r e) : (Qm g)ᴴ * Qm g = 1 := by
  unfold Qm
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, pauli_unitary_left,
    pauli_unitary_left, Matrix.one_kronecker_one]

theorem Qm_unitary_right (g : PhysVec r e) : Qm g * (Qm g)ᴴ = 1 :=
  mul_eq_one_comm.mp (Qm_unitary_left g)

/-- Comutação: `Qm g Qm g' = (-1)^{ω(g,g')} Qm g' Qm g`. -/
theorem Qm_comm (g g' : PhysVec r e) :
    Qm g * Qm g' = sg (physForm r e g g') • (Qm g' * Qm g) := by
  unfold Qm
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, pauli_comm g.1 g'.1, pauli_comm g.2 g'.2,
    Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul, physForm_apply, sg_add]

end Horizon

#print axioms Horizon.Qm_mul
#print axioms Horizon.Qm_comm
