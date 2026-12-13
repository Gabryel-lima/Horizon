module

public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Basic.Real.Basic

@[expose] public section

/-!
# Dualidade simplética sobre `𝔽₂`: `|S| · |S^⊥| = 4^k`

`THEOREM` (ver `docs/MATEMATICA.md`, seção 6.20).

Paulis em `k` qubits, módulo fase, são vetores `(x, z) ∈ 𝔽₂^k × 𝔽₂^k` (`PauliVec k`); dois Paulis
**comutam** se e somente se a forma simplética `⟨a, b⟩ = x_a·z_b + z_a·x_b` é nula.

Provado (sem `sorry`):

* `sympForm k`: a forma simplética como `BilinForm (ZMod 2)`;
* `sympForm_nondegenerate`: é **não degenerada**;
* `card_mul_card_orthogonal`: para todo subespaço (subgrupo de Paulis) `S`,
  **`|S| · |S^⊥| = 4^k`** (cardinalidades);
* `card_orthogonal_div`: `|S^⊥| / 4^k = 1/|S|` (em `ℝ`).

Consequência usada em §7.28: se a recuperação de Petz de um código estabilizador agir como a
**projeção sobre o comutante** de `S` (preserva os Paulis em `S^⊥`, anula os demais — verificado
numericamente em §7.28, **não** provado), então `F_e = |S^⊥| / 4^k = 1/|S|`.

**O que NÃO está provado aqui:** o fato físico de que `Petz ∘ 𝒩` é essa projeção (H17, numérico), a
identidade `F_e = (1/4^k) Σ_a Λ_aa` (PTM) e a identificação "subgrupo de Paulis = subespaço,
comutante = `orthogonal`"; só a aritmética simplética (a identidade de contagem) está formalizada.
-/

open Module

set_option linter.unusedSectionVars false

namespace Horizon

/-- Paulis de `k` qubits módulo fase: `(x, z) ∈ 𝔽₂^k × 𝔽₂^k`. -/
abbrev PauliVec (k : ℕ) := (Fin k → ZMod 2) × (Fin k → ZMod 2)

/-- Forma simplética `⟨a, b⟩ = x_a·z_b + z_a·x_b` (em `𝔽₂`; `= 0` ⇔ os Paulis comutam). -/
def sympForm (k : ℕ) : LinearMap.BilinForm (ZMod 2) (PauliVec k) :=
  LinearMap.mk₂ (ZMod 2) (fun a b : PauliVec k => a.1 ⬝ᵥ b.2 + a.2 ⬝ᵥ b.1)
    (by intro a a' b; simp [add_dotProduct]; ring)
    (by intro c a b; simp [smul_dotProduct, mul_add])
    (by intro a b b'; simp [dotProduct_add]; ring)
    (by intro c a b; simp [dotProduct_smul, mul_add])

lemma sympForm_apply {k : ℕ} (a b : PauliVec k) :
    sympForm k a b = a.1 ⬝ᵥ b.2 + a.2 ⬝ᵥ b.1 := rfl

/-- A forma simplética é não degenerada. -/
theorem sympForm_nondegenerate (k : ℕ) : (sympForm k).Nondegenerate := by
  have key : ∀ a : PauliVec k, (∀ b, sympForm k a b = 0) → a = 0 := by
    intro a h
    have h1 : a.1 = 0 := by
      ext i
      have := h (0, Pi.single i 1)
      simpa [sympForm_apply, dotProduct, Pi.single_apply] using this
    have h2 : a.2 = 0 := by
      ext i
      have := h (Pi.single i 1, 0)
      simpa [sympForm_apply, dotProduct, Pi.single_apply] using this
    exact Prod.ext h1 h2
  refine ⟨fun a ha => key a ha, fun b hb => ?_⟩
  -- simetria: ⟨a, b⟩ = ⟨b, a⟩
  have hsym : ∀ a b : PauliVec k, sympForm k a b = sympForm k b a := by
    intro a b
    simp only [sympForm_apply]
    rw [dotProduct_comm a.1 b.2, dotProduct_comm a.2 b.1, add_comm]
  exact key b fun a => by rw [← hsym]; exact hb a

/-- `finrank 𝔽₂ (PauliVec k) = 2k`. -/
lemma finrank_pauliVec (k : ℕ) : finrank (ZMod 2) (PauliVec k) = 2 * k := by
  simp [Module.finrank_prod]
  ring

/-- **Dualidade simplética:** para todo subespaço (subgrupo de Paulis) `S`,
`|S| · |S^⊥| = 4^k`. -/
theorem card_mul_card_orthogonal (k : ℕ) (S : Submodule (ZMod 2) (PauliVec k)) :
    Nat.card S * Nat.card ((sympForm k).orthogonal S) = 4 ^ k := by
  have hdim := LinearMap.BilinForm.finrank_orthogonal (B := sympForm k) (K := ZMod 2)
    (V := PauliVec k) (sympForm_nondegenerate k) S
  have hle : finrank (ZMod 2) S ≤ finrank (ZMod 2) (PauliVec k) := Submodule.finrank_le S
  have hsum : finrank (ZMod 2) S + finrank (ZMod 2) ((sympForm k).orthogonal S) = 2 * k := by
    rw [hdim, finrank_pauliVec] at *
    omega
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2) (V := S),
    Module.natCard_eq_pow_finrank (K := ZMod 2) (V := (sympForm k).orthogonal S)]
  simp only [Nat.card_zmod]
  rw [← pow_add, hsum, pow_mul]
  norm_num

/-- `|S^⊥| / 4^k = 1/|S|` (em `ℝ`): a aritmética de `F_e = 1/|S|`. -/
theorem card_orthogonal_div (k : ℕ) (S : Submodule (ZMod 2) (PauliVec k)) :
    (Nat.card ((sympForm k).orthogonal S) : ℝ) / (4 : ℝ) ^ k = 1 / (Nat.card S : ℝ) := by
  have h := card_mul_card_orthogonal k S
  have hS : (0 : ℝ) < (Nat.card S : ℝ) := by
    exact_mod_cast Nat.card_pos
  have h' : (Nat.card S : ℝ) * (Nat.card ((sympForm k).orthogonal S) : ℝ) = (4 : ℝ) ^ k := by
    exact_mod_cast h
  have hT : (0 : ℝ) < (Nat.card ((sympForm k).orthogonal S) : ℝ) := by
    exact_mod_cast Nat.card_pos
  rw [← h']
  field_simp

end Horizon

#print axioms Horizon.sympForm_nondegenerate
#print axioms Horizon.card_mul_card_orthogonal
#print axioms Horizon.card_orthogonal_div
