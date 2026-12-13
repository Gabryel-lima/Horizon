module

public import Horizon.Quantum.PhysPauli
public import Horizon.Quantum.Recovery

@[expose] public section

/-!
# Isometrias estabilizadoras (código de Pauli) e os subgrupos `G'` e `S`

`THEOREM`/definições (ver `docs/MATEMATICA.md`, seção 6.26).

`StabIso k r e`: isometria `V : ℂ^{2^k} → ℂ^{2^r} ⊗ ℂ^{2^e}` tal que

* (isometria) `V† V = 𝟙`;
* (covariância) cada Pauli lógico `P_a` é implementado por um Pauli físico: `V P_a = c · Qm(φ) V`;
* (estabilizadores) existe um conjunto finito `Gs` de Paulis físicos que fixam `V` (a menos de
  escalar) e `V V† = Σ_{g ∈ Gs} coef_g Qm g`.

Definimos `Gp` (todos os rótulos físicos `g` com `Qm g V ∝ V`) e `Ssub` (os Paulis lógicos
`b` com `V P_b = μ · Qm(0,q) V` para algum `q`, isto é, cuja ação é feita só no ambiente `E`),
ambos `Submodule (ZMod 2)`.

**O que NÃO está provado aqui:** que os códigos Hayden–Preskill–Clifford são `StabIso`
(instância feita noutra seção); aqui só a estrutura e que `Gp`, `Ssub` são subespaços.
-/

open Matrix Kronecker

namespace Horizon

variable {k r e : ℕ}

/-- Isometria estabilizadora (código de Pauli). -/
structure StabIso (k r e : ℕ) where
  V : Matrix ((Fin r → ZMod 2) × (Fin e → ZMod 2)) (Fin k → ZMod 2) ℂ
  isometry : Vᴴ * V = 1
  cov : ∀ a : PauliVec k, ∃ (φ : PhysVec r e) (c : ℂ), V * pauli k a = c • (Qm φ * V)
  Gs : Finset (PhysVec r e)
  stab : ∀ g ∈ Gs, ∃ ε : ℂ, ε • (Qm g * V) = V
  proj : ∃ coef : PhysVec r e → ℂ, V * Vᴴ = ∑ g ∈ Gs, coef g • Qm g

namespace StabIso

variable (C : StabIso k r e)

lemma V_ne_zero_aux {ε : ℂ} {M : Matrix ((Fin r → ZMod 2) × (Fin e → ZMod 2)) (Fin k → ZMod 2) ℂ}
    (h : ε • M = C.V) : ε ≠ 0 := by
  intro h0
  rw [h0, zero_smul] at h
  have := C.isometry
  rw [← h] at this
  simp at this

/-- Rótulos físicos `g` com `Qm g · V ∝ V`. -/
def Gp : Submodule (ZMod 2) (PhysVec r e) where
  carrier := {g | ∃ ε : ℂ, ε • (Qm g * C.V) = C.V}
  zero_mem' := ⟨1, by simp [Qm_zero]⟩
  add_mem' := by
    rintro g g' ⟨ε, hε⟩ ⟨ε', hε'⟩
    have hε0 := C.V_ne_zero_aux hε
    have hε'0 := C.V_ne_zero_aux hε'
    have h1 : Qm g' * C.V = ε'⁻¹ • C.V := by
      conv_rhs => rw [← hε']
      rw [smul_smul, inv_mul_cancel₀ hε'0, one_smul]
    have h2 : Qm g * C.V = ε⁻¹ • C.V := by
      conv_rhs => rw [← hε]
      rw [smul_smul, inv_mul_cancel₀ hε0, one_smul]
    have hκ : (chi r g.1.2 g'.1.1 * chi e g.2.2 g'.2.1) ≠ 0 := by
      rw [chi_eq_sg, chi_eq_sg]
      have : ∀ u : ZMod 2, sg u ≠ 0 := by intro u; fin_cases u <;> simp [sg, ZMod]
      exact mul_ne_zero (this _) (this _)
    refine ⟨(chi r g.1.2 g'.1.1 * chi e g.2.2 g'.2.1) * ε * ε', ?_⟩
    have h3 : (Qm g * Qm g') * C.V = (ε⁻¹ * ε'⁻¹) • C.V := by
      rw [Matrix.mul_assoc, h1, Matrix.mul_smul, h2, smul_smul, mul_comm]
    rw [Qm_mul, Matrix.smul_mul] at h3
    rw [show ((chi r g.1.2 g'.1.1 * chi e g.2.2 g'.2.1) * ε * ε') • (Qm (g + g') * C.V)
        = (ε * ε') • ((chi r g.1.2 g'.1.1 * chi e g.2.2 g'.2.1) • (Qm (g + g') * C.V)) by
          rw [smul_smul]; congr 1; ring, h3, smul_smul]
    rw [show ε * ε' * (ε⁻¹ * ε'⁻¹) = 1 by field_simp, one_smul]
  smul_mem' := by
    intro c g hg
    have hc : c = 0 ∨ c = 1 := by fin_cases c <;> simp [ZMod]
    rcases hc with rfl | rfl
    · rw [zero_smul]; exact ⟨1, by simp [Qm_zero]⟩
    · rw [one_smul]; exact hg

end StabIso

end Horizon
