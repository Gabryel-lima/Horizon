module

public import Horizon.Quantum.EntanglementFidelity

@[expose] public section

/-!
# Fidelidade de emaranhamento a partir de uma base de operadores ("PTM abstrata")

`THEOREM` (ver `docs/MATEMATICA.md`, seção 6.21).

Seja `B : κ → Matrix l l ℂ` uma família com a propriedade de **twirl**

  `Σₐ Bₐ† X Bₐ = c · Tr(X) · 𝟙`   para toda `X`.

Então, para o canal de Kraus `Λ(X) = Σᵢ Mᵢ X Mᵢ†`,

  `Σₐ Tr(Bₐ† Λ(Bₐ)) = c · Σᵢ Tr(Mᵢ) · conj(Tr Mᵢ) = c · l² · F_e`

(`sum_trace_conj_chan`, `entFid_eq_sum_trace_basis`). Para os Paulis em `k` qubits vale `c = l = 2ᵏ`
e `|κ| = l²`, e a fórmula vira `F_e = (1/4ᵏ) Σₐ Λₐₐ` com `Λₐₐ = Tr(Bₐ† Λ(Bₐ))/l` (a identidade usada
na §7.28). Aqui provamos a identidade para **qualquer** família com a propriedade de twirl e a
instanciamos às unidades matriciais (`c = 1`): `matrixUnit_twirl`.

**O que NÃO está provado aqui:** que os Paulis tensoriais satisfazem a propriedade de twirl com
`c = 2ᵏ` (falta formalizar a base de Pauli em `k` qubits); portanto a identidade
`F_e = (1/4ᵏ) Σ Λ_aa` da §7.28 **ainda não** está em Lean para Paulis.
-/

open Matrix

namespace Horizon

variable {l κ ι : Type*} [Fintype l] [DecidableEq l] [Fintype κ] [Fintype ι]

/-- **Twirl ⇒ traço de Kraus.** Sob a propriedade de twirl,
`Σₐ Tr(Bₐ† Λ(Bₐ)) = c · Σᵢ Tr(Mᵢ) · conj(Tr Mᵢ)`. -/
theorem sum_trace_conj_chan (B : κ → Matrix l l ℂ) (c : ℂ)
    (hB : ∀ X : Matrix l l ℂ, ∑ a, (B a)ᴴ * X * B a = (c * X.trace) • (1 : Matrix l l ℂ))
    (M : ι → Matrix l l ℂ) :
    ∑ a, ((B a)ᴴ * ∑ i, M i * B a * (M i)ᴴ).trace
      = c * ∑ i, (M i).trace * star (M i).trace := by
  simp_rw [Finset.mul_sum, Matrix.trace_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : ∀ a, ((B a)ᴴ * (M i * B a * (M i)ᴴ)).trace
      = (((B a)ᴴ * M i * B a) * (M i)ᴴ).trace := by
    intro a; simp only [Matrix.mul_assoc]
  simp_rw [h1, ← Matrix.trace_sum, ← Finset.sum_mul, hB (M i)]
  simp [Matrix.trace_smul, Matrix.trace_conjTranspose, mul_assoc]

/-- `|z|² = z · conj z` como complexo. -/
lemma norm_sq_eq_mul_star (z : ℂ) : (‖z‖ : ℂ) ^ 2 = z * star z := by
  have h := Complex.mul_conj z
  rw [Complex.normSq_eq_norm_sq] at h
  rw [show star z = (starRingEnd ℂ) z from rfl, h]
  push_cast
  ring

/-- **Identidade `F_e` ↔ soma sobre a base**: `c · l² · F_e = Σₐ Tr(Bₐ† Λ(Bₐ))`. -/
theorem entFid_eq_sum_trace_basis [Nonempty l] (B : κ → Matrix l l ℂ) (c : ℂ)
    (hB : ∀ X : Matrix l l ℂ, ∑ a, (B a)ᴴ * X * B a = (c * X.trace) • (1 : Matrix l l ℂ))
    (M : ι → Matrix l l ℂ) :
    c * (Fintype.card l : ℂ) ^ 2 * (entFid M : ℂ)
      = ∑ a, ((B a)ᴴ * ∑ i, M i * B a * (M i)ᴴ).trace := by
  rw [sum_trace_conj_chan B c hB M]
  have hl : (Fintype.card l : ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := l)).ne'
  unfold entFid
  push_cast
  simp_rw [norm_sq_eq_mul_star]
  field_simp

/-- As unidades matriciais `E_{ab}` satisfazem a propriedade de twirl com `c = 1`. -/
theorem matrixUnit_twirl (X : Matrix l l ℂ) :
    ∑ p : l × l, (Matrix.single p.1 p.2 (1 : ℂ))ᴴ * X * Matrix.single p.1 p.2 (1 : ℂ)
      = (1 * X.trace) • (1 : Matrix l l ℂ) := by
  ext i j
  simp [Matrix.sum_apply, Matrix.single_apply, Matrix.one_apply,
    Matrix.trace, Fintype.sum_prod_type]
  by_cases hij : i = j
  · subst hij
    simp
  · have : ∀ y : l, ¬ (y = i ∧ y = j) := fun y h => hij (h.1.symm.trans h.2)
    simp [this, hij]

/-- Fórmula tipo Choi: `l² · F_e = Σ_{a,b} Tr(E_{ab}† Λ(E_{ab}))` (unidades matriciais, `c = 1`). -/
theorem entFid_eq_sum_matrixUnits [Nonempty l] (M : ι → Matrix l l ℂ) :
    (Fintype.card l : ℂ) ^ 2 * (entFid M : ℂ)
      = ∑ p : l × l, ((Matrix.single p.1 p.2 (1 : ℂ))ᴴ *
          ∑ i, M i * Matrix.single p.1 p.2 (1 : ℂ) * (M i)ᴴ).trace := by
  have := entFid_eq_sum_trace_basis (fun p : l × l => Matrix.single p.1 p.2 (1 : ℂ)) 1
    matrixUnit_twirl M
  simpa using this

#print axioms sum_trace_conj_chan
#print axioms entFid_eq_sum_trace_basis
#print axioms matrixUnit_twirl
#print axioms entFid_eq_sum_matrixUnits

end Horizon
