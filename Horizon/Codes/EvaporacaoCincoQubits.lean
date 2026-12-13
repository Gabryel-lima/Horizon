module

public import Horizon.Codes.CincoQubits
public import Horizon.Quantum.Evaporation

@[expose] public section

/-!
# Evaporação do código de 5 qubits: a transição exata em `t = 3`

`THEOREM` (ver `docs/MATEMATICA.md`, seção 6.13).

Modelo: o buraco negro é o bloco de 5 qubits que codifica o qubit interior `L` no código
`[[5,1,3]]`; a cada passo ele emite o **primeiro** qubit restante (a radiação `R_t` = primeiros `t`
qubits, o buraco negro remanescente `B_t` = últimos `5−t`, o "ambiente" do Teorema 1).

**Resultado** (`five_qubit_timeline`): o complemento `B_t` é cego **se e somente se `t ≥ 3`**
(o teorema prova só a cegueira; a recuperabilidade exata decorreria do Teorema 1 com a isometria de
cada corte, que aqui não foi formalizada para todo `t`). É uma "curva de Page" em degrau
(sem suavização), exata e verificada pelo kernel (`decide`, sem `native_decide`).

Para a ligação com `Evaporation.lean`: `blind_step` diz que, uma vez cego, continua cego; o
resultado abaixo é consistente com isso (cego para `t ≥ 3`, não cego para `t ≤ 2`), mas **a
identificação formal do corte `t+1` com `stepV` do corte `t` não foi feita** (exigiria reindexar
`Fin (2^t) × Fin 2 ≃ Fin (2^(t+1))`).
-/

open Matrix Kronecker

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Horizon

/-- Recíproca de `fiveV_blind_of_gram`: cego ⇒ Gram inteiro escalar. -/
theorem gramScalar_of_blind (ρ ε : ℕ) (h : ρ * ε = 32)
    (hb : ∃ ω : Matrix (Fin ε) (Fin ε) ℂ, IsBlind (fiveV ρ ε h) ω) : GramScalar ρ ε h := by
  obtain ⟨ω, hω⟩ := hb
  intro p q m n
  obtain ⟨c, hc⟩ := knillLaflamme_of_blind hω (Matrix.single p q (1 : ℂ))
  have hg := kraus_gram (fiveV ρ ε h) p q
  have key : ∀ m n, ((((∑ i : Fin ρ, splitInt ρ ε h i p m * splitInt ρ ε h i q n : ℤ)) : ℂ) / 16)
      = (c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) m n := by
    intro m n
    rw [← kraus_fiveV_entry, ← hc, ← hg]
  by_cases hmn : m = n
  · subst hmn
    have h1 := key m m
    have h0 := key 0 0
    simp only [Matrix.smul_apply, Matrix.one_apply, ite_true, smul_eq_mul, mul_one] at h1 h0
    simp only [ite_true]
    have : (((∑ i : Fin ρ, splitInt ρ ε h i p m * splitInt ρ ε h i q m : ℤ)) : ℂ) / 16
        = (((∑ i : Fin ρ, splitInt ρ ε h i p 0 * splitInt ρ ε h i q 0 : ℤ)) : ℂ) / 16 := by
      rw [h1, h0]
    have h16 := congrArg (· * 16) this
    simp only [div_mul_cancel₀ _ (by norm_num : (16 : ℂ) ≠ 0)] at h16
    exact_mod_cast h16
  · have h1 := key m n
    simp only [Matrix.smul_apply, Matrix.one_apply, hmn, ite_false, smul_zero] at h1
    simp only [hmn, ite_false]
    have : (((∑ i : Fin ρ, splitInt ρ ε h i p m * splitInt ρ ε h i q n : ℤ)) : ℂ) = 0 := by
      have := congrArg (· * 16) h1
      simpa [div_mul_cancel₀ _ (by norm_num : (16 : ℂ) ≠ 0)] using this
    exact_mod_cast this

/-- Cego ⇔ Gram inteiro escalar. -/
theorem blind_iff_gramScalar (ρ ε : ℕ) (h : ρ * ε = 32) :
    (∃ ω : Matrix (Fin ε) (Fin ε) ℂ, IsBlind (fiveV ρ ε h) ω) ↔ GramScalar ρ ε h :=
  ⟨gramScalar_of_blind ρ ε h, fiveV_blind_of_gram ρ ε h⟩

instance (ρ ε : ℕ) (h : ρ * ε = 32) : Decidable (GramScalar ρ ε h) := by
  unfold GramScalar; infer_instance

lemma cut_prod (t : Fin 6) : 2 ^ t.val * 2 ^ (5 - t.val) = 32 := by
  rw [← pow_add, Nat.add_sub_cancel' (by omega)]; norm_num

/-- Corte `t`: `R_t` = primeiros `t` qubits (`2^t` estados), `B_t` = últimos `5 − t`. -/
noncomputable def fiveCut (t : Fin 6) : Matrix (Fin (2 ^ t.val) × Fin (2 ^ (5 - t.val))) (Fin 2) ℂ :=
  fiveV (2 ^ t.val) (2 ^ (5 - t.val)) (cut_prod t)

/-- **A curva de Page em degrau do código de 5 qubits.** O complemento `B_t` é cego
**se e somente se `t ≥ 3`** (cegueira; recuperabilidade não é enunciada aqui). -/
theorem five_qubit_timeline (t : Fin 6) :
    (∃ ω, IsBlind (fiveCut t) ω) ↔ 3 ≤ t.val := by
  unfold fiveCut
  rw [blind_iff_gramScalar]
  fin_cases t <;> decide

/-- Cada corte é uma isometria `ℂ² → R_t ⊗ B_t` (decidido caso a caso). -/
theorem fiveCut_isometry (t : Fin 6) : (fiveCut t)ᴴ * fiveCut t = 1 := by
  unfold fiveCut
  refine fiveV_isometry _ _ _ ?_
  fin_cases t <;> decide

/-- **Linha do tempo de recuperabilidade.** O qubit lógico é exatamente recuperável da radiação
`R_t` (por um canal de Kraus `M`) **se e somente se `t ≥ 3`**. Combina `five_qubit_timeline`,
`fiveCut_isometry` e o Teorema 1 (`recovery_iff_blind`). -/
theorem five_qubit_recovery_timeline (t : Fin 6) :
    (∃ M : Fin (2 ^ (5 - t.val)) ⊕ Fin (2 ^ t.val) → Matrix (Fin 2) (Fin (2 ^ t.val)) ℂ,
        (∑ i, (M i)ᴴ * M i = 1) ∧
        ∀ ρ : Matrix (Fin 2) (Fin 2) ℂ, ∑ i, M i * chan (fiveCut t) ρ * (M i)ᴴ = ρ) ↔
      3 ≤ t.val :=
  (recovery_iff_blind (fiveCut_isometry t)).trans (five_qubit_timeline t)

end Horizon

#print axioms Horizon.five_qubit_timeline
#print axioms Horizon.five_qubit_recovery_timeline
