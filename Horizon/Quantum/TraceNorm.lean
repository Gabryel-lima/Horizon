module

public import Horizon.Quantum.ApproxRecovery

@[expose] public section

/-!
# Norma de traço por dualidade (sem SVD)

O Mathlib não tem norma de traço. Em vez de definí-la por valores singulares
(`Σ σ_i = Tr √(A†A)`, que exige SVD/cálculo funcional), usamos a **forma dual**

  `‖A‖₁ := sup_{W unitária} |Tr(W A)|`        (`A` quadrada, `n × n`).

Vantagem: a desigualdade triangular e a homogeneidade saem **de graça** (sup de funcionais
lineares). Provamos aqui, sem `sorry`:

* `norm_trace_mul_le_traceNorm`: `|Tr(W A)| ≤ ‖A‖₁` para `W` unitária;
* `traceNorm_add_le`, `traceNorm_smul`, `traceNorm_nonneg`;
* `traceNorm_le_sqrt_card_mul_hsNorm`: **`‖A‖₁ ≤ √n · ‖A‖_F`** — a conversão HS→traço, em Lean,
  com o fator `√d` que carrega a física de Page (docs/MATEMATICA.md, seções 6.12 e 7.16).

**O que isto NÃO é:** `traceNorm` está provada apenas **seminorma** (falta `‖A‖₁ = 0 → A = 0`) e só para matrizes **quadradas**; não provamos que `‖A‖₁ = Σ σ_i(A)` (ou `Tr|A|`), nem `‖A‖_F ≤ ‖A‖₁`, nem
Hölder `|Tr(AB)| ≤ ‖A‖₁‖B‖_op`; a definição é a dual e só essas propriedades estão provadas.
-/

open Matrix

set_option linter.unusedSectionVars false

namespace Horizon

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Norma de traço (forma dual): sup de `|Tr(W A)|` sobre unitárias `W`. -/
noncomputable def traceNorm (A : Matrix n n ℂ) : ℝ :=
  ⨆ W : Matrix.unitaryGroup n ℂ, ‖((W : Matrix n n ℂ) * A).trace‖

/-- `‖W†‖_F² = |n|` para `W` unitária. -/
lemma hsNorm_unitary_sq (W : Matrix.unitaryGroup n ℂ) :
    hsNorm (((W : Matrix n n ℂ))ᴴ) ^ 2 = (Fintype.card n : ℝ) := by
  have h := hsNorm_sq_eq_trace (((W : Matrix n n ℂ))ᴴ)
  have hW : (W : Matrix n n ℂ) * star (W : Matrix n n ℂ) = 1 := Unitary.mul_star_self_of_mem W.2
  rw [Matrix.conjTranspose_conjTranspose] at h
  have : (((W : Matrix n n ℂ)) * ((W : Matrix n n ℂ))ᴴ).trace = (Fintype.card n : ℂ) := by
    rw [show ((W : Matrix n n ℂ))ᴴ = star (W : Matrix n n ℂ) from rfl, hW]; simp
  have h2 : ((hsNorm (((W : Matrix n n ℂ))ᴴ) ^ 2 : ℝ) : ℂ) = (Fintype.card n : ℂ) := h.trans this
  exact_mod_cast h2

lemma norm_trace_unitary_mul_le (W : Matrix.unitaryGroup n ℂ) (A : Matrix n n ℂ) :
    ‖((W : Matrix n n ℂ) * A).trace‖ ≤ Real.sqrt (Fintype.card n) * hsNorm A := by
  have h := norm_trace_conjTranspose_mul_le (((W : Matrix n n ℂ))ᴴ) A
  rw [Matrix.conjTranspose_conjTranspose] at h
  have hW : hsNorm (((W : Matrix n n ℂ))ᴴ) = Real.sqrt (Fintype.card n) := by
    rw [← hsNorm_unitary_sq W, Real.sqrt_sq (hsNorm_nonneg _)]
  rwa [hW] at h

lemma bddAbove_trace_unitary (A : Matrix n n ℂ) :
    BddAbove (Set.range fun W : Matrix.unitaryGroup n ℂ => ‖((W : Matrix n n ℂ) * A).trace‖) :=
  ⟨Real.sqrt (Fintype.card n) * hsNorm A, by
    rintro _ ⟨W, rfl⟩; exact norm_trace_unitary_mul_le W A⟩

lemma norm_trace_mul_le_traceNorm (W : Matrix.unitaryGroup n ℂ) (A : Matrix n n ℂ) :
    ‖((W : Matrix n n ℂ) * A).trace‖ ≤ traceNorm A :=
  le_ciSup (bddAbove_trace_unitary A) W

lemma traceNorm_nonneg (A : Matrix n n ℂ) : 0 ≤ traceNorm A :=
  (norm_nonneg _).trans (norm_trace_mul_le_traceNorm 1 A)

/-- **Conversão HS → traço** (com o fator `√d`). -/
theorem traceNorm_le_sqrt_card_mul_hsNorm (A : Matrix n n ℂ) :
    traceNorm A ≤ Real.sqrt (Fintype.card n) * hsNorm A :=
  ciSup_le fun W => norm_trace_unitary_mul_le W A

theorem traceNorm_add_le (A B : Matrix n n ℂ) :
    traceNorm (A + B) ≤ traceNorm A + traceNorm B := by
  refine ciSup_le fun W => ?_
  rw [Matrix.mul_add, Matrix.trace_add]
  exact (norm_add_le _ _).trans
    (add_le_add (norm_trace_mul_le_traceNorm W A) (norm_trace_mul_le_traceNorm W B))

lemma traceNorm_smul_le (c : ℂ) (A : Matrix n n ℂ) : traceNorm (c • A) ≤ ‖c‖ * traceNorm A := by
  refine ciSup_le fun W => ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, norm_smul]
  exact mul_le_mul_of_nonneg_left (norm_trace_mul_le_traceNorm W A) (norm_nonneg _)

theorem traceNorm_smul (c : ℂ) (A : Matrix n n ℂ) : traceNorm (c • A) = ‖c‖ * traceNorm A := by
  by_cases hc : c = 0
  · subst hc
    have h0 : traceNorm ((0 : ℂ) • A) ≤ 0 := by simpa using traceNorm_smul_le 0 A
    simp only [zero_smul, norm_zero, zero_mul] at h0 ⊢
    exact le_antisymm h0 (traceNorm_nonneg _)
  · refine le_antisymm (traceNorm_smul_le c A) ?_
    have h := traceNorm_smul_le c⁻¹ (c • A)
    rw [smul_smul, inv_mul_cancel₀ hc, one_smul, norm_inv] at h
    have hpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    calc ‖c‖ * traceNorm A ≤ ‖c‖ * (‖c‖⁻¹ * traceNorm (c • A)) :=
          mul_le_mul_of_nonneg_left h hpos.le
      _ = traceNorm (c • A) := by field_simp

end Horizon

#print axioms Horizon.traceNorm_le_sqrt_card_mul_hsNorm
#print axioms Horizon.traceNorm_add_le
#print axioms Horizon.traceNorm_smul
