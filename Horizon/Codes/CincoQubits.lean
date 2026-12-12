module

public import Horizon.Quantum.Reconstruction
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

/-!
# O código de 5 qubits `[[5,1,3]]` em Lean

`THEOREM` (ver `docs/MATEMATICA.md`, seção 6.11).

`|0_L⟩ = ¼ ∑ ±|x⟩`, `|1_L⟩ = X^{⊗5}|0_L⟩`; os sinais estão em `a0`/`a1` (inteiros: `V = A/4`),
com o qubit 0 como bit mais significativo do índice `x ∈ Fin 32` (mesma convenção de
`experiments/petz_numerics/recovery.py::five_qubit_code`, conferida em `tests/test_recovery.py`).

Particionamos `x = ε·i + a` (`i ∈ Fin ρ` = qubits acessíveis `R`, `a ∈ Fin ε` = últimos qubits = `E`).

Resultados (todos por cálculo inteiro decidível, sem `native_decide`):
* `V†V = 1` (isometria);
* `E` = **últimos 1 ou 2 qubits** ⇒ complemento cego ⇒ recuperação exata e reconstrução (Teorema 1);
* `E` = **últimos 3 qubits** ⇒ **não** cego.

**Escopo.** Só foram formalizados `E` = cauda de 1, 2 e 3 qubits. Que *todo* `E` com `|E| ≤ 2`
é cego (10 pares) segue por simetria cíclica/permutação de qubits, **não formalizada**.
-/

open Matrix Kronecker

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Horizon

/-- Amplitudes (×4) de `|0_L⟩`. -/
def a0 : Fin 32 → ℤ := ![1, 0, 0, -1, 0, 1, -1, 0, 0, 1, 1, 0, -1, 0, 0, -1, 0, -1, 1, 0, 1, 0, 0, -1, -1, 0, 0, -1, 0, -1, -1, 0]

/-- Amplitudes (×4) de `|1_L⟩`. -/
def a1 : Fin 32 → ℤ := ![0, -1, -1, 0, -1, 0, 0, -1, -1, 0, 0, 1, 0, 1, -1, 0, -1, 0, 0, -1, 0, 1, 1, 0, 0, -1, 1, 0, -1, 0, 0, 1]

/-- `A_{x,m}` (inteiro). -/
def A32 (x : Fin 32) (m : Fin 2) : ℤ := if m = 0 then a0 x else a1 x

/-- Versão inteira, particionada em `R = Fin ρ` e `E = Fin ε`, `x = a + ε·i`. -/
def splitInt (ρ ε : ℕ) (h : ρ * ε = 32) (i : Fin ρ) (a : Fin ε) (m : Fin 2) : ℤ :=
  A32 (Fin.cast h (finProdFinEquiv (i, a))) m

/-- O código particionado: `V = A/4`. -/
noncomputable def fiveV (ρ ε : ℕ) (h : ρ * ε = 32) : Matrix (Fin ρ × Fin ε) (Fin 2) ℂ :=
  fun ia m => (splitInt ρ ε h ia.1 ia.2 m : ℂ) / 4

lemma kraus_fiveV_entry (ρ ε : ℕ) (h : ρ * ε = 32) (p q : Fin ε) (m n : Fin 2) :
    ((kraus (fiveV ρ ε h) p)ᴴ * kraus (fiveV ρ ε h) q) m n
      = ((∑ i : Fin ρ, splitInt ρ ε h i p m * splitInt ρ ε h i q n : ℤ) : ℂ) / 16 := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, kraus, fiveV, Matrix.of_apply]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Complex.star_def]
  ring

lemma fiveV_gram_entry (ρ ε : ℕ) (h : ρ * ε = 32) (m n : Fin 2) :
    ((fiveV ρ ε h)ᴴ * fiveV ρ ε h) m n
      = ((∑ i : Fin ρ, ∑ a : Fin ε, splitInt ρ ε h i a m * splitInt ρ ε h i a n : ℤ) : ℂ) / 16 := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, fiveV, Fintype.sum_prod_type]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [Complex.star_def]
  ring

/-- Critério decidível: Gram inteiro escalar. -/
def GramScalar (ρ ε : ℕ) (h : ρ * ε = 32) : Prop :=
  ∀ (p q : Fin ε) (m n : Fin 2),
    (∑ i : Fin ρ, splitInt ρ ε h i p m * splitInt ρ ε h i q n)
      = if m = n then (∑ i : Fin ρ, splitInt ρ ε h i p 0 * splitInt ρ ε h i q 0) else 0

lemma gram_scalar_of (ρ ε : ℕ) (h : ρ * ε = 32) (hg : GramScalar ρ ε h) (p q : Fin ε) :
    (kraus (fiveV ρ ε h) p)ᴴ * kraus (fiveV ρ ε h) q
      = ((((∑ i : Fin ρ, splitInt ρ ε h i p 0 * splitInt ρ ε h i q 0 : ℤ) : ℂ) / 16)) •
        (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext m n
  rw [kraus_fiveV_entry, hg p q m n]
  by_cases hmn : m = n
  · subst hmn; simp
  · simp [hmn, Matrix.one_apply]

/-- Gram inteiro escalar ⇒ complemento cego. -/
theorem fiveV_blind_of_gram (ρ ε : ℕ) (h : ρ * ε = 32) (hg : GramScalar ρ ε h) :
    ∃ ω : Matrix (Fin ε) (Fin ε) ℂ, IsBlind (fiveV ρ ε h) ω := by
  refine exists_blind_of_knillLaflamme fun Y => ?_
  refine ⟨∑ p, ∑ q, Y p q * ((((∑ i : Fin ρ, splitInt ρ ε h i p 0 * splitInt ρ ε h i q 0 : ℤ) : ℂ)
    / 16)), ?_⟩
  rw [dual_complement_eq_sum_kraus]
  simp_rw [gram_scalar_of ρ ε h hg, smul_smul, ← Finset.sum_smul]

/-- `V†V = 1` a partir do cálculo inteiro. -/
theorem fiveV_isometry (ρ ε : ℕ) (h : ρ * ε = 32)
    (hi : ∀ m n : Fin 2, (∑ i : Fin ρ, ∑ a : Fin ε,
        splitInt ρ ε h i a m * splitInt ρ ε h i a n) = if m = n then 16 else 0) :
    (fiveV ρ ε h)ᴴ * fiveV ρ ε h = 1 := by
  ext m n
  rw [fiveV_gram_entry, hi m n]
  by_cases hmn : m = n
  · subst hmn; simp
  · simp [hmn, Matrix.one_apply]

/-! ### Os três cortes -/

theorem gram_tail1 : GramScalar 16 2 (by norm_num) := by unfold GramScalar; decide
theorem gram_tail2 : GramScalar 8 4 (by norm_num) := by unfold GramScalar; decide

theorem iso_tail1 : ∀ m n : Fin 2, (∑ i : Fin 16, ∑ a : Fin 2,
    splitInt 16 2 (by norm_num) i a m * splitInt 16 2 (by norm_num) i a n) = if m = n then 16 else 0 := by
  decide
theorem iso_tail2 : ∀ m n : Fin 2, (∑ i : Fin 8, ∑ a : Fin 4,
    splitInt 8 4 (by norm_num) i a m * splitInt 8 4 (by norm_num) i a n) = if m = n then 16 else 0 := by
  decide

/-- Último qubit (`|E| = 1`): cego e isometria. -/
theorem five_tail1 :
    (fiveV 16 2 (by norm_num))ᴴ * fiveV 16 2 (by norm_num) = 1 ∧
      ∃ ω, IsBlind (fiveV 16 2 (by norm_num)) ω :=
  ⟨fiveV_isometry _ _ _ iso_tail1, fiveV_blind_of_gram _ _ _ gram_tail1⟩

/-- Últimos 2 qubits (`|E| = 2`): cego e isometria. -/
theorem five_tail2 :
    (fiveV 8 4 (by norm_num))ᴴ * fiveV 8 4 (by norm_num) = 1 ∧
      ∃ ω, IsBlind (fiveV 8 4 (by norm_num)) ω :=
  ⟨fiveV_isometry _ _ _ iso_tail2, fiveV_blind_of_gram _ _ _ gram_tail2⟩

/-- **Recuperação exata** do qubit lógico a partir dos 3 primeiros qubits (Teorema 1 aplicado). -/
theorem five_qubit_exact_recovery :
    ∃ M : Fin 4 ⊕ Fin 8 → Matrix (Fin 2) (Fin 8) ℂ,
      (∑ i, (M i)ᴴ * M i = 1) ∧
      ∀ ρ, ∑ i, M i * chan (fiveV 8 4 (by norm_num)) ρ * (M i)ᴴ = ρ := by
  obtain ⟨hV, ω, hω⟩ := five_tail2
  exact exact_recovery_of_blind hV hω

/-- **Reconstrução de operadores**: todo `O_L` é realizado por um operador nos 3 primeiros qubits. -/
theorem five_qubit_reconstruction (O : Matrix (Fin 2) (Fin 2) ℂ) :
    ∃ R : Matrix (Fin 8) (Fin 8) ℂ,
      (R ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℂ)) * fiveV 8 4 (by norm_num) = fiveV 8 4 (by norm_num) * O ∧
      (Rᴴ ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℂ)) * fiveV 8 4 (by norm_num)
        = fiveV 8 4 (by norm_num) * Oᴴ := by
  obtain ⟨hV, ω, hω⟩ := five_tail2
  exact reconstruction_of_blind hV hω O

/-! ### Três qubits no ambiente: NÃO cego -/

/-- Contra-exemplo inteiro: `K_0† K_2` não é escalar (entrada `(0,1)` vale `−2`). -/
theorem tail3_gram_fails :
    (∑ i : Fin 4, splitInt 4 8 (by norm_num) i 0 0 * splitInt 4 8 (by norm_num) i 2 1) = -2 := by
  decide

theorem five_tail3_not_blind : ¬ ∃ ω, IsBlind (fiveV 4 8 (by norm_num)) ω := by
  rintro ⟨ω, hω⟩
  obtain ⟨c, hc⟩ := knillLaflamme_of_blind hω (Matrix.single (0 : Fin 8) (2 : Fin 8) (1 : ℂ))
  have hg := kraus_gram (fiveV 4 8 (by norm_num)) 0 2
  have h01 := congrFun (congrFun (hg.trans hc) 0) 1
  rw [kraus_fiveV_entry, tail3_gram_fails] at h01
  simp [Matrix.smul_apply, Matrix.one_apply] at h01

end Horizon

#print axioms Horizon.five_tail1
#print axioms Horizon.five_qubit_exact_recovery
#print axioms Horizon.five_qubit_reconstruction
#print axioms Horizon.five_tail3_not_blind
