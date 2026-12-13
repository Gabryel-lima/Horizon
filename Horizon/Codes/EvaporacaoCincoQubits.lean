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
(a recuperabilidade exata para todo `t` é `five_qubit_recovery_timeline`, via `fiveCut_isometry` e
o Teorema 1). É uma "curva de Page" em degrau
(sem suavização), exata e verificada pelo kernel (`decide`, sem `native_decide`).

Para a ligação com `Evaporation.lean`: `blind_step` diz que, uma vez cego, continua cego; o
resultado abaixo é consistente com isso (cego para `t ≥ 3`, não cego para `t ≤ 2`); a
identificação do corte `t+1` com `stepV` do corte `t` é `stepV_fiveV` (entrada a entrada, mais
abaixo).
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

/-! ### O corte `t+1` é o passo de evaporação do corte `t` -/

/-- A reindexação `Fin (2n) ≃ Fin 2 × Fin n` (qubit emitido = bit mais significativo de `a`),
como matriz `B_t → R' ⊗ B_{t+1}`: `U_{(j,b),a} = [a = b + n·j]`. -/
def emitU (n : ℕ) : Matrix (Fin 2 × Fin n) (Fin (2 * n)) ℂ :=
  Matrix.of fun jb a => if a.val = jb.2.val + n * jb.1.val then 1 else 0

/-- `U†U = 1`: `U` é uma bijeção de índices. -/
theorem emitU_isometry (n : ℕ) : (emitU n)ᴴ * emitU n = 1 := by
  ext a a'
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; exact a.elim0
    · exact h
  let g : Fin (2 * n) → Fin 2 × Fin n := fun a =>
    (⟨a.val / n, by rw [Nat.div_lt_iff_lt_mul hn]; have := a.isLt; omega⟩,
     ⟨a.val % n, Nat.mod_lt _ hn⟩)
  have hiff : ∀ (a : Fin (2 * n)) (jb : Fin 2 × Fin n),
      a.val = jb.2.val + n * jb.1.val ↔ jb = g a := by
    intro a jb
    obtain ⟨j, b⟩ := jb
    simp only [g, Prod.mk.injEq, Fin.ext_iff]
    have hb := b.isLt
    constructor
    · intro h
      have h1 : a.val / n = j.val := by
        rw [h, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt hb]; simp
      have h2 : a.val % n = b.val := by
        rw [h, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]
      exact ⟨h1.symm, h2.symm⟩
    · rintro ⟨h1, h2⟩
      have := Nat.div_add_mod a.val n
      rw [h1, h2]
      linarith
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, emitU, Matrix.of_apply, hiff,
    Matrix.one_apply]
  simp [ite_mul, mul_ite, Finset.sum_ite_eq', Finset.sum_ite_eq]
  by_cases h : a = a'
  · subst h; simp
  · have : g a ≠ g a' := by
      intro hg
      apply h
      have h1 := Nat.div_add_mod a.val n
      have h2 := Nat.div_add_mod a'.val n
      simp only [g, Prod.mk.injEq, Fin.ext_iff] at hg
      apply Fin.ext
      rw [← h1, ← h2, hg.1, hg.2]
    simp [h, this, Ne.symm this]

/-- Invariância de `splitInt`: emitir o bit mais significativo de `a` o move para o menor
bit de `i`: `x = b + n·(j + 2i)`. -/
theorem splitInt_emit (ρ n : ℕ) (h : ρ * (2 * n) = 32) (h' : (ρ * 2) * n = 32)
    (i : Fin ρ) (j : Fin 2) (b : Fin n) (m : Fin 2) (hlt : b.val + n * j.val < 2 * n) :
    splitInt ρ (2 * n) h i ⟨b.val + n * j.val, hlt⟩ m
      = splitInt (ρ * 2) n h' ⟨j.val + 2 * i.val, by have := i.isLt; have := j.isLt; omega⟩ b m := by
  unfold splitInt
  congr 1
  apply Fin.ext
  simp only [Fin.cast, finProdFinEquiv_apply_val]
  ring

/-- **O corte `t+1` é exatamente o passo de evaporação do corte `t`:**
`stepV (fiveV ρ (2n)) (emitU n)` coincide, entrada a entrada, com `fiveV (2ρ) n`, com
`R_{t+1} = (i, j) ↦ j + 2i` (o qubit emitido é o menos significativo de `R_{t+1}`). -/
theorem stepV_fiveV (ρ n : ℕ) (h : ρ * (2 * n) = 32) (h' : (ρ * 2) * n = 32)
    (i : Fin ρ) (j : Fin 2) (b : Fin n) (m : Fin 2) :
    stepV (fiveV ρ (2 * n) h) (emitU n) ((i, j), b) m
      = fiveV (ρ * 2) n h' (⟨j.val + 2 * i.val, by have := i.isLt; have := j.isLt; omega⟩, b) m := by
  have hlt : b.val + n * j.val < 2 * n := by have := b.isLt; have := j.isLt; nlinarith
  simp only [stepV, emitU, Matrix.of_apply]
  rw [Finset.sum_eq_single (⟨b.val + n * j.val, hlt⟩ : Fin (2 * n))]
  · simp only [fiveV, ite_true]
    rw [one_mul, splitInt_emit ρ n h h' i j b m hlt]
  · intro a _ ha
    have : ¬ a.val = b.val + n * j.val := fun e => ha (Fin.ext e)
    simp [this]
  · simp

end Horizon

#print axioms Horizon.five_qubit_timeline
#print axioms Horizon.five_qubit_recovery_timeline

#print axioms Horizon.emitU_isometry
#print axioms Horizon.stepV_fiveV
