module

public import Horizon.Quantum.Recovery

@[expose] public section

/-!
# Modelo discreto de evaporação: um passo e persistência da recuperabilidade

`THEOREM` (ver `docs/MATEMATICA.md`, seção 6.13).

Estado após `t` passos: `V_t : ℂ^l → ℂ^{R_t} ⊗ ℂ^{B_t}` (`R_t` = radiação emitida, `B_t` = buraco
negro remanescente = "ambiente" do Teorema 1). O passo seguinte aplica `U : ℂ^{B_t} → ℂ^{r'} ⊗
ℂ^{B_{t+1}}` e emite `r'`:

    V_{t+1}((i,j),b) = ∑_a U((j,b),a) V((i,a)) ,      R_{t+1} = R_t × r',  B_{t+1} = b.

Resultados:
* `chanC_step`: `𝒩ᶜ_{t+1}(ρ) = ∑_j U_j 𝒩ᶜ_t(ρ) U_j†` — o complemento só é processado pelo canal de
  emissão (a radiação nova sai do buraco negro, não entra nele);
* `blind_step`: **cego no tempo `t` ⇒ cego no tempo `t+1`**, com `ω_{t+1} = ∑_j U_j ω_t U_j†`;
* `stepV_isometry`: `V_t` e `U` isometrias ⇒ `V_{t+1}` isometria;
* `recovery_persists`: a recuperação exata do interior **não se perde** ao continuar evaporando.
-/

open Matrix Kronecker

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Horizon

variable {l r e r' e' : Type*} [Fintype l] [Fintype r] [Fintype e] [Fintype r'] [Fintype e']
  [DecidableEq l] [DecidableEq r] [DecidableEq e] [DecidableEq r'] [DecidableEq e']

/-- Um passo de evaporação: `V' ((i,j),b) = ∑_a U((j,b),a) V(i,a)`. -/
def stepV (V : Matrix (r × e) l ℂ) (U : Matrix (r' × e') e ℂ) : Matrix ((r × r') × e') l ℂ :=
  Matrix.of fun ib m => ∑ a, U (ib.1.2, ib.2) a * V (ib.1.1, a) m

/-- Operador de Kraus de emissão `(U_j)_{b a} = U((j,b),a)`. -/
def emitK (U : Matrix (r' × e') e ℂ) (j : r') : Matrix e' e ℂ :=
  Matrix.of fun b a => U (j, b) a

/-- `1_R ⊗ U` reindexado: `Ũ((i,j),b)(i',a) = δ_{ii'} U((j,b),a)`. -/
def stepU (U : Matrix (r' × e') e ℂ) : Matrix ((r × r') × e') (r × e) ℂ :=
  Matrix.of fun ib ia => if ib.1.1 = ia.1 then U (ib.1.2, ib.2) ia.2 else 0

lemma stepV_eq (V : Matrix (r × e) l ℂ) (U : Matrix (r' × e') e ℂ) :
    stepV V U = stepU U * V := by
  ext ⟨⟨i, j⟩, b⟩ m
  simp [stepV, stepU, Matrix.mul_apply, Fintype.sum_prod_type, ite_mul]

/-- O complemento só é processado pelo canal de emissão. -/
theorem chanC_step (V : Matrix (r × e) l ℂ) (U : Matrix (r' × e') e ℂ) (ρ : Matrix l l ℂ) :
    chanC (stepV V U) ρ = ∑ j, emitK U j * chanC V ρ * (emitK U j)ᴴ := by
  have h : stepV V U * ρ * (stepV V U)ᴴ = stepU U * (V * ρ * Vᴴ) * (stepU U)ᴴ := by
    rw [stepV_eq, Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
  ext b b'
  have hC : chanC V ρ = traceR (V * ρ * Vᴴ) := rfl
  rw [chanC, h, hC]
  generalize V * ρ * Vᴴ = W
  simp only [traceR, emitK, stepU, Matrix.of_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.sum_apply, Fintype.sum_prod_type]
  have hs : ∀ (p : Prop) [Decidable p] (a : ℂ), star (if p then a else 0) = if p then star a else 0 :=
    fun p _ a => by split_ifs <;> simp
  simp only [hs, ite_mul, mul_ite, zero_mul, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    Finset.sum_mul, Finset.mul_sum, Finset.sum_ite_eq', ite_and]
  have hA : ∀ (x : r) (g : r → e → ℂ),
      (∑ x4 : r, ∑ x5 : e, if x = x4 then g x4 x5 else 0) = ∑ x5 : e, g x x5 := by
    intro x g; rw [Finset.sum_comm]; simp
  trans (∑ i : r, ∑ j : r', ∑ a' : e, ∑ a : e,
    U (j, b) a * W (i, a) (i, a') * star (U (j, b') a'))
  · refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x1 _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ite_true]
    rw [hA x]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [Finset.sum_comm]

/-- **Monotonicidade (exata).** Cego no tempo `t` ⇒ cego no tempo `t+1`. -/
theorem blind_step {V : Matrix (r × e) l ℂ} {ω : Matrix e e ℂ} (h : IsBlind V ω)
    (U : Matrix (r' × e') e ℂ) :
    IsBlind (stepV V U) (∑ j, emitK U j * ω * (emitK U j)ᴴ) := by
  intro ρ
  rw [chanC_step]
  simp_rw [h ρ, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]

lemma stepU_gram {U : Matrix (r' × e') e ℂ} (hU : Uᴴ * U = 1) :
    (stepU (r := r) U)ᴴ * stepU (r := r) U = 1 := by
  ext ⟨i, a⟩ ⟨i', a'⟩
  have h := congrFun (congrFun hU a) a'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
    Fintype.sum_prod_type] at h ⊢
  simp only [stepU, Matrix.of_apply]
  by_cases hii : i = i'
  · subst hii
    have hs : ∀ (p : Prop) [Decidable p] (c : ℂ), star (if p then c else 0) = if p then star c else 0 :=
      fun p _ c => by split_ifs <;> simp
    simp only [hs, ite_mul, mul_ite, zero_mul, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, ← ite_and, and_self]
    rw [Finset.sum_comm]
    simp only [Finset.sum_comm (γ := r)]
    simpa [Finset.sum_ite_eq', Prod.mk.injEq] using h
  · have hi : i' ≠ i := fun h => hii h.symm
    simp [hii, hi, Prod.mk.injEq]

/-- Isometrias: `V†V = 1` e `U†U = 1` ⇒ `V'†V' = 1`. -/
theorem stepV_isometry {V : Matrix (r × e) l ℂ} {U : Matrix (r' × e') e ℂ}
    (hV : Vᴴ * V = 1) (hU : Uᴴ * U = 1) : (stepV V U)ᴴ * stepV V U = 1 := by
  rw [stepV_eq, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (stepU U)ᴴ,
    stepU_gram hU, Matrix.one_mul, hV]

/-- **A recuperação exata não se perde ao continuar evaporando.** -/
theorem recovery_persists [Nonempty l] {V : Matrix (r × e) l ℂ} {U : Matrix (r' × e') e ℂ}
    (hV : Vᴴ * V = 1) (hU : Uᴴ * U = 1) {ω : Matrix e e ℂ} (h : IsBlind V ω) :
    ∃ M : e' ⊕ (r × r') → Matrix l (r × r') ℂ,
      (∑ i, (M i)ᴴ * M i = 1) ∧
      ∀ ρ, ∑ i, M i * chan (stepV V U) ρ * (M i)ᴴ = ρ :=
  exact_recovery_of_blind (stepV_isometry hV hU) (blind_step h U)

end Horizon

#print axioms Horizon.chanC_step
#print axioms Horizon.blind_step
#print axioms Horizon.recovery_persists
