module

public import Horizon.Quantum.Channels
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

/-!
# Knill–Laflamme aproximado — fase 1: dualidade em norma de Hilbert–Schmidt

`THEOREM` (ver `docs/MATEMATICA.md`, seção 6.12).

Define o **defeito de cegueira** do complemento e o **defeito de Knill–Laflamme**

    D_C(ρ) = 𝒩ᶜ(ρ) − Tr(ρ) ω ,        D_KL(Y) = V†(1 ⊗ Y)V − Tr(Yω) 1 ,

e prova que são **adjuntos** para o produto de Hilbert–Schmidt (`defect_adjoint`) e que, na norma
de Frobenius `‖·‖_F`,

    ‖D_C(ρ)‖_F ≤ ε ‖ρ‖_F  ∀ρ      ⇔      ‖D_KL(Y)‖_F ≤ ε ‖Y‖_F  ∀Y         (`approxBlind_iff_approxKL`).

Para `ε = 0` recupera `IsBlind ⇔ KL` (`approxBlind_zero_iff`).

**O que isto NÃO é:** a recuperação aproximada. A fase 2 (`ε`-cego ⇒ recuperação com erro `O(√ε)`)
exige a unicidade de Stinespring/Uhlmann com normas de traço/diamante, ausentes do Mathlib, e
**não** foi feita. A norma de Frobenius não é a de traço: `‖X‖₁ ≤ √d ‖X‖_F`, com perda de dimensão.
-/

open Matrix Kronecker

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Horizon

section HS

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Vetor em `ℂ^{m×n}` com a norma euclidiana (= norma de Frobenius). -/
def hsVec (A : Matrix m n ℂ) : EuclideanSpace ℂ (m × n) := WithLp.toLp 2 fun p => A p.1 p.2

/-- Norma de Hilbert–Schmidt (Frobenius). -/
noncomputable def hsNorm (A : Matrix m n ℂ) : ℝ := ‖hsVec A‖

lemma hsNorm_nonneg (A : Matrix m n ℂ) : 0 ≤ hsNorm A := norm_nonneg _

lemma hsNorm_eq_zero {A : Matrix m n ℂ} : hsNorm A = 0 ↔ A = 0 := by
  unfold hsNorm
  rw [norm_eq_zero]
  constructor
  · intro h; ext i j
    have := congrArg (fun v : EuclideanSpace ℂ (m × n) => v (i, j)) h
    simpa [hsVec] using this
  · rintro rfl; ext p; simp [hsVec]

/-- `⟨A, B⟩_HS = Tr(A† B) = ⟨hsVec A, hsVec B⟩`. -/
lemma trace_conjTranspose_mul_eq_inner (A B : Matrix m n ℂ) :
    (Aᴴ * B).trace = inner ℂ (hsVec A) (hsVec B) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    PiLp.inner_apply, hsVec, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [mul_comm]

/-- Cauchy–Schwarz para `Tr(A†B)`. -/
lemma norm_trace_conjTranspose_mul_le (A B : Matrix m n ℂ) :
    ‖(Aᴴ * B).trace‖ ≤ hsNorm A * hsNorm B := by
  rw [trace_conjTranspose_mul_eq_inner]
  exact norm_inner_le_norm _ _

lemma hsNorm_sq_eq_trace (A : Matrix m n ℂ) :
    ((hsNorm A ^ 2 : ℝ) : ℂ) = (Aᴴ * A).trace := by
  rw [trace_conjTranspose_mul_eq_inner]
  unfold hsNorm
  rw [Complex.ofReal_pow]
  exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (hsVec A)).symm

end HS

variable {l r e : Type*} [Fintype l] [Fintype r] [Fintype e]
  [DecidableEq l] [DecidableEq r] [DecidableEq e]

/-- Defeito de cegueira: `𝒩ᶜ(ρ) − Tr(ρ) ω`. -/
noncomputable def defectC (V : Matrix (r × e) l ℂ) (ω : Matrix e e ℂ) (ρ : Matrix l l ℂ) :
    Matrix e e ℂ := chanC V ρ - ρ.trace • ω

/-- Defeito de Knill–Laflamme: `V†(1⊗Y)V − Tr(Yω) 1`. -/
noncomputable def defectKL (V : Matrix (r × e) l ℂ) (ω : Matrix e e ℂ) (Y : Matrix e e ℂ) :
    Matrix l l ℂ := Vᴴ * ((1 : Matrix r r ℂ) ⊗ₖ Y) * V - (Y * ω).trace • (1 : Matrix l l ℂ)

/-- `ε`-cego (norma de Hilbert–Schmidt). -/
def ApproxBlind (V : Matrix (r × e) l ℂ) (ω : Matrix e e ℂ) (ε : ℝ) : Prop :=
  ∀ ρ : Matrix l l ℂ, hsNorm (defectC V ω ρ) ≤ ε * hsNorm ρ

/-- `ε`-Knill–Laflamme (norma de Hilbert–Schmidt). -/
def ApproxKL (V : Matrix (r × e) l ℂ) (ω : Matrix e e ℂ) (ε : ℝ) : Prop :=
  ∀ Y : Matrix e e ℂ, hsNorm (defectKL V ω Y) ≤ ε * hsNorm Y

/-- **Adjunção:** `Tr(Y† D_C(ρ)) = Tr(D_KL(Y)† ρ)` (precisa `ω` hermitiana). -/
lemma defect_adjoint (V : Matrix (r × e) l ℂ) {ω : Matrix e e ℂ} (hω : ωᴴ = ω)
    (Y : Matrix e e ℂ) (ρ : Matrix l l ℂ) :
    (Yᴴ * defectC V ω ρ).trace = ((defectKL V ω Y)ᴴ * ρ).trace := by
  unfold defectC defectKL
  have h1 : (Yᴴ * chanC V ρ).trace = ((Vᴴ * ((1 : Matrix r r ℂ) ⊗ₖ Y) * V)ᴴ * ρ).trace := by
    rw [trace_mul_chanC]
    have : (Vᴴ * ((1 : Matrix r r ℂ) ⊗ₖ Y) * V)ᴴ = Vᴴ * ((1 : Matrix r r ℂ) ⊗ₖ Yᴴ) * V := by
      simp [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.mul_assoc]
    rw [this, Matrix.trace_mul_comm]
  have h2 : (Yᴴ * (ρ.trace • ω)).trace = ((((Y * ω).trace • (1 : Matrix l l ℂ)))ᴴ * ρ).trace := by
    have hc : star ((Y * ω).trace) = (Yᴴ * ω).trace := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hω, Matrix.trace_mul_comm]
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hc, Matrix.mul_smul, Matrix.trace_smul,
      Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul]
    simp [mul_comm]
  rw [Matrix.mul_sub, Matrix.trace_sub, h1, h2, Matrix.conjTranspose_sub, Matrix.sub_mul,
    Matrix.trace_sub]

/-- **Dualidade ε ↔ ε** em norma de Hilbert–Schmidt. -/
theorem approxBlind_iff_approxKL (V : Matrix (r × e) l ℂ) {ω : Matrix e e ℂ} (hω : ωᴴ = ω)
    {ε : ℝ} (hε : 0 ≤ ε) : ApproxBlind V ω ε ↔ ApproxKL V ω ε := by
  constructor
  · intro h Y
    set D := defectKL V ω Y with hD
    have key : ((hsNorm D ^ 2 : ℝ) : ℂ) = (Yᴴ * defectC V ω D).trace := by
      rw [defect_adjoint V hω, ← hD]; exact hsNorm_sq_eq_trace D
    have h3 : hsNorm D ^ 2 ≤ hsNorm Y * (ε * hsNorm D) := by
      calc hsNorm D ^ 2 = ‖((hsNorm D ^ 2 : ℝ) : ℂ)‖ := by
            rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
        _ = ‖(Yᴴ * defectC V ω D).trace‖ := by rw [key]
        _ ≤ hsNorm Y * hsNorm (defectC V ω D) := norm_trace_conjTranspose_mul_le _ _
        _ ≤ hsNorm Y * (ε * hsNorm D) :=
            mul_le_mul_of_nonneg_left (h D) (hsNorm_nonneg _)
    by_cases h0 : hsNorm D = 0
    · rw [h0]; exact mul_nonneg hε (hsNorm_nonneg _)
    · have hp : 0 < hsNorm D := lt_of_le_of_ne (hsNorm_nonneg _) (Ne.symm h0)
      nlinarith [h3, hsNorm_nonneg Y]
  · intro h ρ
    set X := defectC V ω ρ with hX
    have key : ((hsNorm X ^ 2 : ℝ) : ℂ) = ((defectKL V ω X)ᴴ * ρ).trace := by
      rw [← defect_adjoint V hω, ← hX]; exact hsNorm_sq_eq_trace X
    have h3 : hsNorm X ^ 2 ≤ (ε * hsNorm X) * hsNorm ρ := by
      calc hsNorm X ^ 2 = ‖((hsNorm X ^ 2 : ℝ) : ℂ)‖ := by
            rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
        _ = ‖((defectKL V ω X)ᴴ * ρ).trace‖ := by rw [key]
        _ ≤ hsNorm (defectKL V ω X) * hsNorm ρ := norm_trace_conjTranspose_mul_le _ _
        _ ≤ (ε * hsNorm X) * hsNorm ρ :=
            mul_le_mul_of_nonneg_right (h X) (hsNorm_nonneg _)
    by_cases h0 : hsNorm X = 0
    · rw [h0]; exact mul_nonneg hε (hsNorm_nonneg _)
    · have hp : 0 < hsNorm X := lt_of_le_of_ne (hsNorm_nonneg _) (Ne.symm h0)
      nlinarith [h3, hsNorm_nonneg ρ]

/-- `‖Aᴴ‖_F = ‖A‖_F`. -/
lemma hsNorm_conjTranspose {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    hsNorm Aᴴ = hsNorm A := by
  have h : ((hsNorm Aᴴ ^ 2 : ℝ) : ℂ) = ((hsNorm A ^ 2 : ℝ) : ℂ) := by
    rw [hsNorm_sq_eq_trace, hsNorm_sq_eq_trace, Matrix.conjTranspose_conjTranspose,
      Matrix.trace_mul_comm]
  have h' : hsNorm Aᴴ ^ 2 = hsNorm A ^ 2 := by exact_mod_cast h
  exact (sq_eq_sq₀ (hsNorm_nonneg _) (hsNorm_nonneg _)).mp h'

/-- **Adjunção sem hipótese sobre `ω`:** `Tr(Y† D_C(ρ)) = Tr(ρ D_KL(Y†))`. -/
lemma defect_adjoint' (V : Matrix (r × e) l ℂ) (ω : Matrix e e ℂ)
    (Y : Matrix e e ℂ) (ρ : Matrix l l ℂ) :
    (Yᴴ * defectC V ω ρ).trace = (ρ * defectKL V ω Yᴴ).trace := by
  unfold defectC defectKL
  have h1 : (Yᴴ * chanC V ρ).trace = (ρ * (Vᴴ * ((1 : Matrix r r ℂ) ⊗ₖ Yᴴ) * V)).trace := by
    rw [trace_mul_chanC, Matrix.trace_mul_comm]
  have h2 : (Yᴴ * (ρ.trace • ω)).trace = (ρ * ((Yᴴ * ω).trace • (1 : Matrix l l ℂ))).trace := by
    rw [Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul,
      smul_eq_mul, smul_eq_mul, mul_comm]
  rw [Matrix.mul_sub, Matrix.trace_sub, h1, h2, Matrix.mul_sub, Matrix.trace_sub]

/-- **Dualidade ε ↔ ε sem exigir `ω` hermitiana.** -/
theorem approxBlind_iff_approxKL' (V : Matrix (r × e) l ℂ) (ω : Matrix e e ℂ)
    {ε : ℝ} (hε : 0 ≤ ε) : ApproxBlind V ω ε ↔ ApproxKL V ω ε := by
  constructor
  · intro h Y
    set D := defectKL V ω Y with hD
    have key : ((hsNorm D ^ 2 : ℝ) : ℂ) = (Y * defectC V ω Dᴴ).trace := by
      have := defect_adjoint' V ω Yᴴ Dᴴ
      simp only [Matrix.conjTranspose_conjTranspose] at this
      rw [this, ← hD, hsNorm_sq_eq_trace D]
    have h3 : hsNorm D ^ 2 ≤ hsNorm Y * (ε * hsNorm D) := by
      calc hsNorm D ^ 2 = ‖((hsNorm D ^ 2 : ℝ) : ℂ)‖ := by
            rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
        _ = ‖((Yᴴ)ᴴ * defectC V ω Dᴴ).trace‖ := by
            rw [key, Matrix.conjTranspose_conjTranspose]
        _ ≤ hsNorm Yᴴ * hsNorm (defectC V ω Dᴴ) := norm_trace_conjTranspose_mul_le _ _
        _ ≤ hsNorm Y * (ε * hsNorm D) := by
            have := h Dᴴ
            rw [hsNorm_conjTranspose] at this ⊢
            exact mul_le_mul_of_nonneg_left this (hsNorm_nonneg _)
    by_cases h0 : hsNorm D = 0
    · rw [h0]; exact mul_nonneg hε (hsNorm_nonneg _)
    · have hp : 0 < hsNorm D := lt_of_le_of_ne (hsNorm_nonneg _) (Ne.symm h0)
      nlinarith [h3, hsNorm_nonneg Y]
  · intro h ρ
    set X := defectC V ω ρ with hX
    have key : ((hsNorm X ^ 2 : ℝ) : ℂ) = (ρ * defectKL V ω Xᴴ).trace := by
      rw [← defect_adjoint', ← hX]; exact hsNorm_sq_eq_trace X
    have h3 : hsNorm X ^ 2 ≤ (ε * hsNorm X) * hsNorm ρ := by
      calc hsNorm X ^ 2 = ‖((hsNorm X ^ 2 : ℝ) : ℂ)‖ := by
            rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
        _ = ‖(((defectKL V ω Xᴴ)ᴴ)ᴴ * ρ).trace‖ := by
            rw [key, Matrix.conjTranspose_conjTranspose, Matrix.trace_mul_comm]
        _ ≤ hsNorm ((defectKL V ω Xᴴ)ᴴ) * hsNorm ρ := norm_trace_conjTranspose_mul_le _ _
        _ ≤ (ε * hsNorm X) * hsNorm ρ := by
            have := h Xᴴ
            rw [hsNorm_conjTranspose] at this
            rw [hsNorm_conjTranspose]
            exact mul_le_mul_of_nonneg_right this (hsNorm_nonneg _)
    by_cases h0 : hsNorm X = 0
    · rw [h0]; exact mul_nonneg hε (hsNorm_nonneg _)
    · have hp : 0 < hsNorm X := lt_of_le_of_ne (hsNorm_nonneg _) (Ne.symm h0)
      nlinarith [h3, hsNorm_nonneg ρ]

/-- `ε = 0`: recupera a definição exata. -/
theorem approxBlind_zero_iff (V : Matrix (r × e) l ℂ) (ω : Matrix e e ℂ) :
    ApproxBlind V ω 0 ↔ IsBlind V ω := by
  constructor
  · intro h ρ
    have := h ρ
    rw [zero_mul] at this
    have h0 : hsNorm (defectC V ω ρ) = 0 := le_antisymm this (hsNorm_nonneg _)
    exact sub_eq_zero.mp (hsNorm_eq_zero.mp h0)
  · intro h ρ
    have : defectC V ω ρ = 0 := by unfold defectC; rw [h ρ, sub_self]
    rw [this, zero_mul]
    exact le_of_eq (hsNorm_eq_zero.mpr rfl)

end Horizon

#print axioms Horizon.approxBlind_iff_approxKL
#print axioms Horizon.approxBlind_zero_iff
#print axioms Horizon.approxBlind_iff_approxKL'
