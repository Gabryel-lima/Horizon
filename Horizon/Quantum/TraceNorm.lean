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

* `traceNorm_eq_zero_iff`: **definitude** `‖A‖₁ = 0 ↔ A = 0` (via reflexões de Householder `1 − 2vv†` e polarização) — logo `traceNorm` é uma **norma** (matrizes quadradas).

**O que isto NÃO é:** só vale para matrizes **quadradas**; não provamos que `‖A‖₁ = Σ σ_i(A)` (ou `Tr|A|`), nem `‖A‖_F ≤ ‖A‖₁`, nem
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

/-- Reflexão de Householder `1 − 2 v v†` (unitária se `‖v‖ = 1`). -/
def householder (v : n → ℂ) : Matrix n n ℂ := 1 - (2 : ℂ) • Matrix.vecMulVec v (star v)

lemma householder_mem (v : n → ℂ) (hv : star v ⬝ᵥ v = 1) :
    householder v ∈ Matrix.unitaryGroup n ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  set P : Matrix n n ℂ := Matrix.vecMulVec v (star v) with hP
  have hPs : star P = P := by
    ext i j
    simp [hP, Matrix.star_apply, Matrix.vecMulVec_apply, mul_comm]
  have hPP : P * P = P := by
    ext i j
    simp only [hP, Matrix.mul_apply, Matrix.vecMulVec_apply]
    have : ∑ k, star v k * v k = 1 := by simpa [dotProduct] using hv
    calc ∑ k, v i * star v k * (v k * star v j)
        = v i * (∑ k, star v k * v k) * star v j := by
          rw [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun k _ => by ring
      _ = v i * star v j := by rw [this]; ring
  have hW : star (householder v) = householder v := by
    unfold householder
    rw [← hP, star_sub, star_smul, hPs]
    simp
  rw [hW]
  unfold householder
  rw [← hP]
  have : (1 - (2 : ℂ) • P) * (1 - (2 : ℂ) • P) = 1 - (4 : ℂ) • P + (4 : ℂ) • (P * P) := by
    simp only [sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]
    module
  rw [this, hPP]; module

lemma trace_householder_mul (v : n → ℂ) (A : Matrix n n ℂ) :
    (householder v * A).trace = A.trace - 2 * (star v ⬝ᵥ A.mulVec v) := by
  unfold householder
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.smul_mul, Matrix.trace_smul]
  congr 2
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply, dotProduct,
    Matrix.mulVec]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- Se `Tr(W A) = 0` para toda unitária `W`, então `A = 0` (usa reflexões de Householder). -/
theorem eq_zero_of_forall_trace_unitary {A : Matrix n n ℂ}
    (h : ∀ W : Matrix.unitaryGroup n ℂ, ((W : Matrix n n ℂ) * A).trace = 0) : A = 0 := by
  have hTr : A.trace = 0 := by simpa using h 1
  have hq : ∀ v : n → ℂ, star v ⬝ᵥ v = 1 → star v ⬝ᵥ A.mulVec v = 0 := by
    intro v hv
    have := h ⟨householder v, householder_mem v hv⟩
    rw [trace_householder_mul, hTr] at this
    simpa using this
  have hall : ∀ x : n → ℂ, star x ⬝ᵥ A.mulVec x = 0 := by
    intro x
    by_cases hx : x = 0
    · simp [hx]
    · set c : ℝ := ∑ i, ‖x i‖ ^ 2 with hcdef
      have hc : star x ⬝ᵥ x = (c : ℂ) := by
        simp only [dotProduct, Pi.star_apply, hcdef]
        push_cast
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Complex.star_def, Complex.conj_mul']
      have hc0 : c ≠ 0 := by
        intro h0
        apply hx
        funext i
        have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => pow_nonneg (norm_nonneg (x i)) 2)).mp
          (by rw [← hcdef]; exact h0) i (Finset.mem_univ i)
        simpa using this
      have hcpos : 0 < c := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => by positivity) (Ne.symm hc0)
      set v : n → ℂ := ((Real.sqrt c : ℝ) : ℂ)⁻¹ • x with hv
      have hs : (Real.sqrt c : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hcpos).ne'
      have hv1 : star v ⬝ᵥ v = 1 := by
        rw [hv, star_smul, smul_dotProduct, dotProduct_smul, hc]
        simp only [smul_eq_mul, star_inv₀, Complex.star_def, Complex.conj_ofReal]
        rw [← mul_assoc, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hcpos.le]
        simp [hc0]
      have hq' := hq v hv1
      have hx' : x = ((Real.sqrt c : ℝ) : ℂ) • v := by
        rw [hv, smul_smul, mul_inv_cancel₀ (by exact_mod_cast hs), one_smul]
      rw [hx', Matrix.mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, hq']
      simp
  -- polarização: forma quadrática nula ⇒ operador nulo
  have hT : Matrix.toEuclideanLin A = 0 := by
    rw [← inner_map_self_eq_zero]
    intro x
    have := hall (WithLp.ofLp x)
    rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply]
    have h2 : star (WithLp.ofLp x) ⬝ᵥ A.mulVec (WithLp.ofLp x) = 0 := this
    rw [dotProduct_comm, star_dotProduct, ← star_zero ℂ, ← h2]
  exact (map_eq_zero_iff _ (Matrix.toEuclideanLin (m := n) (n := n) (𝕜 := ℂ)).injective).mp hT

/-- **Definitude**: `‖A‖₁ = 0 ↔ A = 0`. Junto com TN1–TN3 e a triangular, `traceNorm` é uma **norma**. -/
theorem traceNorm_eq_zero_iff (A : Matrix n n ℂ) : traceNorm A = 0 ↔ A = 0 := by
  constructor
  · intro h0
    refine eq_zero_of_forall_trace_unitary fun W => ?_
    have := norm_trace_mul_le_traceNorm W A
    rw [h0] at this
    exact norm_le_zero_iff.mp this
  · rintro rfl
    have := traceNorm_le_sqrt_card_mul_hsNorm (0 : Matrix n n ℂ)
    have h0 : hsNorm (0 : Matrix n n ℂ) = 0 := hsNorm_eq_zero.mpr rfl
    rw [h0, mul_zero] at this
    exact le_antisymm this (traceNorm_nonneg _)

end Horizon

#print axioms Horizon.traceNorm_le_sqrt_card_mul_hsNorm
#print axioms Horizon.traceNorm_add_le
#print axioms Horizon.traceNorm_smul
#print axioms Horizon.traceNorm_eq_zero_iff
