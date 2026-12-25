module

public import Horizon.Quantum.ReconstructionUnique

@[expose] public section

/-!
# Teorema de estrutura (forma de Harlow, com isometria parcial)

`THEOREM` (ver `docs/MATEMATICA.md`, seção 6.10).

Se o complemento é cego (+ isometria), existem `W_s : ℂ^l → ℂ^r` com **imagens ortogonais**
(`W_s† W_t = δ_{st} ν_s • 1`, `ν_s ∈ {0,1}`) e coeficientes `χ_{ps}` (nulos onde `ν_s = 0`) tais que

    K_p = ∑_s χ_{ps} • W_s .

Em palavras: `V = (W ⊗ 1_E)(1_l ⊗ |χ⟩)`, com `|χ⟩ = ∑ χ_{ps} |s⟩|p⟩ ∈ ℂ^e ⊗ ℂ^e`, onde
`W : ℂ^l ⊗ ℂ^e → ℂ^r` é uma **isometria parcial** e `χ` é o estado do ambiente. A recíproca
(`blind_of_harlowData`) vale sem `V†V = 1`: `Nonempty (HarlowData V) ↔ ∃ ω, IsBlind V ω` (sob isometria).

**O que isto NÃO é:** a forma de Harlow com `U` *unitária* em `ℂ^r`. Essa forma é **falsa em geral**:
exige `r ≃ l × r₂`, logo `|l|` divide `|r|` (contraexemplo: inclusão `ℂ² → ℂ³` com `|e| = 1`).
Para a reconstrução isso é irrelevante: `∑_s W_s O W_s†` já é uma reconstrução de `O`
(`structure_operator_reconstruction`).
-/

open Matrix Kronecker
open scoped ComplexOrder

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Horizon

variable {l r e : Type*} [Fintype l] [Fintype r] [Fintype e]
  [DecidableEq l] [DecidableEq r] [DecidableEq e]

/-- Dados de estrutura: `K_p = ∑_s χ_{ps} W_s`, `W_s† W_t = δ ν_s`, `ν_s ∈ {0,1}`, `χ = 0` onde `ν = 0`. -/
structure HarlowData (V : Matrix (r × e) l ℂ) where
  W : e → Matrix r l ℂ
  χ : e → e → ℂ
  ν : e → ℂ
  gram : ∀ s t, (W s)ᴴ * W t = (if s = t then ν s else 0) • (1 : Matrix l l ℂ)
  idem : ∀ s, ν s * ν s = ν s
  supp : ∀ p s, ν s = 0 → χ p s = 0
  kraus_eq : ∀ p, kraus V p = ∑ s, χ p s • W s

/-- `K_p = ∑_s conj(U_{ps}) F_s` (inversa da rotação). -/
lemma kraus_eq_sum_rot {K : e → Matrix r l ℂ} {U : Matrix e e ℂ} (hU : U * Uᴴ = 1) (p : e) :
    K p = ∑ s, star (U p s) • rot K U s := by
  unfold rot
  simp_rw [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  have hpq : ∀ q, ∑ s, star (U p s) * U q s = if p = q then 1 else 0 := by
    intro q
    have := congrFun (congrFun hU q) p
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at this
    simpa [eq_comm, mul_comm] using this
  simp_rw [← Finset.sum_smul, hpq]
  simp

/-- **Teorema de estrutura.** Complemento cego + isometria ⇒ forma de Harlow (isometria parcial). -/
theorem harlowData_of_blind [Nonempty l] {V : Matrix (r × e) l ℂ} {ω : Matrix e e ℂ}
    (hV : Vᴴ * V = 1) (h : IsBlind V ω) : Nonempty (HarlowData V) := by
  obtain ⟨hpsd, htr⟩ := blind_state hV h
  obtain ⟨U, lam, hU1, hU2, hlam, hspec⟩ := exists_spectral ωᵀ hpsd.transpose
  have hG : ∀ p q, (kraus V p)ᴴ * kraus V q = ω q p • (1 : Matrix l l ℂ) :=
    kraus_gram_of_blind h
  have hD : Uᴴ * ωᵀ * U = Matrix.diagonal (fun s => (lam s : ℂ)) := by
    rw [hspec]
    calc Uᴴ * (U * Matrix.diagonal (fun s => (lam s : ℂ)) * Uᴴ) * U
        = (Uᴴ * U) * Matrix.diagonal (fun s => (lam s : ℂ)) * (Uᴴ * U) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hU2]; simp
  have hF : ∀ s t, (rot (kraus V) U s)ᴴ * rot (kraus V) U t
      = (if s = t then (lam s : ℂ) else 0) • (1 : Matrix l l ℂ) := by
    intro s t
    rw [rot_gram hG, hD, Matrix.diagonal_apply]
  set F := rot (kraus V) U with hFdef
  -- ν_s = 1 se λ_s > 0, senão 0
  have hcl : ∀ s, coef lam s * (Real.sqrt (lam s) : ℂ) = if 0 < lam s then 1 else 0 := by
    intro s
    unfold coef
    by_cases hp : 0 < lam s
    · have : (Real.sqrt (lam s) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
      simp only [hp, ite_true]
      field_simp
    · simp [hp]
  refine ⟨{ W := fun s => coef lam s • F s
            χ := fun p s => star (U p s) * (Real.sqrt (lam s) : ℂ)
            ν := fun s => if 0 < lam s then 1 else 0
            gram := ?_
            idem := ?_
            supp := ?_
            kraus_eq := ?_ }⟩
  · intro s t
    rw [Matrix.conjTranspose_smul, coef_star, Matrix.smul_mul, Matrix.mul_smul, hF, smul_smul,
      smul_smul]
    by_cases hst : s = t
    · subst hst
      congr 1
      simp only [ite_true]
      have := coef_mul_lam hlam s
      have h2 := hcl s
      calc coef lam s * coef lam s * (lam s : ℂ)
          = coef lam s * (Real.sqrt (lam s) : ℂ) := by rw [mul_assoc, this]
        _ = _ := h2
    · simp [hst]
  · intro s; by_cases hp : 0 < lam s <;> simp [hp]
  · intro p s hs
    have : ¬ 0 < lam s := by
      intro hp; simp [hp] at hs
    have h0 : lam s = 0 := le_antisymm (not_lt.mp this) (hlam s)
    simp [h0]
  · intro p
    conv_lhs => rw [kraus_eq_sum_rot (K := kraus V) hU1 p]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hp : 0 < lam s
    · rw [smul_smul]
      congr 1
      · have := hcl s
        simp only [hp, ite_true] at this
        calc star (U p s) = star (U p s) * (coef lam s * (Real.sqrt (lam s) : ℂ)) := by rw [this, mul_one]
          _ = _ := by ring
    · have h0 : lam s = 0 := le_antisymm (not_lt.mp hp) (hlam s)
      have : F s = 0 := F_eq_zero_of_lam_zero hF h0
      simp [h0]
      exact Or.inr this

variable {V : Matrix (r × e) l ℂ}

/-- `∑_s W_s O W_s†` é uma reconstrução de `O` (forma estrutural de Harlow). -/
theorem structure_operator_reconstruction (D : HarlowData V) (O : Matrix l l ℂ) :
    ((∑ s, D.W s * O * (D.W s)ᴴ) ⊗ₖ (1 : Matrix e e ℂ)) * V = V * O := by
  rw [kron_one_mul_eq_iff]
  intro p
  rw [D.kraus_eq p, Matrix.mul_sum, Matrix.sum_mul]
  have step : ∀ s, (∑ t, D.W t * O * (D.W t)ᴴ) * (D.χ p s • D.W s) = D.χ p s • (D.W s * O) := by
    intro s
    rw [Matrix.sum_mul, Finset.sum_eq_single s]
    · have hs : D.χ p s * D.ν s = D.χ p s := by
        by_cases h0 : D.ν s = 0
        · rw [D.supp p s h0]; simp
        · have h1 : D.ν s = 1 := by
            have h2 : D.ν s * D.ν s = D.ν s * 1 := by rw [mul_one]; exact D.idem s
            exact mul_left_cancel₀ h0 h2
          rw [h1, mul_one]
      rw [Matrix.mul_smul]
      simp only [Matrix.mul_assoc]
      rw [D.gram s s, if_pos rfl]
      simp [Matrix.mul_smul, smul_smul, hs]
    · intro t _ ht
      rw [Matrix.mul_smul]
      simp only [Matrix.mul_assoc]
      rw [D.gram t s, if_neg ht]
      simp
    · simp
  simp_rw [step]
  rw [Finset.sum_congr rfl fun s _ => (by rw [Matrix.smul_mul] : D.χ p s • (D.W s * O) = (D.χ p s • D.W s) * O)]

/-- Sobre a imagem de `𝒩`, toda reconstrução coincide com `∑ W_s O W_s†`. -/
theorem structure_agrees_on_range (D : HarlowData V) {R : Matrix r r ℂ} {O : Matrix l l ℂ}
    (hR : (R ⊗ₖ (1 : Matrix e e ℂ)) * V = V * O) (ρ : Matrix l l ℂ) :
    R * chan V ρ = (∑ s, D.W s * O * (D.W s)ᴴ) * chan V ρ :=
  reconstruction_agree_on_range hR (structure_operator_reconstruction D O) ρ

/-- **Recíproca.** A forma de Harlow implica complemento cego (sem `hV`, sem `Nonempty`). -/
theorem blind_of_harlowData (D : HarlowData V) : ∃ ω : Matrix e e ℂ, IsBlind V ω := by
  refine blind_of_reconstruction V fun O => ⟨∑ s, D.W s * O * (D.W s)ᴴ,
    structure_operator_reconstruction D O, ?_⟩
  have : (∑ s, D.W s * O * (D.W s)ᴴ)ᴴ = ∑ s, D.W s * Oᴴ * (D.W s)ᴴ := by
    rw [Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [this]
  exact structure_operator_reconstruction D Oᴴ

end Horizon

#print axioms Horizon.harlowData_of_blind
#print axioms Horizon.structure_operator_reconstruction
#print axioms Horizon.blind_of_harlowData
