module

public import Horizon.Quantum.TraceNorm

@[expose] public section

/-!
# Recuperação aproximada em norma de traço (com fator de dimensão explícito)

Combina `dual_recovery_approx'` (HS→HS) com `traceNorm_le_sqrt_card_mul_hsNorm` (TN4):

  `‖ τ⁻¹ 𝒩†(𝒩(ρ)) − ρ ‖₁ ≤ τ⁻¹ √|L| (2 ε ‖ω‖_F + |L|² ε²) ‖ρ‖_F`,   `τ = ‖ω‖_F²`.

**O que isto é:** uma garantia **formal** em norma de traço para o recuperador `τ⁻¹ 𝒩†` (mapa
completamente positivo, **não** necessariamente preservador de traço, ver DR7), com o fator
`√|L|` da conversão HS→traço explícito. **O que NÃO é:** não é a cota `O(√ε)` de Uhlmann/KSW (esta
tem `ε` em norma de traço do complemento; aqui `ε` é a cegueira em HS e a constante carrega
`|L|^{5/2}`); o recuperador não é CPTP; e `‖ρ‖_F` (não `‖ρ‖₁`) aparece à direita — para estados
`‖ρ‖_F ≤ 1`.
-/

open Matrix

namespace Horizon

variable {l r e : Type*} [Fintype l] [Fintype r] [Fintype e]
  [DecidableEq l] [DecidableEq r] [DecidableEq e]

/-- **Recuperação aproximada em norma de traço** pelo dual reescalado. -/
theorem dual_recovery_trace (V : Matrix (r × e) l ℂ) (ω : Matrix e e ℂ) {ε : ℝ}
    (hε : 0 ≤ ε) (h : ApproxKL V ω ε) (hτ : 0 < hsNorm ω ^ 2) (ρ : Matrix l l ℂ) :
    traceNorm ((((hsNorm ω ^ 2 : ℝ) : ℂ))⁻¹ • dualChan V (chan V ρ) - ρ)
      ≤ (hsNorm ω ^ 2)⁻¹ * Real.sqrt (Fintype.card l) *
        ((2 * ε * hsNorm ω + (Fintype.card l : ℝ) ^ 2 * ε ^ 2) * hsNorm ρ) := by
  set τ : ℝ := hsNorm ω ^ 2 with hτdef
  have hτc : (τ : ℂ) ≠ 0 := by exact_mod_cast hτ.ne'
  have heq : ((τ : ℂ))⁻¹ • dualChan V (chan V ρ) - ρ
      = ((τ : ℂ))⁻¹ • (dualChan V (chan V ρ) - (τ : ℂ) • ρ) := by
    rw [smul_sub, smul_smul, inv_mul_cancel₀ hτc, one_smul]
  rw [heq, traceNorm_smul]
  have hn : ‖((τ : ℂ))⁻¹‖ = τ⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hτ.le]
  rw [hn]
  have h1 := traceNorm_le_sqrt_card_mul_hsNorm (dualChan V (chan V ρ) - (τ : ℂ) • ρ)
  have h2 := dual_recovery_approx' V ω hε h ρ
  calc τ⁻¹ * traceNorm _ ≤ τ⁻¹ * (Real.sqrt (Fintype.card l) * hsNorm _) :=
        mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hτ.le)
    _ ≤ τ⁻¹ * (Real.sqrt (Fintype.card l) *
          ((2 * ε * hsNorm ω + (Fintype.card l : ℝ) ^ 2 * ε ^ 2) * hsNorm ρ)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)) (inv_nonneg.mpr hτ.le)
    _ = _ := by ring

/-- Caso exato (`ε = 0`): `τ⁻¹ 𝒩†(𝒩(ρ)) = ρ`, erro em traço zero. -/
theorem dual_recovery_trace_exact (V : Matrix (r × e) l ℂ) (ω : Matrix e e ℂ)
    (h : ApproxKL V ω 0) (hτ : 0 < hsNorm ω ^ 2) (ρ : Matrix l l ℂ) :
    traceNorm ((((hsNorm ω ^ 2 : ℝ) : ℂ))⁻¹ • dualChan V (chan V ρ) - ρ) = 0 := by
  have := dual_recovery_trace V ω le_rfl h hτ ρ
  have h0 : (hsNorm ω ^ 2)⁻¹ * Real.sqrt (Fintype.card l) *
      ((2 * 0 * hsNorm ω + (Fintype.card l : ℝ) ^ 2 * 0 ^ 2) * hsNorm ρ) = 0 := by ring
  exact le_antisymm (h0 ▸ this) (traceNorm_nonneg _)

end Horizon

#print axioms Horizon.dual_recovery_trace
#print axioms Horizon.dual_recovery_trace_exact
