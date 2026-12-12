module

public import Horizon.Quantum.Reconstruction

@[expose] public section

/-!
# Unicidade da reconstrução e comparação com a forma de Harlow

`THEOREM` (ver `docs/MATEMATICA.md`, seção 6.9).

1. **Unicidade módulo núcleo** (`reconstruction_agree_on_range`): duas reconstruções `R, R'` de
   `O_L` (`(R⊗1)V = V O_L`) satisfazem `(R − R') K_a = 0` para todo `a`; logo coincidem em tudo
   que é multiplicado à direita por `𝒩(ρ)` (a imagem do canal): `R 𝒩(ρ) = R' 𝒩(ρ)`.
   Fora da imagem de `𝒩` a reconstrução **não** é única (o `ℛ†(O_L)` da seção 6.6 vale
   `⟨l₀|O_L|l₀⟩` no complemento do suporte; a forma de Harlow vale `O_L ⊗ 1` ali).
2. **Forma de Harlow** (`harlowOp`): se `K_a = U B_a` com `U` unitária e `B_a` o embutimento
   `|m⟩ ↦ |m⟩ ⊗ |χ_a⟩` (`r ≃ l × r₂`), então `U (O_L ⊗ 1_{r₂}) U†` é uma reconstrução
   (`harlowOp_reconstruction`) e, por (1), coincide com `ℛ†(O_L)` sobre a imagem de `𝒩`
   (`harlow_agrees_with_recovery`, para qualquer recuperador exato).
-/

open Matrix Kronecker

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Horizon

variable {l r e : Type*} [Fintype l] [Fintype r] [Fintype e]
  [DecidableEq l] [DecidableEq r] [DecidableEq e]

/-- Duas reconstruções de `O` diferem por algo que aniquila cada `K_a`. -/
lemma reconstruction_sub_mul_kraus {V : Matrix (r × e) l ℂ} {R R' : Matrix r r ℂ}
    {O : Matrix l l ℂ} (h : (R ⊗ₖ (1 : Matrix e e ℂ)) * V = V * O)
    (h' : (R' ⊗ₖ (1 : Matrix e e ℂ)) * V = V * O) (a : e) :
    (R - R') * kraus V a = 0 := by
  rw [kron_one_mul_eq_iff] at h h'
  rw [Matrix.sub_mul, h a, h' a, sub_self]

/-- **Unicidade módulo a imagem do canal.** -/
theorem reconstruction_agree_on_range {V : Matrix (r × e) l ℂ} {R R' : Matrix r r ℂ}
    {O : Matrix l l ℂ} (h : (R ⊗ₖ (1 : Matrix e e ℂ)) * V = V * O)
    (h' : (R' ⊗ₖ (1 : Matrix e e ℂ)) * V = V * O) (ρ : Matrix l l ℂ) :
    R * chan V ρ = R' * chan V ρ := by
  have hz : (R - R') * chan V ρ = 0 := by
    rw [chan_eq_sum_kraus, Matrix.mul_sum]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, reconstruction_sub_mul_kraus h h' a,
      Matrix.zero_mul, Matrix.zero_mul]
  rwa [Matrix.sub_mul, sub_eq_zero] at hz

section Harlow

variable {r₂ : Type*} [Fintype r₂] [DecidableEq r₂]

/-- Embutimento de Harlow: `(B_a)_{i,m} = δ_{i₁ = m} χ(i₂, a)`, com `r ≃ l × r₂`. -/
def harlowB (eqv : r ≃ l × r₂) (χ : r₂ × e → ℂ) (a : e) : Matrix r l ℂ :=
  Matrix.of fun i m => if (eqv i).1 = m then χ ((eqv i).2, a) else 0

/-- `O_L ⊗ 1_{r₂}` transportado para `r` por `eqv`. -/
def harlowTensor (eqv : r ≃ l × r₂) (O : Matrix l l ℂ) : Matrix r r ℂ :=
  Matrix.of fun i j => if (eqv i).2 = (eqv j).2 then O (eqv i).1 (eqv j).1 else 0

/-- Operador de Harlow `U (O_L ⊗ 1) U†`. -/
def harlowOp (eqv : r ≃ l × r₂) (U : Matrix r r ℂ) (O : Matrix l l ℂ) : Matrix r r ℂ :=
  U * harlowTensor eqv O * Uᴴ

lemma harlowTensor_mul_B (eqv : r ≃ l × r₂) (χ : r₂ × e → ℂ) (O : Matrix l l ℂ) (a : e) :
    harlowTensor eqv O * harlowB eqv χ a = harlowB eqv χ a * O := by
  ext i m
  simp only [harlowTensor, harlowB, Matrix.mul_apply, Matrix.of_apply]
  rw [← Equiv.sum_comp eqv.symm]
  simp [Fintype.sum_prod_type, Equiv.apply_symm_apply, mul_comm]

/-- A forma de Harlow é uma reconstrução. -/
theorem harlowOp_reconstruction {V : Matrix (r × e) l ℂ} (eqv : r ≃ l × r₂) (χ : r₂ × e → ℂ)
    {U : Matrix r r ℂ} (hU : Uᴴ * U = 1) (hK : ∀ a, kraus V a = U * harlowB eqv χ a)
    (O : Matrix l l ℂ) :
    (harlowOp eqv U O ⊗ₖ (1 : Matrix e e ℂ)) * V = V * O := by
  rw [kron_one_mul_eq_iff]
  intro a
  rw [hK a]
  simp only [harlowOp, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Uᴴ U, hU, Matrix.one_mul, harlowTensor_mul_B]

/-- **HA2.** Para *qualquer* recuperador exato `{M_i}` (`∑ M†M = 1`, `∑ M 𝒩(ρ) M† = ρ`),
`ℛ†(O_L) = ∑ M_i† O_L M_i` coincide com o operador de Harlow sobre a imagem de `𝒩`. -/
theorem harlow_agrees_with_recovery [Nonempty l] {k : Type*} [Fintype k] {V : Matrix (r × e) l ℂ}
    (M : k → Matrix l r ℂ) (hTP : ∑ i, (M i)ᴴ * M i = 1)
    (hrec : ∀ ρ : Matrix l l ℂ, ∑ i, M i * chan V ρ * (M i)ᴴ = ρ)
    (eqv : r ≃ l × r₂) (χ : r₂ × e → ℂ)
    {U : Matrix r r ℂ} (hU : Uᴴ * U = 1) (hK : ∀ a, kraus V a = U * harlowB eqv χ a)
    (O : Matrix l l ℂ) (ρ : Matrix l l ℂ) :
    (∑ i, (M i)ᴴ * O * M i) * chan V ρ = harlowOp eqv U O * chan V ρ := by
  have hα := recovery_scalar (V := V) M hrec
  have hR : ((∑ i, (M i)ᴴ * O * M i) ⊗ₖ (1 : Matrix e e ℂ)) * V = V * O := by
    rw [kron_one_mul_eq_iff]
    exact heisenberg_recovery_mul_kraus M hTP hα O
  exact reconstruction_agree_on_range hR (harlowOp_reconstruction eqv χ hU hK O) ρ

end Harlow

end Horizon

#print axioms Horizon.reconstruction_agree_on_range
#print axioms Horizon.harlow_agrees_with_recovery
