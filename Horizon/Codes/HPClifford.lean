module

public import Horizon.Codes.StabilizerFidelity

@[expose] public section

/-!
# Fechamento de `StabIso` por unitárias Clifford e o código Hayden–Preskill

`THEOREM` (ver `docs/MATEMATICA.md`, seção 6.28).

* `StabIso.mapClifford`: se `C` é `StabIso` e `U` é unitária que leva Paulis em Paulis
  (`U Q_{g₀} = c Q_g U`), então `U · C.V` é `StabIso` (de outro tamanho `r × e`).
-/

open Matrix Kronecker

namespace Horizon

variable {k r e r0 e0 : ℕ}

namespace StabIso

/-- Fechamento por unitárias Clifford entre dois cortes `R×E` e `R₀×E₀`. -/
noncomputable def mapClifford (C : StabIso k r0 e0)
    (U : Matrix ((Fin r → ZMod 2) × (Fin e → ZMod 2)) ((Fin r0 → ZMod 2) × (Fin e0 → ZMod 2)) ℂ)
    (hU1 : Uᴴ * U = 1) (hU2 : U * Uᴴ = 1)
    (hCl : ∀ g0 : PhysVec r0 e0, ∃ (g : PhysVec r e) (c : ℂ), U * Qm g0 = c • (Qm g * U)) :
    StabIso k r e where
  V := U * C.V
  isometry := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, hU1, Matrix.one_mul,
      C.isometry]
  cov := by
    intro a
    obtain ⟨φ, c, h⟩ := C.cov a
    obtain ⟨g, c2, h2⟩ := hCl φ
    refine ⟨g, c * c2, ?_⟩
    rw [Matrix.mul_assoc, h, Matrix.mul_smul, ← Matrix.mul_assoc U, h2, Matrix.smul_mul,
      smul_smul, Matrix.mul_assoc]
  Gs := C.Gs.image fun g0 => Classical.choose (hCl g0)
  stab := by
    intro g hg
    obtain ⟨g0, hg0, rfl⟩ := Finset.mem_image.mp hg
    obtain ⟨ε, hε⟩ := C.stab g0 hg0
    have h2 := Classical.choose_spec (Classical.choose_spec (hCl g0))
    set g1 := Classical.choose (hCl g0)
    set c := Classical.choose (Classical.choose_spec (hCl g0))
    have hc : c ≠ 0 := by
      intro h0
      rw [h0, zero_smul] at h2
      have : Qm g0 = 0 := by
        have := congrArg (fun M => Uᴴ * M) h2
        simpa [← Matrix.mul_assoc, hU1] using this
      have hu := Qm_unitary_left g0
      rw [this] at hu
      simp at hu
    refine ⟨ε * c, ?_⟩
    have h3 : Qm g1 * U = c⁻¹ • (U * Qm g0) := by
      rw [h2, smul_smul, inv_mul_cancel₀ hc, one_smul]
    have h4 : Qm g1 * (U * C.V) = c⁻¹ • (U * (Qm g0 * C.V)) := by
      rw [← Matrix.mul_assoc, h3, Matrix.smul_mul, Matrix.mul_assoc]
    rw [h4, smul_smul, show ε * c * c⁻¹ = ε by field_simp, ← Matrix.mul_smul, hε]
  proj := by
    obtain ⟨coef, hcoef⟩ := C.proj
    let f : PhysVec r0 e0 → PhysVec r e := fun g0 => Classical.choose (hCl g0)
    let cf : PhysVec r0 e0 → ℂ := fun g0 => Classical.choose (Classical.choose_spec (hCl g0))
    have hf : ∀ g0, U * Qm g0 = cf g0 • (Qm (f g0) * U) := fun g0 =>
      Classical.choose_spec (Classical.choose_spec (hCl g0))
    refine ⟨fun g => ∑ g0 ∈ C.Gs.filter (fun g0 => f g0 = g), coef g0 * cf g0, ?_⟩
    have h1 : (U * C.V) * (U * C.V)ᴴ = ∑ g0 ∈ C.Gs, (coef g0 * cf g0) • Qm (f g0) := by
      rw [Matrix.conjTranspose_mul, show U * C.V * (C.Vᴴ * Uᴴ) = U * (C.V * C.Vᴴ) * Uᴴ by
        simp only [Matrix.mul_assoc], hcoef, Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun g0 _ => ?_
      rw [Matrix.mul_smul, Matrix.smul_mul, hf g0, Matrix.smul_mul,
        Matrix.mul_assoc, hU2, Matrix.mul_one, smul_smul]
    rw [h1, ← Finset.sum_fiberwise_of_maps_to (s := C.Gs) (t := C.Gs.image f) (g := f)
      (fun x hx => Finset.mem_image_of_mem f hx)]
    refine Finset.sum_congr rfl fun g hg => ?_
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun g0 hg0 => ?_
    rw [(Finset.mem_filter.mp hg0).2]

end StabIso

end Horizon
