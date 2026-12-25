module

public import Horizon.Codes.StabilizerOptimal

@[expose] public section

/-!
# Completação TP do mapa de Petz e `F_e = 1/|S|` exato (seção 6.32)

`tpPetz`: Kraus de Petz `M_a = s K_a† S` mais `M'_j = |i₀⟩⟨j| (𝟙 − Π)`, `Π = S τ S`; então
`Σ M†M = Π + (𝟙 − Π) = 𝟙`. Para `StabIso` o canal TP resultante tem `F_e = 1/|S|`.
-/

open Matrix Kronecker

namespace Horizon

variable {k r e : ℕ}

/-- Petz completado ao canal TP. -/
noncomputable def tpPetz {l r' e' : Type*} [Fintype l] [Fintype r'] [Fintype e']
    [DecidableEq l] [DecidableEq r'] [DecidableEq e']
    (K : e' → Matrix r' l ℂ) (s : Matrix l l ℂ) (S : Matrix r' r' ℂ) (i0 : l) :
    e' ⊕ r' → Matrix l r' ℂ :=
  Sum.elim (petzM K s S)
    (fun j => Matrix.single i0 j (1 : ℂ) * (1 - S * krausMap K (s * s) * S))

lemma tpPetz_tp {l r' e' : Type*} [Fintype l] [Fintype r'] [Fintype e']
    [DecidableEq l] [DecidableEq r'] [DecidableEq e']
    (K : e' → Matrix r' l ℂ) (s : Matrix l l ℂ) (S : Matrix r' r' ℂ) (i0 : l)
    (hs : sᴴ = s) (hS : IsPinvSqrt (krausMap K (s * s)) S) :
    ∑ x, (tpPetz K s S i0 x)ᴴ * tpPetz K s S i0 x = 1 := by
  rw [Fintype.sum_sum_type]
  simp only [tpPetz, Sum.elim_inl, Sum.elim_inr]
  rw [petz_tp hs hS.herm]
  set hP := S * krausMap K (s * s) * S with hPdef
  have hH : hPᴴ = hP := hS.proj_herm
  have hI : hP * hP = hP := hS.proj_idem
  have h1 : ∑ j : r', (Matrix.single i0 j (1 : ℂ) * (1 - hP))ᴴ * (Matrix.single i0 j (1 : ℂ) * (1 - hP))
      = (1 - hP) := by
    have : ∀ j : r', (Matrix.single i0 j (1 : ℂ) * (1 - hP))ᴴ * (Matrix.single i0 j (1 : ℂ) * (1 - hP))
        = (1 - hP)ᴴ * Matrix.single j j (1 : ℂ) * (1 - hP) := by
      intro j
      rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.single i0 j (1 : ℂ))ᴴ,
        Matrix.conjTranspose_single, star_one, Matrix.single_mul_single_same, one_mul]
      simp only [Matrix.mul_assoc]
    simp_rw [this]
    rw [← Finset.sum_mul, ← Matrix.mul_sum, Matrix.sum_single_one, Matrix.mul_one,
      Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hH, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_sub, Matrix.mul_one, hI]
    abel
  rw [h1]
  abel

open Classical in
lemma entFid_le_of_sum {α β γ l m : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype l]
    [Fintype m] [DecidableEq l] [DecidableEq m]
    (N : α ⊕ β → Matrix l m ℂ) (K : γ → Matrix m l ℂ) :
    entFid (fun x : α × γ => N (Sum.inl x.1) * K x.2)
      ≤ entFid (fun x : (α ⊕ β) × γ => N x.1 * K x.2) := by
  unfold entFid
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_sum_type]
  have : 0 ≤ ∑ b : β, ∑ c : γ, ‖(N (Sum.inr b) * K c).trace‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  simp only [Fintype.sum_prod_type]
  linarith

namespace StabIso

variable (C : StabIso k r e)

/-- **`F_e = 1/|S|` exato para a recuperação de Petz completada a canal TP.** -/
theorem entFid_tpPetz {S : Matrix (Fin r → ZMod 2) (Fin r → ZMod 2) ℂ}
    (hS : IsPinvSqrt (krausMap (kraus C.V)
      ((1 : Matrix (Fin k → ZMod 2) (Fin k → ZMod 2) ℂ) * 1)) S) :
    entFid (fun x : ((Fin e → ZMod 2) ⊕ (Fin r → ZMod 2)) × (Fin e → ZMod 2) =>
        tpPetz (kraus C.V) 1 S 0 x.1 * kraus C.V x.2) = 1 / (Nat.card C.Ssub : ℝ) := by
  have hTP := tpPetz_tp (kraus C.V) (1 : Matrix (Fin k → ZMod 2) (Fin k → ZMod 2) ℂ) S 0
    (by simp) hS
  apply le_antisymm
  · exact C.entFid_le_inv_card (tpPetz (kraus C.V) 1 S 0) hTP
  · rw [← C.entFid_petz_stabIso hS]
    have h := entFid_le_of_sum (α := Fin e → ZMod 2) (β := Fin r → ZMod 2)
      (γ := Fin e → ZMod 2) (tpPetz (kraus C.V) 1 S 0) (kraus C.V)
    simpa only [tpPetz, Sum.elim_inl] using h

#print axioms entFid_tpPetz

end StabIso

end Horizon
