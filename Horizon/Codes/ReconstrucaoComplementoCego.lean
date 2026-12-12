module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Data.Matrix.Basis
public import Mathlib.Basic.Complex.Basic

@[expose] public section

/-!
# Teorema 1, direção (3) ⇒ (2): reconstrução de operadores ⇒ complemento cego

`THEOREM` (PLANO_DE_PESQUISA.md, seção 6, marco M3).

Setup: `V : ℂ^l → ℂ^r ⊗ ℂ^e` (matriz `(r × e) × l`), `R` é o sistema acessível e
`E` o complemento. Em Lean: `V : Matrix (r × e) l ℂ`.

* (3) **Reconstrução de operadores:** para todo `O : Matrix l l ℂ` existe
  `R : Matrix r r ℂ` com `(R ⊗ 1) V = V O` **e** `(R† ⊗ 1) V = V O†`.
  A segunda igualdade é essencial: sem ela o enunciado é FALSO, mesmo com `V`
  isometria (contraexemplo da revisão: `dim L = 2`, `R = ℂ⁴`, `E = ℂ²`,
  `V|0⟩ = (|0⟩e₀ + |2⟩e₁)/√2`, `V|1⟩ = √0,9 |1⟩e₀ + √0,1 |3⟩e₁`; os suportes em `R`
  são ortogonais, todo `O` tem um `R`, mas o estado de `E` depende do input).
  É a condição padrão de Harlow (2017): `O_R V = V O_L` e `O_R† V = V O_L†`.
* (2) **Complemento cego, em forma de Knill–Laflamme:** para todo `Y` em `E`,
  `V† (1 ⊗ Y) V = c(Y) • 1`. Com `V` isometria, isto é equivalente à
  versão com canais (`N^c(ρ) = Tr(ρ) ω_E`), pela identidade
  `Tr(Y N^c(ρ)) = Tr(ρ V†(1 ⊗ Y)V)` (com `Y = 1` obtém-se `V†V = c • 1`, e a
  isometria fixa `c = 1`, logo `Tr ω_E = 1`). Essa equivalência está formalizada em `Horizon/Quantum/Channels.lean`
  (`exists_blind_iff_knillLaflamme`, `blind_state`).

Ideia da prova: `X := V†(1 ⊗ Y)V` comuta com todo `O`, pois
`X O = V†(1⊗Y)(R⊗1)V = V†(R⊗1)(1⊗Y)V = O V†(1⊗Y)V = O X`. Quem comuta com
toda matriz é escalar.

Nota: a hipótese `V†V = 1` (isometria) não é usada nesta direção; ela será
necessária nas outras direções e na equivalência com canais.
-/

open Matrix Kronecker

namespace Horizon

theorem blindComplement_of_reconstruction
    {l r e : Type*} [Fintype l] [Fintype r] [Fintype e]
    [DecidableEq l] [DecidableEq r] [DecidableEq e]
    (V : Matrix (r × e) l ℂ)
    (h : ∀ O : Matrix l l ℂ, ∃ R : Matrix r r ℂ,
      (R ⊗ₖ (1 : Matrix e e ℂ)) * V = V * O ∧
      (Rᴴ ⊗ₖ (1 : Matrix e e ℂ)) * V = V * Oᴴ)
    (Y : Matrix e e ℂ) :
    ∃ c : ℂ, Vᴴ * ((1 : Matrix r r ℂ) ⊗ₖ Y) * V = c • (1 : Matrix l l ℂ) := by
  -- X := V† (1 ⊗ Y) V comuta com todo O
  have comm : ∀ O : Matrix l l ℂ, Commute (Vᴴ * ((1 : Matrix r r ℂ) ⊗ₖ Y) * V) O := by
    intro O
    obtain ⟨R, h1, h2⟩ := h O
    -- adjunta de h2: V† (R ⊗ 1) = O V†
    have h3 : Vᴴ * (R ⊗ₖ (1 : Matrix e e ℂ)) = O * Vᴴ := by
      have := congrArg Matrix.conjTranspose h2
      simpa [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker] using this
    -- (1 ⊗ Y) e (R ⊗ 1) comutam
    have h4 : ((1 : Matrix r r ℂ) ⊗ₖ Y) * (R ⊗ₖ (1 : Matrix e e ℂ))
        = (R ⊗ₖ (1 : Matrix e e ℂ)) * ((1 : Matrix r r ℂ) ⊗ₖ Y) := by
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
      simp
    show Vᴴ * ((1 : Matrix r r ℂ) ⊗ₖ Y) * V * O = O * (Vᴴ * ((1 : Matrix r r ℂ) ⊗ₖ Y) * V)
    calc Vᴴ * ((1 : Matrix r r ℂ) ⊗ₖ Y) * V * O
        = Vᴴ * ((1 : Matrix r r ℂ) ⊗ₖ Y) * (V * O) := by rw [Matrix.mul_assoc _ V O]
      _ = Vᴴ * ((1 : Matrix r r ℂ) ⊗ₖ Y) * ((R ⊗ₖ (1 : Matrix e e ℂ)) * V) := by rw [h1]
      _ = Vᴴ * (((1 : Matrix r r ℂ) ⊗ₖ Y) * (R ⊗ₖ (1 : Matrix e e ℂ))) * V := by
          simp only [Matrix.mul_assoc]
      _ = Vᴴ * ((R ⊗ₖ (1 : Matrix e e ℂ)) * ((1 : Matrix r r ℂ) ⊗ₖ Y)) * V := by rw [h4]
      _ = (Vᴴ * (R ⊗ₖ (1 : Matrix e e ℂ))) * ((1 : Matrix r r ℂ) ⊗ₖ Y) * V := by
          simp only [Matrix.mul_assoc]
      _ = O * Vᴴ * ((1 : Matrix r r ℂ) ⊗ₖ Y) * V := by rw [h3]
      _ = O * (Vᴴ * ((1 : Matrix r r ℂ) ⊗ₖ Y) * V) := by simp only [Matrix.mul_assoc]
  -- comutar com toda matriz ⇒ escalar
  obtain ⟨c, hc⟩ := Matrix.mem_range_scalar_of_commute_single
    (fun i j _ => (comm (Matrix.single i j 1)).symm)
  refine ⟨c, ?_⟩
  rw [← hc]
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

end Horizon

#print axioms Horizon.blindComplement_of_reconstruction
