module

public import Horizon.Quantum.Recovery

@[expose] public section

/-!
# Pseudo-inversa da raiz quadrada de uma matriz semidefinida positiva (suporte explícito)

Infraestrutura para o mapa de Petz (`Horizon/Recovery/Petz.lean`).

Para `τ ⪰ 0` com decomposição espectral `τ = U diag(λ) U†`, a pseudo-inversa da raiz é
`S = U diag(g(λ)) U†`, com `g(x) = 1/√x` se `x > 0` e `g(x) = 0` caso contrário.
O predicado `IsPinvSqrt τ S` torna essa **hipótese de suporte explícita** (regra 2 do plano):
os teoremas de Petz valem para qualquer `S` que o satisfaça, e `exists_isPinvSqrt` mostra que
existe um para todo `τ ⪰ 0`.

Fatos provados (`Π := S τ S`):
* `S` é hermitiana; `Π` é um projetor hermitiano (o projetor sobre o suporte de `τ`);
* `Π τ = τ` (o suporte de `τ` está dentro da imagem de `Π`);
* se `τ x = μ x` então `S x = g(μ) x` (autovetores).
-/

open Matrix Kronecker
open scoped ComplexOrder

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Horizon

/-- `g(x) = 1/√x` para `x > 0`, `0` caso contrário. -/
noncomputable def pinvFun (x : ℝ) : ℝ := if 0 < x then (Real.sqrt x)⁻¹ else 0

lemma pinvFun_mul_self_mul (x : ℝ) (hx : 0 ≤ x) :
    pinvFun x * x * pinvFun x = if 0 < x then 1 else 0 := by
  unfold pinvFun
  by_cases h : 0 < x
  · simp only [h, ite_true]
    have hs : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr h).ne'
    field_simp
    exact (Real.sq_sqrt hx).symm
  · simp [h]

lemma indicator_mul_self (x : ℝ) (hx : 0 ≤ x) : (if 0 < x then (1 : ℝ) else 0) * x = x := by
  by_cases h : 0 < x
  · simp [h]
  · have : x = 0 := le_antisymm (not_lt.mp h) hx
    simp [h, this]

variable {r : Type*} [Fintype r] [DecidableEq r]

/-- `S` é a pseudo-inversa da raiz quadrada de `τ` (via uma decomposição espectral de `τ`). -/
def IsPinvSqrt (τ S : Matrix r r ℂ) : Prop :=
  ∃ (U : Matrix r r ℂ) (lam : r → ℝ), U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧ (∀ i, 0 ≤ lam i) ∧
    τ = U * Matrix.diagonal (fun i => (lam i : ℂ)) * Uᴴ ∧
    S = U * Matrix.diagonal (fun i => (pinvFun (lam i) : ℂ)) * Uᴴ

lemma exists_isPinvSqrt {τ : Matrix r r ℂ} (hτ : τ.PosSemidef) : ∃ S, IsPinvSqrt τ S := by
  obtain ⟨U, lam, h1, h2, h3, h4⟩ := exists_spectral τ hτ
  exact ⟨_, U, lam, h1, h2, h3, h4, rfl⟩

private lemma conj_diag_mul {U : Matrix r r ℂ} (hU : Uᴴ * U = 1) (a b : r → ℂ) :
    (U * Matrix.diagonal a * Uᴴ) * (U * Matrix.diagonal b * Uᴴ)
      = U * Matrix.diagonal (a * b) * Uᴴ := by
  calc (U * Matrix.diagonal a * Uᴴ) * (U * Matrix.diagonal b * Uᴴ)
      = U * Matrix.diagonal a * (Uᴴ * U) * Matrix.diagonal b * Uᴴ := by
        simp only [Matrix.mul_assoc]
    _ = U * (Matrix.diagonal a * Matrix.diagonal b) * Uᴴ := by
        rw [hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [Matrix.diagonal_mul_diagonal]; rfl

lemma conjTranspose_conj_diag (U : Matrix r r ℂ) (a : r → ℝ) :
    (U * Matrix.diagonal (fun i => (a i : ℂ)) * Uᴴ)ᴴ
      = U * Matrix.diagonal (fun i => (a i : ℂ)) * Uᴴ := by
  have hs : star (fun i => (a i : ℂ)) = fun i => (a i : ℂ) := by ext i; simp
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.diagonal_conjTranspose, hs, Matrix.mul_assoc]

private lemma conj_diag_congr {U : Matrix r r ℂ} {a b : r → ℂ} (h : a = b) :
    U * Matrix.diagonal a * Uᴴ = U * Matrix.diagonal b * Uᴴ := by rw [h]

variable {τ S : Matrix r r ℂ}

lemma IsPinvSqrt.herm (h : IsPinvSqrt τ S) : Sᴴ = S := by
  obtain ⟨U, lam, -, -, -, -, rfl⟩ := h
  exact conjTranspose_conj_diag U (fun i => pinvFun (lam i))

/-- Projetor sobre o suporte: `Π = S τ S = U diag(1_{λ>0}) U†`. -/
lemma IsPinvSqrt.proj_eq (h : IsPinvSqrt τ S) :
    ∃ (U : Matrix r r ℂ) (lam : r → ℝ), Uᴴ * U = 1 ∧ (∀ i, 0 ≤ lam i) ∧
      τ = U * Matrix.diagonal (fun i => (lam i : ℂ)) * Uᴴ ∧
      S * τ * S = U * Matrix.diagonal (fun i => ((if 0 < lam i then (1 : ℝ) else 0 : ℝ) : ℂ)) * Uᴴ := by
  obtain ⟨U, lam, h1, h2, h3, h4, h5⟩ := h
  refine ⟨U, lam, h2, h3, h4, ?_⟩
  rw [h5, h4, conj_diag_mul h2, conj_diag_mul h2]
  refine conj_diag_congr ?_
  funext i
  simp only [Pi.mul_apply]
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, pinvFun_mul_self_mul _ (h3 i)]

lemma IsPinvSqrt.proj_herm (h : IsPinvSqrt τ S) : (S * τ * S)ᴴ = S * τ * S := by
  obtain ⟨U, lam, -, -, -, hP⟩ := h.proj_eq
  rw [hP]
  exact conjTranspose_conj_diag U _

lemma IsPinvSqrt.proj_idem (h : IsPinvSqrt τ S) : (S * τ * S) * (S * τ * S) = S * τ * S := by
  obtain ⟨U, lam, hU, -, -, hP⟩ := h.proj_eq
  rw [hP, conj_diag_mul hU]
  refine conj_diag_congr ?_
  funext i
  simp only [Pi.mul_apply]
  rw [← Complex.ofReal_mul]
  by_cases hi : 0 < lam i <;> simp [hi]

lemma IsPinvSqrt.proj_mul (h : IsPinvSqrt τ S) : (S * τ * S) * τ = τ := by
  obtain ⟨U, lam, hU, h3, h4, hP⟩ := h.proj_eq
  rw [hP, h4, conj_diag_mul hU]
  refine conj_diag_congr ?_
  funext i
  simp only [Pi.mul_apply]
  rw [← Complex.ofReal_mul, indicator_mul_self _ (h3 i)]

/-- Autovetores: `τ x = μ x ⇒ S x = g(μ) x`. -/
lemma IsPinvSqrt.mul_eigen {m : Type*} [Fintype m] (h : IsPinvSqrt τ S) {μ : ℝ}
    (x : Matrix r m ℂ) (hx : τ * x = (μ : ℂ) • x) : S * x = (pinvFun μ : ℂ) • x := by
  obtain ⟨U, lam, h1, h2, h3, h4, h5⟩ := h
  -- trabalhar em coordenadas: y = Uᴴ x, diag(lam) y = μ y
  set y := Uᴴ * x with hy
  have hxy : x = U * y := by rw [hy, ← Matrix.mul_assoc, h1, Matrix.one_mul]
  have hd : Matrix.diagonal (fun i => (lam i : ℂ)) * y = (μ : ℂ) • y := by
    have : Uᴴ * (τ * x) = Uᴴ * ((μ : ℂ) • x) := by rw [hx]
    rw [h4] at this
    simp only [Matrix.mul_assoc, Matrix.mul_smul] at this
    rw [← Matrix.mul_assoc Uᴴ U, h2, Matrix.one_mul] at this
    rw [hy]
    simpa [← Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_smul] using this
  have hcomp : ∀ i j, ((lam i : ℂ) - μ) * y i j = 0 := by
    intro i j
    have := congrFun (congrFun hd i) j
    simp only [Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul] at this
    linear_combination this
  have hg : ∀ i j, (pinvFun (lam i) : ℂ) * y i j = (pinvFun μ : ℂ) * y i j := by
    intro i j
    by_cases hij : y i j = 0
    · simp [hij]
    · have : (lam i : ℂ) = μ := by
        have := (mul_eq_zero.mp (hcomp i j)).resolve_right hij
        exact sub_eq_zero.mp this
      have : lam i = μ := by exact_mod_cast this
      rw [this]
  have : Matrix.diagonal (fun i => (pinvFun (lam i) : ℂ)) * y = (pinvFun μ : ℂ) • y := by
    ext i j; simp [Matrix.diagonal_mul, hg i j]
  rw [h5, hxy]
  calc U * Matrix.diagonal (fun i => (pinvFun (lam i) : ℂ)) * Uᴴ * (U * y)
      = U * (Matrix.diagonal (fun i => (pinvFun (lam i) : ℂ)) * y) := by
        simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Uᴴ U, h2, Matrix.one_mul]
    _ = _ := by rw [this, Matrix.mul_smul]

end Horizon
