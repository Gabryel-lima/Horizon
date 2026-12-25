module

public import Horizon.Recovery.Petz

@[expose] public section

/-!
# Petz fixa `P` quando o ambiente "não vê" `P` (passo central de H17, §7.50)

`THEOREM` (ver `docs/MATEMATICA.md`, seção 6.23).

Passo central da prova de H17 (§7.50), em forma de Kraus: `K : e → Matrix r l ℂ` com `Σ Kₐ†Kₐ = 1`
(canal `𝒩`), `s = c·𝟙` (`σ = c²𝟙`), `S` a pseudo-inversa da raiz de `τ = 𝒩(σ)`. Se `P` e `h` são
**unitários** e `h` entrelaça `P`: `Kₐ P = h Kₐ` (isto é, `V P = (h ⊗ 𝟙) V`), então

  `ℛ_Petz(𝒩(P)) = P`      (`petz_recovers_of_unitary_intertwine`).

Deduzidos aqui (não assumidos): `h` comuta com `τ` (de `h 𝒩(𝟙) h† = 𝒩(𝟙)`), com `S`
(`IsPinvSqrt.commute`, por autovetores de `τ`) e `Kₐ` está no suporte de `τ` (`proj_mul_kraus_s`).

**O que NÃO está provado aqui:** que, num código estabilizador, o `h` existe para todo `P ∈ S^⊥`
(Lema L1 da §7.50; provado em `Codes/StabilizerCode`, `exists_intertwine`); isto é só a álgebra posterior a L1.
-/

open Matrix

set_option linter.unusedSectionVars false

namespace Horizon

variable {l r e : Type*} [Fintype l] [Fintype r] [Fintype e]
  [DecidableEq l] [DecidableEq r] [DecidableEq e]
variable {K : e → Matrix r l ℂ} {s : Matrix l l ℂ} {S : Matrix r r ℂ}

/-- Se `h` comuta com `τ`, comuta com sua pseudo-inversa da raiz `S` (via autovetores de `τ`). -/
lemma IsPinvSqrt.commute {τ : Matrix r r ℂ} (hS : IsPinvSqrt τ S) (h : Matrix r r ℂ)
    (hh : h * τ = τ * h) : h * S = S * h := by
  obtain ⟨U, lam, h1, h2, h3, h4, h5⟩ := hS
  have hS' : IsPinvSqrt τ S := ⟨U, lam, h1, h2, h3, h4, h5⟩
  have hτU : τ * U = U * Matrix.diagonal (fun i => (lam i : ℂ)) := by
    rw [h4, Matrix.mul_assoc, Matrix.mul_assoc, h2, Matrix.mul_one]
  have hcol : ∀ i : r, S * (h * (Matrix.of fun a (_ : Unit) => U a i : Matrix r Unit ℂ))
      = h * (S * (Matrix.of fun a (_ : Unit) => U a i : Matrix r Unit ℂ)) := by
    intro i
    set x : Matrix r Unit ℂ := Matrix.of fun a (_ : Unit) => U a i with hx
    have hτx : τ * x = (lam i : ℂ) • x := by
      ext a u
      have := congrFun (congrFun hτU a) i
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, if_true] at this
      simp only [Matrix.mul_apply, hx, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
      rw [this, mul_comm]
    have hτhx : τ * (h * x) = (lam i : ℂ) • (h * x) := by
      rw [← Matrix.mul_assoc, ← hh, Matrix.mul_assoc, hτx, Matrix.mul_smul]
    rw [hS'.mul_eigen _ hτhx, hS'.mul_eigen _ hτx, Matrix.mul_smul]
  have hcolU : ∀ (A : Matrix r r ℂ) (a i : r),
      (A * U) a i = (A * (Matrix.of fun a (_ : Unit) => U a i : Matrix r Unit ℂ)) a () := by
    intro A a i; simp [Matrix.mul_apply]
  have hU : S * h * U = h * S * U := by
    ext a i
    rw [hcolU, hcolU, Matrix.mul_assoc, Matrix.mul_assoc, hcol i]
  calc h * S = h * S * (U * Uᴴ) := by rw [h1, Matrix.mul_one]
    _ = (h * S * U) * Uᴴ := by rw [Matrix.mul_assoc _ U]
    _ = (S * h * U) * Uᴴ := by rw [hU]
    _ = S * h := by rw [Matrix.mul_assoc _ U, h1, Matrix.mul_one]

/-- `𝒩(P) = h · 𝒩(𝟙)` se `Kₐ P = h Kₐ`. -/
lemma krausMap_of_intertwine (P : Matrix l l ℂ) (h : Matrix r r ℂ)
    (hint : ∀ a, K a * P = h * K a) :
    krausMap K P = h * ∑ a, K a * (K a)ᴴ := by
  unfold krausMap
  rw [Matrix.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hint a, Matrix.mul_assoc]

/-- Suporte: `(S τ S) (Kₐ s) = Kₐ s` com `τ = 𝒩(s s)` (mesmo argumento de `petz_fixes`). -/
lemma proj_mul_kraus_s (hs : sᴴ = s) (hS : IsPinvSqrt (krausMap K (s * s)) S) (a : e) :
    (S * krausMap K (s * s) * S) * (K a * s) = K a * s := by
  set τ := krausMap K (s * s) with hτ
  have hPh := hS.proj_herm
  have hPτ := hS.proj_mul
  set P := S * τ * S with hP
  have hτh : τᴴ = τ := by
    obtain ⟨U, lam, -, -, -, h4, -⟩ := hS
    rw [h4]; exact conjTranspose_conj_diag U lam
  have hτP : τ * P = τ := by
    have := congrArg Matrix.conjTranspose hPτ
    rwa [Matrix.conjTranspose_mul, hPh, hτh] at this
  have hY : ∀ a, (1 - P) * (K a * s) = 0 := by
    apply eq_zero_of_sum_mul_conjTranspose_eq_zero (fun a => (1 - P) * (K a * s))
    have e1 : ∑ a, ((1 - P) * (K a * s)) * ((1 - P) * (K a * s))ᴴ
        = (1 - P) * τ * (1 - P)ᴴ := by
      rw [hτ]; unfold krausMap
      rw [Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp [Matrix.conjTranspose_mul, hs, Matrix.mul_assoc]
    rw [e1, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPh]
    have key : (1 - P) * τ * (1 - P) = τ - P * τ - τ * P + P * τ * P := by noncomm_ring
    have : P * τ * P = τ := by rw [hPτ, hτP]
    rw [key, this, hPτ, hτP]; abel
  have := hY a
  rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at this
  exact this.symm

/-- **Petz fixa `P`** (álgebra final de H17). -/
theorem petz_recovers_of_intertwine {c : ℝ} (hc : c ≠ 0) (P : Matrix l l ℂ) (h : Matrix r r ℂ)
    (hK : ∑ a, (K a)ᴴ * K a = 1) (hint : ∀ a, K a * P = h * K a)
    (hs : s = (c : ℂ) • (1 : Matrix l l ℂ))
    (hS : IsPinvSqrt (krausMap K (s * s)) S) (hhS : h * S = S * h)
    (hsupp : ∀ a, (S * krausMap K (s * s) * S) * K a = K a) :
    petz K s S (krausMap K P) = P := by
  have hsh : sᴴ = s := by
    rw [hs, Matrix.conjTranspose_smul]; simp
  have hc' : (c : ℂ) ^ 2 ≠ 0 := pow_ne_zero _ (by exact_mod_cast hc)
  have hss : s * s = ((c : ℂ) ^ 2) • (1 : Matrix l l ℂ) := by
    rw [hs, smul_mul_smul_comm, Matrix.one_mul]; simp [sq]
  set N1 : Matrix r r ℂ := ∑ a, K a * (K a)ᴴ with hN1
  have hτ : krausMap K (s * s) = ((c : ℂ) ^ 2) • N1 := by
    rw [hss]; unfold krausMap
    simp [Matrix.mul_smul, Matrix.smul_mul]
    rw [hN1, Finset.smul_sum]
  rw [petz_eq hsh hS.herm, krausMap_of_intertwine P h hint]
  -- S (h N1) S = h (S N1 S) = (1/c²) h Π
  have h1 : S * (h * N1) * S = (((c : ℂ) ^ 2)⁻¹) • (h * (S * krausMap K (s * s) * S)) := by
    rw [hτ]
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ hc', one_smul]
    rw [show S * (h * N1) * S = (S * h) * N1 * S by simp [Matrix.mul_assoc], ← hhS]
    simp [Matrix.mul_assoc]
  rw [h1]
  have h2 : krausDual K ((((c : ℂ) ^ 2)⁻¹) • (h * (S * krausMap K (s * s) * S)))
      = (((c : ℂ) ^ 2)⁻¹) • P := by
    unfold krausDual
    simp only [Matrix.mul_smul, Matrix.smul_mul, ← Finset.smul_sum]
    congr 1
    calc ∑ a, (K a)ᴴ * (h * (S * krausMap K (s * s) * S)) * K a
        = ∑ a, (K a)ᴴ * h * ((S * krausMap K (s * s) * S) * K a) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          simp only [Matrix.mul_assoc]
      _ = ∑ a, (K a)ᴴ * (K a * P) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [hsupp a, hint a, Matrix.mul_assoc]
      _ = P := by
          have : ∑ a, (K a)ᴴ * (K a * P) = (∑ a, (K a)ᴴ * K a) * P := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun a _ => (Matrix.mul_assoc _ _ _).symm
          rw [this, hK, Matrix.one_mul]
  rw [h2, hs]
  have hc0 : (c : ℂ) ≠ 0 := by exact_mod_cast hc
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul]
  rw [show (c : ℂ) * (((c : ℂ) ^ 2)⁻¹ * (c : ℂ)) = 1 by field_simp, one_smul]

/-- Versão com `h`, `P` **unitários**: comutação de `h` com `τ`, com `S` e o suporte são deduzidos. -/
theorem petz_recovers_of_unitary_intertwine {c : ℝ} (hc : c ≠ 0) (P : Matrix l l ℂ)
    (h : Matrix r r ℂ) (hP : P * Pᴴ = 1) (hh : h * hᴴ = 1)
    (hK : ∑ a, (K a)ᴴ * K a = 1) (hint : ∀ a, K a * P = h * K a)
    (hs : s = (c : ℂ) • (1 : Matrix l l ℂ))
    (hS : IsPinvSqrt (krausMap K (s * s)) S) :
    petz K s S (krausMap K P) = P := by
  have hsh : sᴴ = s := by
    rw [hs, Matrix.conjTranspose_smul]; simp
  have hc0 : (c : ℂ) ≠ 0 := by exact_mod_cast hc
  have hhh : hᴴ * h = 1 := mul_eq_one_comm.mp hh
  have hss : s * s = ((c : ℂ) ^ 2) • (1 : Matrix l l ℂ) := by
    rw [hs, smul_mul_smul_comm, Matrix.one_mul]; simp [sq]
  have hτ : krausMap K (s * s) = ((c : ℂ) ^ 2) • ∑ a, K a * (K a)ᴴ := by
    rw [hss]; unfold krausMap
    simp [Matrix.mul_smul, Matrix.smul_mul]
    rw [Finset.smul_sum]
  -- h N1 h† = N1
  have hN : h * (∑ a, K a * (K a)ᴴ) * hᴴ = ∑ a, K a * (K a)ᴴ := by
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    calc h * (K a * (K a)ᴴ) * hᴴ = (h * K a) * (h * K a)ᴴ := by
          simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = (K a * P) * (K a * P)ᴴ := by rw [hint a]
      _ = K a * (P * Pᴴ) * (K a)ᴴ := by simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = K a * (K a)ᴴ := by rw [hP, Matrix.mul_one]
  have hcomm : h * krausMap K (s * s) = krausMap K (s * s) * h := by
    rw [hτ, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    calc h * ∑ a, K a * (K a)ᴴ = h * (∑ a, K a * (K a)ᴴ) * (hᴴ * h) := by
          rw [hhh, Matrix.mul_one]
      _ = (h * (∑ a, K a * (K a)ᴴ) * hᴴ) * h := by simp only [Matrix.mul_assoc]
      _ = (∑ a, K a * (K a)ᴴ) * h := by rw [hN]
  refine petz_recovers_of_intertwine hc P h hK hint hs hS (hS.commute h hcomm) ?_
  intro a
  have := proj_mul_kraus_s hsh hS a
  have e1 : K a * s = (c : ℂ) • K a := by rw [hs, Matrix.mul_smul, Matrix.mul_one]
  rw [e1, Matrix.mul_smul] at this
  exact smul_right_injective _ hc0 this

end Horizon

#print axioms Horizon.petz_recovers_of_intertwine
#print axioms Horizon.IsPinvSqrt.commute
#print axioms Horizon.petz_recovers_of_unitary_intertwine
