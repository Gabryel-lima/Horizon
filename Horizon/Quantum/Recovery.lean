module

public import Horizon.Quantum.Channels
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.PosDef

@[expose] public section

/-!
# Recuperação exata a partir do complemento cego (marco M3/M4)

`THEOREM` (ver `docs/MATEMATICA.md`, seção 6).

Se `V : ℂ^l → ℂ^r ⊗ ℂ^e` é isometria e o complemento é cego (`𝒩ᶜ(ρ) = Tr(ρ) ω`), então
existe um canal `ℛ(X) = ∑_i M_i X M_i†` (CP, preserva traço) com `ℛ(𝒩(ρ)) = ρ`.

Construção (Knill–Laflamme ⇒ recuperação):

1. `K_a` = operadores de Kraus de `𝒩`; blindness ⇒ `K_p† K_q = ω_{qp} • 1` (`kraus_gram_of_blind`; só esta direção é usada);
2. diagonaliza-se `ωᵀ = U diag(λ) U†` e roda-se a família: `F_s = ∑_p U_{ps} K_p`,
   com `F_s† F_t = δ_{st} λ_s • 1` e `∑_s F_s ρ F_s† = 𝒩(ρ)`;
3. `M_s = F_s† / √λ_s` (se `λ_s > 0`) recupera `ρ` (pois `∑ λ_s = Tr ω = 1`);
4. o resto do espaço `r` é completado com `M_j' = |l₀⟩⟨j| Q`, `Q = 1 - P`, `P` o projetor
   sobre o suporte, o que torna `ℛ` trace-preserving.
-/

open Matrix Kronecker
open scoped ComplexOrder

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Horizon

variable {l r e : Type*} [Fintype l] [Fintype r] [Fintype e]
  [DecidableEq l] [DecidableEq r] [DecidableEq e]

/-- Operador de Kraus `K_a : ℂ^l → ℂ^r` do canal `𝒩`: `(K_a)_{i m} = V_{(i,a), m}`. -/
def kraus (V : Matrix (r × e) l ℂ) (a : e) : Matrix r l ℂ := Matrix.of fun i m => V (i, a) m

lemma chan_eq_sum_kraus (V : Matrix (r × e) l ℂ) (ρ : Matrix l l ℂ) :
    chan V ρ = ∑ a, kraus V a * ρ * (kraus V a)ᴴ := by
  ext i j
  simp [chan, kraus, traceE, Matrix.mul_apply, Matrix.sum_apply, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type]

lemma kraus_gram (V : Matrix (r × e) l ℂ) (p q : e) :
    (kraus V p)ᴴ * kraus V q
      = Vᴴ * ((1 : Matrix r r ℂ) ⊗ₖ Matrix.single p q (1 : ℂ)) * V := by
  ext m n
  simp [kraus, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Matrix.single_apply, Fintype.sum_prod_type, Finset.sum_mul, ite_and,
    Finset.sum_ite_eq, Finset.sum_ite_eq']

/-- Se `ω` é cego, os operadores de Kraus têm Gram escalar: `K_p† K_q = ω_{qp} • 1`. -/
lemma kraus_gram_of_blind {V : Matrix (r × e) l ℂ} {ω : Matrix e e ℂ}
    (h : IsBlind V ω) (p q : e) :
    (kraus V p)ᴴ * kraus V q = ω q p • (1 : Matrix l l ℂ) := by
  rw [kraus_gram, dual_complement_eq_of_blind h]
  simp [Matrix.trace_single_mul]

/-- Teorema espectral para matrizes semidefinidas positivas (forma conveniente). -/
lemma exists_spectral (A : Matrix e e ℂ) (hA : A.PosSemidef) :
    ∃ (U : Matrix e e ℂ) (lam : e → ℝ), U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧ (∀ s, 0 ≤ lam s) ∧
      A = U * Matrix.diagonal (fun s => (lam s : ℂ)) * Uᴴ := by
  refine ⟨(hA.1.eigenvectorUnitary : Matrix e e ℂ), hA.1.eigenvalues, ?_, ?_,
    hA.eigenvalues_nonneg, ?_⟩
  · simpa [Matrix.star_eq_conjTranspose] using
      (Unitary.coe_mul_star_self (hA.1.eigenvectorUnitary))
  · simpa [Matrix.star_eq_conjTranspose] using
      (Unitary.coe_star_mul_self (hA.1.eigenvectorUnitary))
  · conv_lhs => rw [hA.1.spectral_theorem]
    simp [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]

/-- Família de Kraus rodada por `U`: `F_s = ∑_p U_{ps} • K_p`. -/
def rot (K : e → Matrix r l ℂ) (U : Matrix e e ℂ) (s : e) : Matrix r l ℂ :=
  ∑ p, U p s • K p

lemma rot_gram {K : e → Matrix r l ℂ} {ω : Matrix e e ℂ}
    (hG : ∀ p q, (K p)ᴴ * K q = ω q p • (1 : Matrix l l ℂ)) (U : Matrix e e ℂ) (s t : e) :
    (rot K U s)ᴴ * rot K U t = (Uᴴ * ωᵀ * U) s t • (1 : Matrix l l ℂ) := by
  unfold rot
  rw [Matrix.conjTranspose_sum, Matrix.sum_mul]
  simp_rw [Matrix.conjTranspose_smul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, hG, smul_smul, ← Finset.sum_smul]
  congr 1
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
  simp
  ring

lemma rot_sum {K : e → Matrix r l ℂ} {U : Matrix e e ℂ} (hU : U * Uᴴ = 1) (ρ : Matrix l l ℂ) :
    ∑ s, rot K U s * ρ * (rot K U s)ᴴ = ∑ p, K p * ρ * (K p)ᴴ := by
  unfold rot
  have e1 : ∀ s, (∑ p, U p s • K p) * ρ * (∑ q, U q s • K q)ᴴ
      = ∑ p, ∑ q, (U p s * star (U q s)) • (K p * ρ * (K q)ᴴ) := by
    intro s
    rw [Matrix.conjTranspose_sum, Matrix.sum_mul, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Matrix.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Matrix.conjTranspose_smul]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.conjTranspose_apply]
    simp [mul_comm]
  simp_rw [e1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]
  have hpq : ∀ q, ∑ s, U p s * star (U q s) = if p = q then 1 else 0 := by
    intro q
    have := congrFun (congrFun hU p) q
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using this
  simp_rw [← Finset.sum_smul, hpq]
  simp

section Construction

variable {F : e → Matrix r l ℂ} {lam : e → ℝ}

/-- Coeficiente `c_s = 1/√λ_s` se `λ_s > 0`, e `0` caso contrário. -/
noncomputable def coef (lam : e → ℝ) (s : e) : ℂ :=
  if 0 < lam s then ((Real.sqrt (lam s) : ℝ) : ℂ)⁻¹ else 0

/-- Operador de recuperação "de suporte": `M_s = c_s • F_s†`. -/
noncomputable def recM (F : e → Matrix r l ℂ) (lam : e → ℝ) (s : e) : Matrix l r ℂ :=
  coef lam s • (F s)ᴴ

lemma coef_mul_lam (hlam : ∀ s, 0 ≤ lam s) (s : e) :
    coef lam s * (lam s : ℂ) = ((Real.sqrt (lam s) : ℝ) : ℂ) := by
  unfold coef
  by_cases h : 0 < lam s
  · simp only [h, ite_true]
    have hs : (Real.sqrt (lam s) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr h).ne'
    have : (lam s : ℝ) = Real.sqrt (lam s) * Real.sqrt (lam s) :=
      (Real.mul_self_sqrt (hlam s)).symm
    have hc : (lam s : ℂ) = ((Real.sqrt (lam s) : ℝ) : ℂ) * ((Real.sqrt (lam s) : ℝ) : ℂ) := by
      exact_mod_cast this
    rw [hc]
    field_simp
  · have : lam s = 0 := le_antisymm (not_lt.mp h) (hlam s)
    simp [h, this]

lemma coef_star (s : e) : star (coef lam s) = coef lam s := by
  unfold coef
  split_ifs <;> simp

lemma recM_mul (hlam : ∀ s, 0 ≤ lam s)
    (hF : ∀ s t, (F s)ᴴ * F t = (if s = t then (lam s : ℂ) else 0) • (1 : Matrix l l ℂ))
    (s t : e) :
    recM F lam s * F t = (if s = t then ((Real.sqrt (lam s) : ℝ) : ℂ) else 0) • (1 : Matrix l l ℂ) := by
  unfold recM
  rw [Matrix.smul_mul, hF, smul_smul]
  by_cases h : s = t
  · subst h; simp [coef_mul_lam hlam]
  · simp [h]

/-- Se `λ_s = 0` então `F_s = 0`. -/
lemma F_eq_zero_of_lam_zero
    (hF : ∀ s t, (F s)ᴴ * F t = (if s = t then (lam s : ℂ) else 0) • (1 : Matrix l l ℂ))
    {s : e} (h : lam s = 0) : F s = 0 := by
  simpa [h] using hF s s

/-- Projetor sobre o suporte: `P = ∑_s M_s† M_s`. -/
noncomputable def supp (F : e → Matrix r l ℂ) (lam : e → ℝ) : Matrix r r ℂ :=
  ∑ s, (recM F lam s)ᴴ * recM F lam s

lemma supp_mul_F (hlam : ∀ s, 0 ≤ lam s)
    (hF : ∀ s t, (F s)ᴴ * F t = (if s = t then (lam s : ℂ) else 0) • (1 : Matrix l l ℂ))
    (t : e) : supp F lam * F t = F t := by
  unfold supp
  rw [Matrix.sum_mul]
  have h1 : ∀ s, (recM F lam s)ᴴ * recM F lam s * F t
      = (recM F lam s)ᴴ * ((if s = t then ((Real.sqrt (lam s) : ℝ) : ℂ) else 0) •
          (1 : Matrix l l ℂ)) := by
    intro s; rw [Matrix.mul_assoc, recM_mul hlam hF]
  simp_rw [h1]
  rw [Finset.sum_eq_single t]
  · by_cases ht : lam t = 0
    · rw [F_eq_zero_of_lam_zero hF ht]; simp [ht]
    · have hpos : 0 < lam t := lt_of_le_of_ne (hlam t) (Ne.symm ht)
      unfold recM
      rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_conjTranspose, coef_star]
      simp only [ite_true, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, smul_smul]
      have : coef lam t * ((Real.sqrt (lam t) : ℝ) : ℂ) = 1 := by
        unfold coef
        simp only [hpos, ite_true]
        have hs : ((Real.sqrt (lam t) : ℝ) : ℂ) ≠ 0 := by
          exact_mod_cast (Real.sqrt_pos.mpr hpos).ne'
        field_simp
      rw [mul_comm, this, one_smul]
  · intro s _ hst; simp [hst]
  · intro h; exact absurd (Finset.mem_univ t) h

lemma supp_herm : (supp F lam)ᴴ = supp F lam := by
  unfold supp
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp [Matrix.conjTranspose_mul]

lemma supp_mul_recMH (hlam : ∀ s, 0 ≤ lam s)
    (hF : ∀ s t, (F s)ᴴ * F t = (if s = t then (lam s : ℂ) else 0) • (1 : Matrix l l ℂ))
    (s : e) : supp F lam * (recM F lam s)ᴴ = (recM F lam s)ᴴ := by
  unfold recM
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_conjTranspose, Matrix.mul_smul,
    supp_mul_F hlam hF]

lemma supp_idem (hlam : ∀ s, 0 ≤ lam s)
    (hF : ∀ s t, (F s)ᴴ * F t = (if s = t then (lam s : ℂ) else 0) • (1 : Matrix l l ℂ)) :
    supp F lam * supp F lam = supp F lam := by
  calc supp F lam * supp F lam
      = supp F lam * ∑ s, (recM F lam s)ᴴ * recM F lam s := rfl
    _ = ∑ s, supp F lam * ((recM F lam s)ᴴ * recM F lam s) := Matrix.mul_sum _ _ _
    _ = ∑ s, (recM F lam s)ᴴ * recM F lam s :=
        Finset.sum_congr rfl fun s _ => by rw [← Matrix.mul_assoc, supp_mul_recMH hlam hF]
    _ = supp F lam := rfl

lemma sum_single_diag : ∑ j : r, Matrix.single j j (1 : ℂ) = (1 : Matrix r r ℂ) := by
  ext a b
  simp only [Matrix.sum_apply, Matrix.single_apply, Matrix.one_apply]
  by_cases hab : a = b
  · subst hab; simp [and_self, Finset.sum_ite_eq']
  · simp [hab]

/-- Parte de suporte da recuperação: `∑_s M_s 𝒩(ρ) M_s† = ρ`. -/
lemma recover_support (hlam : ∀ s, 0 ≤ lam s) (hsum : ∑ s, lam s = 1)
    (hF : ∀ s t, (F s)ᴴ * F t = (if s = t then (lam s : ℂ) else 0) • (1 : Matrix l l ℂ))
    (ρ : Matrix l l ℂ) :
    ∑ s, recM F lam s * (∑ t, F t * ρ * (F t)ᴴ) * (recM F lam s)ᴴ = ρ := by
  have hterm : ∀ s, recM F lam s * (∑ t, F t * ρ * (F t)ᴴ) * (recM F lam s)ᴴ
      = (lam s : ℂ) • ρ := by
    intro s
    have h1 : recM F lam s * (∑ t, F t * ρ * (F t)ᴴ) * (recM F lam s)ᴴ
        = ∑ t, (recM F lam s * F t) * ρ * (recM F lam s * F t)ᴴ := by
      rw [Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun t _ => ?_
      simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [h1]
    simp_rw [recM_mul hlam hF]
    rw [Finset.sum_eq_single s]
    · simp only [ite_true, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul,
        Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul]
      have hs : star ((Real.sqrt (lam s) : ℝ) : ℂ) * ((Real.sqrt (lam s) : ℝ) : ℂ) = lam s := by
        rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
          Real.mul_self_sqrt (hlam s)]
      rw [hs]
    · intro t _ hts; simp [Ne.symm hts]
    · intro h; exact absurd (Finset.mem_univ s) h
  simp_rw [hterm]
  rw [← Finset.sum_smul]
  have : ∑ s, (lam s : ℂ) = 1 := by exact_mod_cast hsum
  rw [this, one_smul]

end Construction

section Assemble

variable {F : e → Matrix r l ℂ} {lam : e → ℝ}

/-- Recuperação exata a partir de uma família `F` com Gram diagonal `diag(λ)`, `∑ λ = 1`. -/
theorem exists_recovery_of_gram [Nonempty l] (hlam : ∀ s, 0 ≤ lam s) (hsum : ∑ s, lam s = 1)
    (hF : ∀ s t, (F s)ᴴ * F t = (if s = t then (lam s : ℂ) else 0) • (1 : Matrix l l ℂ)) :
    ∃ M : e ⊕ r → Matrix l r ℂ,
      (∑ i, (M i)ᴴ * M i = 1) ∧
      ∀ ρ : Matrix l l ℂ, ∑ i, M i * (∑ t, F t * ρ * (F t)ᴴ) * (M i)ᴴ = ρ := by
  obtain ⟨l0⟩ := ‹Nonempty l›
  set P : Matrix r r ℂ := supp F lam with hP
  set Q : Matrix r r ℂ := 1 - P with hQ
  have hQF : ∀ t, Q * F t = 0 := by
    intro t
    rw [hQ, Matrix.sub_mul, Matrix.one_mul, hP, supp_mul_F hlam hF, sub_self]
  have hQh : Qᴴ = Q := by
    rw [hQ, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hP, supp_herm]
  have hPP : P * P = P := supp_idem hlam hF
  have hQQ : Q * Q = Q := by
    have : Q * Q = 1 - P - P + P * P := by
      rw [hQ]; simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
      abel
    rw [this, hPP, hQ]; abel
  let M₂ : r → Matrix l r ℂ := fun j => Matrix.single l0 j (1 : ℂ) * Q
  refine ⟨Sum.elim (recM F lam) M₂, ?_, ?_⟩
  · rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    have h2 : ∑ j, (M₂ j)ᴴ * M₂ j = Q := by
      have : ∀ j, (M₂ j)ᴴ * M₂ j = Q * Matrix.single j j (1 : ℂ) * Q := by
        intro j
        simp only [M₂, Matrix.conjTranspose_mul, hQh, Matrix.conjTranspose_single, star_one]
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.single j l0 (1 : ℂ)), Matrix.single_mul_single_same]
        simp [Matrix.mul_assoc]
      simp_rw [this]
      rw [← Matrix.sum_mul, ← Matrix.mul_sum, sum_single_diag, Matrix.mul_one, hQQ]
    rw [h2]
    show P + (1 - P) = 1
    abel
  · intro ρ
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    have h2 : ∀ j, M₂ j * (∑ t, F t * ρ * (F t)ᴴ) * (M₂ j)ᴴ = 0 := by
      intro j
      have : Q * (∑ t, F t * ρ * (F t)ᴴ) = 0 := by
        rw [Matrix.mul_sum]
        refine Finset.sum_eq_zero fun t _ => ?_
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hQF, Matrix.zero_mul, Matrix.zero_mul]
      show Matrix.single l0 j (1 : ℂ) * Q * (∑ t, F t * ρ * (F t)ᴴ)
        * (Matrix.single l0 j (1 : ℂ) * Q)ᴴ = 0
      rw [Matrix.mul_assoc (Matrix.single l0 j (1 : ℂ)) Q, this, Matrix.mul_zero, Matrix.zero_mul]
    simp_rw [h2]
    rw [recover_support hlam hsum hF, Finset.sum_const_zero, add_zero]

/-- **Teorema 1, (2) ⇒ (1)** (forma de Kraus): complemento cego + isometria ⇒ existe
canal de recuperação exata `ℛ(X) = ∑_i M_i X M_i†` (completamente positivo e que preserva traço)
com `ℛ(𝒩(ρ)) = ρ` para todo `ρ`. -/
theorem exact_recovery_of_blind [Nonempty l] {V : Matrix (r × e) l ℂ} {ω : Matrix e e ℂ}
    (hV : Vᴴ * V = 1) (h : IsBlind V ω) :
    ∃ M : e ⊕ r → Matrix l r ℂ,
      (∑ i, (M i)ᴴ * M i = 1) ∧ ∀ ρ : Matrix l l ℂ, ∑ i, M i * chan V ρ * (M i)ᴴ = ρ := by
  obtain ⟨hpsd, htr⟩ := blind_state hV h
  obtain ⟨U, lam, hU1, hU2, hlam, hspec⟩ := exists_spectral ωᵀ hpsd.transpose
  have hG : ∀ p q, (kraus V p)ᴴ * kraus V q = ω q p • (1 : Matrix l l ℂ) :=
    kraus_gram_of_blind h
  -- Gram da família rodada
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
  have hsum : ∑ s, lam s = 1 := by
    have h1 : (ωᵀ).trace = 1 := by rw [Matrix.trace_transpose]; exact htr
    have h2 : (ωᵀ).trace = ∑ s, (lam s : ℂ) := by
      conv_lhs => rw [hspec]
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU2, Matrix.one_mul]
      simp [Matrix.trace_diagonal]
    rw [h1] at h2
    exact_mod_cast h2.symm
  obtain ⟨M, hM1, hM2⟩ := exists_recovery_of_gram hlam hsum hF
  refine ⟨M, hM1, fun ρ => ?_⟩
  rw [chan_eq_sum_kraus, ← rot_sum (K := kraus V) hU1 ρ]
  exact hM2 ρ

end Assemble

end Horizon

namespace Horizon

variable {l r e : Type*} [Fintype l] [Fintype r] [Fintype e]
  [DecidableEq l] [DecidableEq r] [DecidableEq e]

/-- **Teorema 1, (3) ⇒ (1)**: reconstrução de operadores + isometria ⇒ recuperação exata. -/
theorem exact_recovery_of_reconstruction [Nonempty l] {V : Matrix (r × e) l ℂ}
    (hV : Vᴴ * V = 1)
    (h : ∀ O : Matrix l l ℂ, ∃ R : Matrix r r ℂ,
      (R ⊗ₖ (1 : Matrix e e ℂ)) * V = V * O ∧
      (Rᴴ ⊗ₖ (1 : Matrix e e ℂ)) * V = V * Oᴴ) :
    ∃ M : e ⊕ r → Matrix l r ℂ,
      (∑ i, (M i)ᴴ * M i = 1) ∧ ∀ ρ : Matrix l l ℂ, ∑ i, M i * chan V ρ * (M i)ᴴ = ρ := by
  obtain ⟨ω, hω⟩ := blind_of_reconstruction V h
  exact exact_recovery_of_blind hV hω

end Horizon

#print axioms Horizon.exact_recovery_of_blind
#print axioms Horizon.exact_recovery_of_reconstruction
