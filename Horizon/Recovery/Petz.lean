module

public import Horizon.Recovery.PinvSqrt
public import Horizon.Quantum.RecoveryConverse
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Order

@[expose] public section

/-!
# Mapa de Petz (P1–P3)

Dado um canal em forma de Kraus `𝒩(ρ) = ∑ₐ Kₐ ρ Kₐ†` (`∑ Kₐ†Kₐ = 1`), um estado de referência
`σ = s·s` (`s` hermitiana) e `S` a pseudo-inversa da raiz de `τ = 𝒩(σ)` (`IsPinvSqrt τ S`),
os operadores de Kraus do mapa de Petz são `Mₐ = s Kₐ† S` e `ℛ(X) = ∑ₐ Mₐ X Mₐ†`.

* **P2** `petz_eq`: `ℛ(X) = s · 𝒩†(S X S) · s` (com `𝒩†(Y) = ∑ Kₐ† Y Kₐ`).
* **P3** `petz_tp`: `∑ Mₐ†Mₐ = S τ S` (projetor sobre o suporte de `τ`; vale `1` se `τ` tem posto cheio).
* **P1** `petz_fixes`: `ℛ(𝒩(σ)) = σ` (o mapa de Petz recupera o estado de referência).
-/

open Matrix
open scoped ComplexOrder

set_option linter.unusedSectionVars false

namespace Horizon

variable {l r e : Type*} [Fintype l] [Fintype r] [Fintype e]
  [DecidableEq l] [DecidableEq r] [DecidableEq e]

/-- Canal em forma de Kraus (genérica). -/
def krausMap (K : e → Matrix r l ℂ) (ρ : Matrix l l ℂ) : Matrix r r ℂ :=
  ∑ a, K a * ρ * (K a)ᴴ

/-- Adjunto do canal em forma de Kraus. -/
def krausDual (K : e → Matrix r l ℂ) (Y : Matrix r r ℂ) : Matrix l l ℂ :=
  ∑ a, (K a)ᴴ * Y * K a

/-- Operadores de Kraus do mapa de Petz: `Mₐ = s Kₐ† S`. -/
def petzM (K : e → Matrix r l ℂ) (s : Matrix l l ℂ) (S : Matrix r r ℂ) (a : e) :
    Matrix l r ℂ := s * (K a)ᴴ * S

/-- Mapa de Petz. -/
def petz (K : e → Matrix r l ℂ) (s : Matrix l l ℂ) (S : Matrix r r ℂ) (X : Matrix r r ℂ) :
    Matrix l l ℂ := ∑ a, petzM K s S a * X * (petzM K s S a)ᴴ

variable {K : e → Matrix r l ℂ} {s : Matrix l l ℂ} {S : Matrix r r ℂ}

lemma petzM_conjTranspose (hs : sᴴ = s) (hS : Sᴴ = S) (a : e) :
    (petzM K s S a)ᴴ = S * K a * s := by
  simp [petzM, Matrix.conjTranspose_mul, hs, hS, Matrix.mul_assoc]

/-- **P2.** `ℛ(X) = s · 𝒩†(S X S) · s`. -/
theorem petz_eq (hs : sᴴ = s) (hS : Sᴴ = S) (X : Matrix r r ℂ) :
    petz K s S X = s * krausDual K (S * X * S) * s := by
  unfold petz krausDual
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [petzM_conjTranspose hs hS]
  simp only [petzM, Matrix.mul_assoc]

/-- **P3.** `∑ₐ Mₐ†Mₐ = S τ S`, com `τ = 𝒩(s s)`. -/
theorem petz_tp (hs : sᴴ = s) (hS : Sᴴ = S) :
    ∑ a, (petzM K s S a)ᴴ * petzM K s S a = S * krausMap K (s * s) * S := by
  unfold krausMap
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [petzM_conjTranspose hs hS]
  simp only [petzM, Matrix.mul_assoc]

/-- Se `∑ Y Y† = 0` então cada `Y = 0`. -/
lemma eq_zero_of_sum_mul_conjTranspose_eq_zero (Y : e → Matrix r l ℂ)
    (h : ∑ a, Y a * (Y a)ᴴ = 0) : ∀ a, Y a = 0 := by
  have hd : ∀ i : r, ∑ p : e × l, (Y p.1 i p.2) * (starRingEnd ℂ) (Y p.1 i p.2) = 0 := by
    intro i
    have := congrFun (congrFun h i) i
    simpa [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type] using this
  intro a
  ext i m
  exact eq_zero_of_sum_mul_conj _ (hd i) (a, m)

/-- **P1.** `ℛ(𝒩(σ)) = σ`, para `σ = s s`, `∑ K†K = 1`, `S` pseudo-inversa da raiz de `𝒩(σ)`. -/
theorem petz_fixes (hK : ∑ a, (K a)ᴴ * K a = 1) (hs : sᴴ = s)
    (hS : IsPinvSqrt (krausMap K (s * s)) S) :
    petz K s S (krausMap K (s * s)) = s * s := by
  set τ := krausMap K (s * s) with hτ
  have hSh := hS.herm
  have hPh := hS.proj_herm
  have hPτ := hS.proj_mul
  set P := S * τ * S with hP
  have hτh : τᴴ = τ := by
    obtain ⟨U, lam, -, -, -, h4, -⟩ := hS
    rw [h4]; exact conjTranspose_conj_diag U lam
  -- τ P = τ
  have hτP : τ * P = τ := by
    have := congrArg Matrix.conjTranspose hPτ
    rwa [Matrix.conjTranspose_mul, hPh, hτh] at this
  -- (1 - P) K s = 0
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
  have hPK : ∀ a, P * (K a * s) = K a * s := fun a => by
    have := hY a
    rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at this
    exact this.symm
  rw [petz_eq hs hSh, krausDual]
  calc s * (∑ a, (K a)ᴴ * (S * τ * S) * K a) * s
      = ∑ a, (P * (K a * s))ᴴ * (K a * s) := by
        rw [Matrix.mul_sum, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp [hs, hSh, hτh, hP, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = ∑ a, (K a * s)ᴴ * (K a * s) := by simp_rw [hPK]
    _ = s * s := by
        have : ∀ a, (K a * s)ᴴ * (K a * s) = s * ((K a)ᴴ * K a) * s := by
          intro a; simp [Matrix.conjTranspose_mul, hs, Matrix.mul_assoc]
        simp_rw [this]
        rw [← Matrix.sum_mul, ← Matrix.mul_sum, hK]
        simp

/-! ### P4: o mapa de Petz recupera exatamente quando o complemento é cego -/

/-- Rotação unitária das famílias de Kraus no adjunto: `∑ F_s† Y F_s = ∑ K_p† Y K_p`. -/
lemma rot_dual {U : Matrix e e ℂ} (hU : U * Uᴴ = 1) (Y : Matrix r r ℂ) :
    krausDual (rot K U) Y = krausDual K Y := by
  unfold krausDual rot
  have e1 : ∀ s, (∑ p, U p s • K p)ᴴ * Y * (∑ q, U q s • K q)
      = ∑ p, ∑ q, (star (U p s) * U q s) • ((K p)ᴴ * Y * K q) := by
    intro s
    rw [Matrix.conjTranspose_sum, Matrix.sum_mul, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Matrix.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Matrix.conjTranspose_smul]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [mul_comm]
  simp_rw [e1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]
  have hpq : ∀ q, ∑ s, star (U p s) * U q s = if p = q then 1 else 0 := by
    intro q
    have := congrFun (congrFun hU q) p
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at this
    simpa [eq_comm, mul_comm] using this
  simp_rw [← Finset.sum_smul, hpq]
  simp

lemma real_aux (c l : ℝ) (hc : 0 < c) (hl : 0 < l) :
    c * c * (pinvFun (c * c * l)) ^ 2 = ((Real.sqrt l)⁻¹) ^ 2 := by
  have hx : 0 < c * c * l := by positivity
  unfold pinvFun
  rw [if_pos hx, inv_pow, inv_pow, Real.sq_sqrt hx.le, Real.sq_sqrt hl.le]
  field_simp

/-- **P4 (núcleo).** Se a família rodada `F = rot K U` tem Gram diagonal `diag(λ)` com `∑ λ = 1`
(complemento cego) e `σ = c²·1`, `S` pseudo-inversa da raiz de `𝒩(σ)`, então `ℛ_Petz ∘ 𝒩 = id`. -/
theorem petz_recovers_of_gram {U : Matrix e e ℂ} {lam : e → ℝ}
    (hU1 : U * Uᴴ = 1) (hlam : ∀ s, 0 ≤ lam s) (hsum : ∑ s, lam s = 1)
    (hF : ∀ s t, (rot K U s)ᴴ * rot K U t
      = (if s = t then (lam s : ℂ) else 0) • (1 : Matrix l l ℂ))
    {c : ℝ} (hc : 0 < c)
    (hS : IsPinvSqrt (krausMap K (((c : ℂ) • (1 : Matrix l l ℂ)) * ((c : ℂ) • 1))) S)
    (ρ : Matrix l l ℂ) :
    petz K ((c : ℂ) • 1) S (krausMap K ρ) = ρ := by
  set F := rot K U with hFdef
  have hs : ((c : ℂ) • (1 : Matrix l l ℂ))ᴴ = (c : ℂ) • 1 := by
    simp [Matrix.conjTranspose_smul]
  have hSh := hS.herm
  have hKF : ∀ σ, krausMap K σ = krausMap F σ := fun σ => by
    unfold krausMap; rw [hFdef, rot_sum hU1]
  have hcc : ((c : ℂ) • (1 : Matrix l l ℂ)) * ((c : ℂ) • 1) = ((c * c : ℝ) : ℂ) • 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
    push_cast; rfl
  -- τ F_s = c² λ_s F_s
  have hτF : ∀ s, krausMap K (((c : ℂ) • (1 : Matrix l l ℂ)) * ((c : ℂ) • 1)) * F s
      = ((c * c * lam s : ℝ) : ℂ) • F s := by
    intro s
    rw [hKF, hcc]
    unfold krausMap
    rw [Matrix.sum_mul]
    have : ∀ t, F t * (((c * c : ℝ) : ℂ) • (1 : Matrix l l ℂ)) * (F t)ᴴ * F s
        = ((c * c : ℝ) : ℂ) • (if t = s then (lam s : ℂ) else 0) • F t := by
      intro t
      rw [Matrix.mul_assoc, Matrix.mul_assoc, hF t s]
      by_cases h : t = s
      · subst h; simp only [ite_true, Matrix.mul_smul, Matrix.mul_one]
        exact smul_comm _ _ _
      · simp [h]
    simp_rw [this]
    rw [Finset.sum_eq_single s]
    · rw [if_pos rfl, smul_smul]; push_cast; rfl
    · intro t _ ht; simp [ht]
    · simp
  have hSF : ∀ s, S * F s = ((pinvFun (c * c * lam s) : ℝ) : ℂ) • F s := fun s =>
    hS.mul_eigen (F s) (hτF s)
  have hFS : ∀ s, (F s)ᴴ * S = ((pinvFun (c * c * lam s) : ℝ) : ℂ) • (F s)ᴴ := fun s => by
    have := congrArg Matrix.conjTranspose (hSF s)
    rw [Matrix.conjTranspose_mul, hSh, Matrix.conjTranspose_smul] at this
    simpa using this
  have hterm : ∀ (X : Matrix r r ℂ) s,
      ((c * c : ℝ) : ℂ) • ((F s)ᴴ * (S * X * S) * F s)
        = recM F lam s * X * (recM F lam s)ᴴ := by
    intro X s
    by_cases h0 : lam s = 0
    · have : F s = 0 := F_eq_zero_of_lam_zero hF h0
      simp [recM, this]
    · have hpos : 0 < lam s := lt_of_le_of_ne (hlam s) (Ne.symm h0)
      have e1 : (F s)ᴴ * (S * X * S) * F s
          = (((pinvFun (c * c * lam s)) ^ 2 : ℝ) : ℂ) • ((F s)ᴴ * X * F s) := by
        calc (F s)ᴴ * (S * X * S) * F s = ((F s)ᴴ * S) * X * (S * F s) := by
              simp only [Matrix.mul_assoc]
          _ = _ := by
              rw [hFS, hSF]
              simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
              push_cast; ring_nf
      have e2 : recM F lam s * X * (recM F lam s)ᴴ
          = (coef lam s * coef lam s) • ((F s)ᴴ * X * F s) := by
        unfold recM
        rw [Matrix.conjTranspose_smul, coef_star]
        simp [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
      rw [e1, e2, smul_smul]
      congr 1
      have hcoef : coef lam s = (((Real.sqrt (lam s))⁻¹ : ℝ) : ℂ) := by
        unfold coef; simp [hpos]
      rw [hcoef]
      have h' := congrArg (fun x : ℝ => (x : ℂ)) (real_aux c (lam s) hc hpos)
      push_cast at h' ⊢
      linear_combination h'
  rw [petz_eq hs hSh, ← rot_dual hU1, hKF]
  have hsZ : ∀ Z : Matrix l l ℂ, ((c : ℂ) • (1 : Matrix l l ℂ)) * Z * ((c : ℂ) • 1)
      = ((c * c : ℝ) : ℂ) • Z := by
    intro Z
    rw [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul]
    push_cast; rfl
  rw [hsZ]
  unfold krausDual
  rw [Finset.smul_sum]
  simp_rw [← hFdef, hterm]
  exact recover_support hlam hsum hF ρ

lemma krausMap_posSemidef (K : e → Matrix r l ℂ) {σ : Matrix l l ℂ} (hσ : σ.PosSemidef) :
    (krausMap K σ).PosSemidef := by
  unfold krausMap
  refine Matrix.posSemidef_sum _ fun a _ => ?_
  exact hσ.mul_mul_conjTranspose_same (K a)

/-- Existência da pseudo-inversa da raiz de `𝒩(σ)` para `σ = c²·1`. -/
lemma exists_pinvSqrt_krausMap (K : e → Matrix r l ℂ) (c : ℝ) :
    ∃ S, IsPinvSqrt (krausMap K (((c : ℂ) • (1 : Matrix l l ℂ)) * ((c : ℂ) • 1))) S := by
  refine exists_isPinvSqrt (krausMap_posSemidef K ?_)
  have : ((c : ℂ) • (1 : Matrix l l ℂ)) * ((c : ℂ) • 1) = ((c * c : ℝ) : ℂ) • 1 := by
    rw [Matrix.smul_mul, Matrix.one_mul, smul_smul]
    push_cast; rfl
  rw [this]
  exact (Matrix.PosSemidef.one).smul (by exact_mod_cast mul_self_nonneg c)

/-- **P4.** Complemento cego (+ isometria) ⇒ o mapa de Petz de referência `σ = c²·1` recupera
exatamente: `ℛ_Petz(𝒩(ρ)) = ρ` para todo `ρ`. -/
theorem petz_recovers_of_blind [Nonempty l] {V : Matrix (r × e) l ℂ} {ω : Matrix e e ℂ}
    (hV : Vᴴ * V = 1) (h : IsBlind V ω) {c : ℝ} (hc : 0 < c)
    (hS : IsPinvSqrt (krausMap (kraus V) (((c : ℂ) • (1 : Matrix l l ℂ)) * ((c : ℂ) • 1))) S)
    (ρ : Matrix l l ℂ) :
    petz (kraus V) ((c : ℂ) • 1) S (chan V ρ) = ρ := by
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
  have hsum : ∑ s, lam s = 1 := by
    have h1 : (ωᵀ).trace = 1 := by rw [Matrix.trace_transpose]; exact htr
    have h2 : (ωᵀ).trace = ∑ s, (lam s : ℂ) := by
      conv_lhs => rw [hspec]
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU2, Matrix.one_mul]
      simp [Matrix.trace_diagonal]
    rw [h1] at h2
    exact_mod_cast h2.symm
  have := petz_recovers_of_gram (K := kraus V) hU1 hlam hsum hF hc hS ρ
  rw [chan_eq_sum_kraus V ρ]
  exact this

end Horizon

#print axioms Horizon.petz_fixes
#print axioms Horizon.petz_eq
#print axioms Horizon.petz_tp
#print axioms Horizon.petz_recovers_of_blind
