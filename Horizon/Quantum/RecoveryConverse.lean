module

public import Horizon.Quantum.Recovery

@[expose] public section

/-!
# Teorema 1, (1) ⇒ (2): recuperação exata ⇒ complemento cego (e (1) ⇔ (2))

`THEOREM` (ver `docs/MATEMATICA.md`, seção 6.5).

Se `ℛ(X) = ∑_i M_i X M_i†` é trace-preserving e `ℛ(𝒩(ρ)) = ρ` para todo `ρ`, então
`V†(1 ⊗ Y)V` é escalar para todo `Y` (Knill–Laflamme), logo existe `ω` cego.
**Não** é preciso supor que `V` seja isometria.

Ideia: `A_{(i,a)} = M_i K_a` é uma família de Kraus da identidade,
`∑ A ρ A† = ρ`. Testando em `ρ = |p⟩⟨q|` obtém-se a matriz de Gram dos vetores
`u_{xp} = (A_j(x,p))_j`: `⟨u_{xp}, u_{yq}⟩ = δ_{xp} δ_{yq}`. Logo `u_{xp} = 0` se `x ≠ p`
e `u_{xx} = u_{yy}` (igualdade em Cauchy–Schwarz), isto é, `A_j = α_j • 1`.
Então `K_b† K_a = K_b† (∑ M†M) K_a = ∑_i conj(α_{ib}) α_{ia} • 1`.
-/

open Matrix Kronecker
open scoped ComplexOrder

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Horizon

/-- Soma de `|w_j|²` nula ⇒ todo `w_j = 0`. -/
lemma eq_zero_of_sum_mul_conj {J : Type*} [Fintype J] (w : J → ℂ)
    (h : ∑ j, w j * (starRingEnd ℂ) (w j) = 0) : ∀ j, w j = 0 := by
  have h' : ∑ j, Complex.normSq (w j) = 0 := by
    have : ∑ j, ((Complex.normSq (w j) : ℝ) : ℂ) = 0 := by
      simpa [Complex.mul_conj] using h
    exact_mod_cast this
  intro j
  have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => Complex.normSq_nonneg (w j)).mp h' j
    (Finset.mem_univ j)
  exact Complex.normSq_eq_zero.mp this

variable {l r e : Type*} [Fintype l] [Fintype r] [Fintype e]
  [DecidableEq l] [DecidableEq r] [DecidableEq e]

/-- Uma família de Kraus da identidade é formada por múltiplos da identidade. -/
lemma kraus_of_identity [Nonempty l] {J : Type*} [Fintype J] (A : J → Matrix l l ℂ)
    (h : ∀ ρ : Matrix l l ℂ, ∑ j, A j * ρ * (A j)ᴴ = ρ) :
    ∃ α : J → ℂ, ∀ j, A j = α j • (1 : Matrix l l ℂ) := by
  obtain ⟨i₀⟩ := ‹Nonempty l›
  -- Gram: ∑_j A_j(x,p) conj A_j(y,q) = δ_{xp} δ_{yq}
  have hG : ∀ x p y q, ∑ j, A j x p * (starRingEnd ℂ) (A j y q)
      = if x = p ∧ y = q then 1 else 0 := by
    intro x p y q
    have := congrFun (congrFun (h (Matrix.single p q (1 : ℂ))) x) y
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.single_apply,
      Matrix.conjTranspose_apply] at this
    simp only [ite_and, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at this
    have e : (if x = p ∧ y = q then (1 : ℂ) else 0)
        = if p = x then (if q = y then 1 else 0) else 0 := by
      by_cases hx : x = p <;> by_cases hy : y = q <;> simp [hx, hy, eq_comm]
    rw [e]
    simpa [Complex.star_def] using this
  -- entradas fora da diagonal são nulas
  have hoff : ∀ j x p, x ≠ p → A j x p = 0 := by
    intro j x p hxp
    refine eq_zero_of_sum_mul_conj (fun j => A j x p) ?_ j
    simpa [hxp] using hG x p x p
  -- diagonais coincidem
  have hdiag : ∀ j x y, A j x x = A j y y := by
    intro j x y
    have key : ∑ j, (A j x x - A j y y) * (starRingEnd ℂ) (A j x x - A j y y) = 0 := by
      have e1 := hG x x x x; have e2 := hG x x y y
      have e3 := hG y y x x; have e4 := hG y y y y
      simp only [and_self, ite_true] at e1 e4
      simp only [map_sub, mul_sub, sub_mul, Finset.sum_sub_distrib]
      simp only [and_self, ite_true, e1, e2, e3, e4]
      by_cases hxy : x = y
      · subst hxy; simp
      · simp [hxy]
    exact sub_eq_zero.mp (eq_zero_of_sum_mul_conj _ key j)
  refine ⟨fun j => A j i₀ i₀, fun j => ?_⟩
  ext x y
  by_cases hxy : x = y
  · subst hxy; simp [hdiag j x i₀]
  · simp [hxy, hoff j x y hxy]

private lemma sum3_rev {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] (F : α → β → γ → ℂ) :
    ∑ a, ∑ b, ∑ c, F a b c = ∑ c, ∑ b, ∑ a, F a b c := by
  calc ∑ a, ∑ b, ∑ c, F a b c = ∑ b, ∑ a, ∑ c, F a b c := Finset.sum_comm
    _ = ∑ b, ∑ c, ∑ a, F a b c := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ c, ∑ b, ∑ a, F a b c := Finset.sum_comm

/-- `V†(1 ⊗ Y)V = ∑_{p,q} Y_{pq} • K_p† K_q`. -/
lemma dual_complement_eq_sum_kraus (V : Matrix (r × e) l ℂ) (Y : Matrix e e ℂ) :
    Vᴴ * ((1 : Matrix r r ℂ) ⊗ₖ Y) * V
      = ∑ p, ∑ q, Y p q • ((kraus V p)ᴴ * kraus V q) := by
  ext m n
  simp [kraus, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Matrix.sum_apply, Fintype.sum_prod_type, Finset.sum_mul, ite_and,
    Finset.mul_sum, Finset.sum_ite_eq, Finset.sum_ite_eq']
  rw [sum3_rev (fun i c x => (starRingEnd ℂ) (V (i, x) m) * Y x c * V (i, c) n)]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

/-- Sob recuperação exata, `M_i K_a` é escalar: `M_i K_a = α_{ia} • 1`. -/
lemma recovery_scalar [Nonempty l] {k : Type*} [Fintype k] {V : Matrix (r × e) l ℂ}
    (M : k → Matrix l r ℂ)
    (hrec : ∀ ρ : Matrix l l ℂ, ∑ i, M i * chan V ρ * (M i)ᴴ = ρ) :
    ∀ i a, ∃ α : ℂ, M i * kraus V a = α • (1 : Matrix l l ℂ) := by
  let A : k × e → Matrix l l ℂ := fun j => M j.1 * kraus V j.2
  have hA : ∀ ρ : Matrix l l ℂ, ∑ j, A j * ρ * (A j)ᴴ = ρ := by
    intro ρ
    conv_rhs => rw [← hrec ρ]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [chan_eq_sum_kraus, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [A, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  obtain ⟨α, hα⟩ := kraus_of_identity A hA
  exact fun i a => ⟨α (i, a), hα (i, a)⟩

/-- **Teorema 1, (1) ⇒ (2)** (forma Knill–Laflamme). Não usa que `V` seja isometria. -/
theorem knillLaflamme_of_recovery [Nonempty l] {k : Type*} [Fintype k] {V : Matrix (r × e) l ℂ}
    (M : k → Matrix l r ℂ) (hTP : ∑ i, (M i)ᴴ * M i = 1)
    (hrec : ∀ ρ : Matrix l l ℂ, ∑ i, M i * chan V ρ * (M i)ᴴ = ρ) :
    KnillLaflamme V := by
  let A : k × e → Matrix l l ℂ := fun j => M j.1 * kraus V j.2
  have hA : ∀ ρ : Matrix l l ℂ, ∑ j, A j * ρ * (A j)ᴴ = ρ := by
    intro ρ
    conv_rhs => rw [← hrec ρ]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [chan_eq_sum_kraus, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [A, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  obtain ⟨α, hα⟩ := kraus_of_identity A hA
  have hgram : ∀ p q, (kraus V p)ᴴ * kraus V q
      = (∑ i, (starRingEnd ℂ) (α (i, p)) * α (i, q)) • (1 : Matrix l l ℂ) := by
    intro p q
    calc (kraus V p)ᴴ * kraus V q
        = (kraus V p)ᴴ * (∑ i, (M i)ᴴ * M i) * kraus V q := by rw [hTP, Matrix.mul_one]
      _ = ∑ i, (M i * kraus V p)ᴴ * (M i * kraus V q) := by
          rw [Matrix.mul_sum, Matrix.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = _ := by
          rw [Finset.sum_smul]
          refine Finset.sum_congr rfl fun i _ => ?_
          have h1 := hα (i, p); have h2 := hα (i, q)
          simp only [A] at h1 h2
          rw [h1, h2]
          simp [Matrix.conjTranspose_smul, smul_smul]
          ring
  intro Y
  refine ⟨∑ p, ∑ q, Y p q * ∑ i, (starRingEnd ℂ) (α (i, p)) * α (i, q), ?_⟩
  rw [dual_complement_eq_sum_kraus]
  simp_rw [hgram, smul_smul, ← Finset.sum_smul]

/-- **Teorema 1, (1) ⇒ (2)** (forma de canais). -/
theorem exists_blind_of_recovery [Nonempty l] {k : Type*} [Fintype k] {V : Matrix (r × e) l ℂ}
    (M : k → Matrix l r ℂ) (hTP : ∑ i, (M i)ᴴ * M i = 1)
    (hrec : ∀ ρ : Matrix l l ℂ, ∑ i, M i * chan V ρ * (M i)ᴴ = ρ) :
    ∃ ω : Matrix e e ℂ, IsBlind V ω :=
  exists_blind_of_knillLaflamme (knillLaflamme_of_recovery M hTP hrec)

/-- **Teorema 1, (1) ⇔ (2)**: recuperação exata ⇔ complemento cego (com `V` isometria, `L ≠ ∅`). -/
theorem recovery_iff_blind [Nonempty l] {V : Matrix (r × e) l ℂ} (hV : Vᴴ * V = 1) :
    (∃ M : e ⊕ r → Matrix l r ℂ, (∑ i, (M i)ᴴ * M i = 1) ∧
        ∀ ρ : Matrix l l ℂ, ∑ i, M i * chan V ρ * (M i)ᴴ = ρ) ↔
      ∃ ω : Matrix e e ℂ, IsBlind V ω :=
  ⟨fun ⟨M, hTP, hrec⟩ => exists_blind_of_recovery M hTP hrec,
   fun ⟨_, hω⟩ => exact_recovery_of_blind hV hω⟩

end Horizon

#print axioms Horizon.exists_blind_of_recovery
#print axioms Horizon.recovery_iff_blind
