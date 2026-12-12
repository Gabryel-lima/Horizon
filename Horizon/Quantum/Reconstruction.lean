module

public import Horizon.Quantum.RecoveryConverse

@[expose] public section

/-!
# Teorema 1, (2) ⇒ (3): complemento cego ⇒ reconstrução de operadores

`THEOREM` (ver `docs/MATEMATICA.md`, seção 6.6).

Dado `O_L`, o operador de `R` é o **adjunto de Heisenberg do recuperador** aplicado a `O_L`:
`O_R := ∑_i M_i† O_L M_i`, onde `{M_i}` é a família de Kraus de `RecoveryConverse`/`Recovery`.

Ideia: de `M_i K_a = α_{ia} • 1` e `∑ M_i† M_i = 1` segue `K_a = ∑_i α_{ia} M_i†`, logo
`O_R K_a = ∑_i M_i† O α_{ia} = (∑_i α_{ia} M_i†) O = K_a O`. Como `(R ⊗ 1) V = V O` equivale a
`R K_a = K_a O` para todo `a`, obtém-se `(O_R ⊗ 1) V = V O`. A condição com adjuntos segue
porque `O_R(O†) = (O_R(O))†`.
-/

open Matrix Kronecker

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Horizon

variable {l r e : Type*} [Fintype l] [Fintype r] [Fintype e]
  [DecidableEq l] [DecidableEq r] [DecidableEq e]

/-- `(R ⊗ 1) V = V O` ⇔ `R K_a = K_a O` para todo `a`. -/
lemma kron_one_mul_eq_iff (V : Matrix (r × e) l ℂ) (R : Matrix r r ℂ) (O : Matrix l l ℂ) :
    (R ⊗ₖ (1 : Matrix e e ℂ)) * V = V * O ↔ ∀ a, R * kraus V a = kraus V a * O := by
  constructor
  · intro h a
    ext i m
    have := congrFun (congrFun h (i, a)) m
    simpa [kraus, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Fintype.sum_prod_type, ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq'] using this
  · intro h
    ext ⟨i, a⟩ m
    have := congrFun (congrFun (h a) i) m
    simpa [kraus, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Fintype.sum_prod_type, ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq'] using this

/-- Núcleo algébrico: sob `M_i K_a = α • 1` e `∑ M†M = 1`, `(∑ M_i† O M_i) K_a = K_a O`. -/
lemma heisenberg_recovery_mul_kraus {k : Type*} [Fintype k] {V : Matrix (r × e) l ℂ}
    (M : k → Matrix l r ℂ) (hTP : ∑ i, (M i)ᴴ * M i = 1)
    (hα : ∀ i a, ∃ α : ℂ, M i * kraus V a = α • (1 : Matrix l l ℂ))
    (O : Matrix l l ℂ) (a : e) :
    (∑ i, (M i)ᴴ * O * M i) * kraus V a = kraus V a * O := by
  choose α hα' using hα
  have hK : kraus V a = ∑ i, α i a • (M i)ᴴ := by
    calc kraus V a = (∑ i, (M i)ᴴ * M i) * kraus V a := by rw [hTP, Matrix.one_mul]
      _ = ∑ i, (M i)ᴴ * (M i * kraus V a) := by
          rw [Matrix.sum_mul]; exact Finset.sum_congr rfl fun i _ => by rw [Matrix.mul_assoc]
      _ = _ := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hα' i a, Matrix.mul_smul, Matrix.mul_one]
  calc (∑ i, (M i)ᴴ * O * M i) * kraus V a
      = ∑ i, (M i)ᴴ * O * (M i * kraus V a) := by
        rw [Matrix.sum_mul]; exact Finset.sum_congr rfl fun i _ => by rw [Matrix.mul_assoc]
    _ = ∑ i, α i a • ((M i)ᴴ * O) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hα' i a, Matrix.mul_smul, Matrix.mul_one]
    _ = (∑ i, α i a • (M i)ᴴ) * O := by
        rw [Matrix.sum_mul]; exact Finset.sum_congr rfl fun i _ => by rw [Matrix.smul_mul]
    _ = kraus V a * O := by rw [← hK]

/-- **Teorema 1, (2) ⇒ (3)**: complemento cego + isometria ⇒ reconstrução de operadores. -/
theorem reconstruction_of_blind [Nonempty l] {V : Matrix (r × e) l ℂ} (hV : Vᴴ * V = 1)
    {ω : Matrix e e ℂ} (h : IsBlind V ω) (O : Matrix l l ℂ) :
    ∃ R : Matrix r r ℂ,
      (R ⊗ₖ (1 : Matrix e e ℂ)) * V = V * O ∧
      (Rᴴ ⊗ₖ (1 : Matrix e e ℂ)) * V = V * Oᴴ := by
  obtain ⟨M, hTP, hrec⟩ := exact_recovery_of_blind hV h
  have hα := recovery_scalar (V := V) M hrec
  refine ⟨∑ i, (M i)ᴴ * O * M i, ?_, ?_⟩
  · rw [kron_one_mul_eq_iff]
    exact heisenberg_recovery_mul_kraus M hTP hα O
  · rw [kron_one_mul_eq_iff]
    intro a
    have : (∑ i, (M i)ᴴ * O * M i)ᴴ = ∑ i, (M i)ᴴ * Oᴴ * M i := by
      rw [Matrix.conjTranspose_sum]
      exact Finset.sum_congr rfl fun i _ => by simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [this]
    exact heisenberg_recovery_mul_kraus M hTP hα Oᴴ a

/-- **Teorema 1 completo**: reconstrução de operadores ⇔ complemento cego
(com `V` isometria, `L ≠ ∅`). Junto com `recovery_iff_blind`: (1) ⇔ (2) ⇔ (3). -/
theorem reconstruction_iff_blind [Nonempty l] {V : Matrix (r × e) l ℂ} (hV : Vᴴ * V = 1) :
    (∀ O : Matrix l l ℂ, ∃ R : Matrix r r ℂ,
      (R ⊗ₖ (1 : Matrix e e ℂ)) * V = V * O ∧
      (Rᴴ ⊗ₖ (1 : Matrix e e ℂ)) * V = V * Oᴴ) ↔
      ∃ ω : Matrix e e ℂ, IsBlind V ω :=
  ⟨blind_of_reconstruction V, fun ⟨_, hω⟩ O => reconstruction_of_blind hV hω O⟩

end Horizon

#print axioms Horizon.reconstruction_of_blind
#print axioms Horizon.reconstruction_iff_blind
