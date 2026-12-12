module

public import Horizon.Quantum.PartialTrace
public import Horizon.Codes.ReconstrucaoComplementoCego

@[expose] public section

/-!
# Canal de uma isometria, canal complementar e "complemento cego" (marco M1/M3)

`THEOREM` (ver `docs/MATEMATICA.md`, seção 4).

Dada `V : ℂ^l → ℂ^r ⊗ ℂ^e` (matriz `(r × e) × l`):

* `chan V ρ  = Tr_E (V ρ V†)`    — canal acessível `𝒩`;
* `chanC V ρ = Tr_R (V ρ V†)`    — canal complementar `𝒩ᶜ`;
* `dual V A  = V† (A ⊗ 1) V`     — adjunto de Heisenberg `𝒩†(A)`.

Resultados:

* `trace_mul_chanC`: `Tr(Y · 𝒩ᶜ(ρ)) = Tr(ρ · V†(1 ⊗ Y)V)`;
* `trace_mul_chan` : `Tr(A · 𝒩(ρ))  = Tr(ρ · 𝒩†(A))`;
* `exists_blind_iff_knillLaflamme`: existe `ω` com `𝒩ᶜ(ρ) = Tr(ρ) • ω` para todo `ρ`
  **se e somente se** `V†(1 ⊗ Y)V` é escalar para todo `Y` (forma de Knill–Laflamme);
* `blind_state`: se `V` é isometria (e `l ≠ ∅`), esse `ω` é automaticamente um estado
  (semidefinido positivo, traço 1);
* `blind_of_reconstruction`: Teorema 1, (3) ⇒ (2) **na forma de canais**.
-/

open Matrix Kronecker
open scoped ComplexOrder

set_option linter.unusedSectionVars false

namespace Horizon

variable {l r e : Type*} [Fintype l] [Fintype r] [Fintype e]
  [DecidableEq l] [DecidableEq r] [DecidableEq e]

/-- Canal acessível `𝒩(ρ) = Tr_E (V ρ V†)`. -/
def chan (V : Matrix (r × e) l ℂ) (ρ : Matrix l l ℂ) : Matrix r r ℂ :=
  traceE (V * ρ * Vᴴ)

/-- Canal complementar `𝒩ᶜ(ρ) = Tr_R (V ρ V†)`. -/
def chanC (V : Matrix (r × e) l ℂ) (ρ : Matrix l l ℂ) : Matrix e e ℂ :=
  traceR (V * ρ * Vᴴ)

/-- Adjunto de Heisenberg `𝒩†(A) = V† (A ⊗ 1) V`. -/
def dual (V : Matrix (r × e) l ℂ) (A : Matrix r r ℂ) : Matrix l l ℂ :=
  Vᴴ * (A ⊗ₖ (1 : Matrix e e ℂ)) * V

/-- Ciclicidade: `Tr(G · V ρ V†) = Tr(ρ · V† G V)`. -/
lemma trace_conj_cyc {n : Type*} [Fintype n] [DecidableEq n]
    (V : Matrix n l ℂ) (G : Matrix n n ℂ) (ρ : Matrix l l ℂ) :
    (G * (V * ρ * Vᴴ)).trace = (ρ * (Vᴴ * G * V)).trace := by
  calc (G * (V * ρ * Vᴴ)).trace = ((V * ρ * Vᴴ) * G).trace := Matrix.trace_mul_comm _ _
    _ = (V * (ρ * Vᴴ * G)).trace := by simp only [Matrix.mul_assoc]
    _ = ((ρ * Vᴴ * G) * V).trace := Matrix.trace_mul_comm _ _
    _ = (ρ * (Vᴴ * G * V)).trace := by simp only [Matrix.mul_assoc]

/-- `Tr(Y · 𝒩ᶜ(ρ)) = Tr(ρ · V†(1 ⊗ Y)V)`. -/
lemma trace_mul_chanC (V : Matrix (r × e) l ℂ) (Y : Matrix e e ℂ) (ρ : Matrix l l ℂ) :
    (Y * chanC V ρ).trace = (ρ * (Vᴴ * ((1 : Matrix r r ℂ) ⊗ₖ Y) * V)).trace := by
  unfold chanC
  rw [trace_mul_traceR]
  exact trace_conj_cyc V _ ρ

/-- `Tr(A · 𝒩(ρ)) = Tr(ρ · 𝒩†(A))`. -/
lemma trace_mul_chan (V : Matrix (r × e) l ℂ) (A : Matrix r r ℂ) (ρ : Matrix l l ℂ) :
    (A * chan V ρ).trace = (ρ * dual V A).trace := by
  unfold chan dual
  rw [trace_mul_traceE]
  exact trace_conj_cyc V _ ρ

/-- `ω` é o estado constante do ambiente: `𝒩ᶜ(ρ) = Tr(ρ) • ω` para todo `ρ`. -/
def IsBlind (V : Matrix (r × e) l ℂ) (ω : Matrix e e ℂ) : Prop :=
  ∀ ρ : Matrix l l ℂ, chanC V ρ = ρ.trace • ω

/-- Condição de Knill–Laflamme para "apagar `E`". -/
def KnillLaflamme (V : Matrix (r × e) l ℂ) : Prop :=
  ∀ Y : Matrix e e ℂ, ∃ c : ℂ, Vᴴ * ((1 : Matrix r r ℂ) ⊗ₖ Y) * V = c • (1 : Matrix l l ℂ)

/-- Uma matriz é determinada pelos traços `Tr(ρ · M)`, `ρ` arbitrário. -/
private lemma eq_of_trace_mul_eq' {n : Type*} [Fintype n] [DecidableEq n]
    {M N : Matrix n n ℂ} (h : ∀ ρ : Matrix n n ℂ, (ρ * M).trace = (ρ * N).trace) : M = N :=
  eq_of_trace_mul_eq h

/-- Valor exato: se `ω` é cego, `V†(1 ⊗ Y)V = Tr(Y ω) • 1`. -/
theorem dual_complement_eq_of_blind {V : Matrix (r × e) l ℂ} {ω : Matrix e e ℂ}
    (h : IsBlind V ω) (Y : Matrix e e ℂ) :
    Vᴴ * ((1 : Matrix r r ℂ) ⊗ₖ Y) * V = (Y * ω).trace • (1 : Matrix l l ℂ) := by
  apply eq_of_trace_mul_eq'
  intro ρ
  have h1 := trace_mul_chanC V Y ρ
  rw [h ρ, Matrix.mul_smul, Matrix.trace_smul] at h1
  rw [← h1]
  simp [Matrix.trace_smul, mul_comm]

/-- (⇒) Complemento cego ⇒ Knill–Laflamme. -/
theorem knillLaflamme_of_blind {V : Matrix (r × e) l ℂ} {ω : Matrix e e ℂ}
    (h : IsBlind V ω) : KnillLaflamme V :=
  fun Y => ⟨(Y * ω).trace, dual_complement_eq_of_blind h Y⟩

/-- (⇐) Knill–Laflamme ⇒ existe `ω` cego. -/
theorem exists_blind_of_knillLaflamme {V : Matrix (r × e) l ℂ}
    (h : KnillLaflamme V) : ∃ ω : Matrix e e ℂ, IsBlind V ω := by
  by_cases hl : Nonempty l
  · obtain ⟨i₀⟩ := hl
    refine ⟨chanC V (Matrix.single i₀ i₀ 1), fun ρ => ?_⟩
    apply eq_of_trace_mul_eq
    intro Y
    obtain ⟨c, hc⟩ := h Y
    rw [trace_mul_chanC, hc, Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_one,
      Matrix.mul_smul, Matrix.trace_smul, trace_mul_chanC, hc, Matrix.mul_smul,
      Matrix.trace_smul]
    simp [Matrix.trace_single_eq_same, mul_comm]
  · rw [not_nonempty_iff] at hl
    refine ⟨0, fun ρ => ?_⟩
    have hρ : ρ = 0 := by ext i; exact isEmptyElim i
    subst hρ
    ext a b; simp [chanC, traceR]

/-- Teorema 1 (forma de canais): complemento cego ⇔ Knill–Laflamme. -/
theorem exists_blind_iff_knillLaflamme (V : Matrix (r × e) l ℂ) :
    (∃ ω : Matrix e e ℂ, IsBlind V ω) ↔ KnillLaflamme V :=
  ⟨fun ⟨_, h⟩ => knillLaflamme_of_blind h, exists_blind_of_knillLaflamme⟩

private lemma single_one_eq_diagonal (i₀ : l) :
    Matrix.single i₀ i₀ (1 : ℂ) = Matrix.diagonal (fun j => if j = i₀ then (1 : ℂ) else 0) := by
  ext a b
  simp only [Matrix.single_apply, Matrix.diagonal_apply]
  by_cases ha : a = b <;> by_cases hi : a = i₀ <;> by_cases hj : b = i₀ <;> aesop

/-- Com `V` isometria e `l ≠ ∅`, o `ω` cego é um estado (traço 1, semidefinido positivo). -/
theorem blind_state [Nonempty l] {V : Matrix (r × e) l ℂ} (hV : Vᴴ * V = 1)
    {ω : Matrix e e ℂ} (h : IsBlind V ω) : ω.PosSemidef ∧ ω.trace = 1 := by
  obtain ⟨i₀⟩ := ‹Nonempty l›
  have hω : ω = chanC V (Matrix.single i₀ i₀ 1) := by
    have := h (Matrix.single i₀ i₀ 1)
    simpa using this.symm
  constructor
  · rw [hω]
    unfold chanC
    apply posSemidef_traceR
    have : (Matrix.single i₀ i₀ (1 : ℂ)).PosSemidef := by
      have h1 := single_one_eq_diagonal (l := l) i₀
      rw [h1]
      exact Matrix.PosSemidef.diagonal fun j => by by_cases hj : j = i₀ <;> simp [hj]
    simpa [Matrix.mul_assoc] using this.mul_mul_conjTranspose_same V
  · have h1 := congrArg Matrix.trace (h (Matrix.single i₀ i₀ 1))
    rw [hω] at h1 ⊢
    unfold chanC at h1 ⊢
    rw [trace_traceR] at h1 ⊢
    calc (V * Matrix.single i₀ i₀ (1 : ℂ) * Vᴴ).trace
        = (Matrix.single i₀ i₀ (1 : ℂ) * (Vᴴ * V)).trace := by
          simpa using trace_conj_cyc V 1 (Matrix.single i₀ i₀ (1 : ℂ))
      _ = (1 : ℂ) := by rw [hV, Matrix.mul_one, Matrix.trace_single_eq_same]

/-- Teorema 1, (3) ⇒ (2), na forma de canais. -/
theorem blind_of_reconstruction (V : Matrix (r × e) l ℂ)
    (h : ∀ O : Matrix l l ℂ, ∃ R : Matrix r r ℂ,
      (R ⊗ₖ (1 : Matrix e e ℂ)) * V = V * O ∧
      (Rᴴ ⊗ₖ (1 : Matrix e e ℂ)) * V = V * Oᴴ) :
    ∃ ω : Matrix e e ℂ, IsBlind V ω :=
  (exists_blind_iff_knillLaflamme V).2 fun Y => blindComplement_of_reconstruction V h Y

end Horizon

#print axioms Horizon.exists_blind_iff_knillLaflamme
#print axioms Horizon.blind_state
#print axioms Horizon.blind_of_reconstruction
