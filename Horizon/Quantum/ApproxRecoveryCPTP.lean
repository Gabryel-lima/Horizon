module

public import Horizon.Quantum.ApproxRecoveryTrace

@[expose] public section

/-!
# Recuperação aproximada por **canal CPTP**, em norma de traço (condicional)

O recuperador dual `c 𝒩†` é CP mas não preserva traço (DR7). Aqui o **completamos** para um canal:
se `Δ := 1 − c·𝒩(1_L) ⪰ 0` (hipótese explícita `hΔ`), então

  `ℛ(Y) = c 𝒩†(Y) + Tr(Δ Y) · |u⟩⟨u|`

é CPTP (família de Kraus explícita, `exists_cptp_completion`) e
`‖ℛ(𝒩(ρ)) − ρ‖₁ ≤ (1+√|L|) √|L| (c(2ε‖ω‖_F + |L|²ε²) + |cτ − 1|) ‖ρ‖_F`, `τ = ‖ω‖_F²`
(`approx_recovery_cptp_trace`; usa `dual_recovery_approx'` e a norma de traço dual).

**Hipóteses e limites:** (i) `hΔ` é **hipótese**, não consequência de `ε`-cegueira; para `c = τ⁻¹` ela
exige `𝒩(1_L) ≤ τ·1` e **falha** em códigos de Haar (λ_max(Q)/τ ≈ 1,1–2,2, docs 6.18);
com `c = 1/λ_max(Q)` vale sempre, ao custo do termo `|cτ − 1|` (que decai devagar com `|R|`);
(ii) **mesmo com `ε = 0` a construção só recupera se `ω` tiver espectro plano** (senão `cτ < 1` e o erro é `(1−cτ)`-ordem; docs 6.18);
(iii) a constante usa cegueira em **HS**, não é a cota `O(√ε)` de Uhlmann/KSW; (iv) o erro real
medido (§7.18) cai bem mais devagar do que o do mapa de Petz.
-/

open Matrix
open scoped ComplexOrder
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Horizon

variable {l r e : Type*} [Fintype l] [Fintype r] [Fintype e]
  [DecidableEq l] [DecidableEq r] [DecidableEq e]

/-- `Q = 𝒩(1_L) = Σ_a K_a K_a†`. -/
def kQ (V : Matrix (r × e) l ℂ) : Matrix r r ℂ := ∑ a, kraus V a * (kraus V a)ᴴ

lemma vmv_conj_mul {m : Type*} [Fintype m] (u : l → ℂ) (hu : star u ⬝ᵥ u = 1) (b : m → ℂ) :
    (Matrix.vecMulVec u b)ᴴ * Matrix.vecMulVec u b = Matrix.vecMulVec (star b) b := by
  ext j j'
  have : ∑ i, star (u i) * u i = 1 := by simpa [dotProduct] using hu
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, star_mul']
  calc ∑ i, star (u i) * star (b j) * (u i * b j') = star (b j) * (∑ i, star (u i) * u i) * b j' := by
        rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
    _ = _ := by rw [this]; simp [Pi.star_apply]

lemma vmv_mul_conj {m : Type*} [Fintype m] (u : l → ℂ) (b : m → ℂ) (Y : Matrix m m ℂ) :
    Matrix.vecMulVec u b * Y * (Matrix.vecMulVec u b)ᴴ
      = (∑ j, ∑ j', b j * Y j j' * star (b j')) • Matrix.vecMulVec u (star u) := by
  ext i i'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, Matrix.smul_apply,
    smul_eq_mul, star_mul']
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j' _ => ?_
  exact Finset.sum_congr rfl fun x _ => by simp only [Pi.star_apply]; ring

/-- **Completamento CPTP**: dado `c ≥ 0` com `Δ = 1 − c Q ⪰ 0` e um vetor unitário `u`,
existe uma família de Kraus `M` com `Σ M†M = 1` e `ℛ(Y) = c 𝒩†(Y) + Tr(ΔY) |u⟩⟨u|`. -/
theorem exists_cptp_completion (V : Matrix (r × e) l ℂ) {c : ℝ} (hc : 0 ≤ c)
    (hΔ : (1 - (c : ℂ) • kQ V).PosSemidef) (u : l → ℂ) (hu : star u ⬝ᵥ u = 1) :
    ∃ M : e ⊕ r → Matrix l r ℂ, (∑ i, (M i)ᴴ * M i = 1) ∧
      ∀ Y : Matrix r r ℂ, ∑ i, M i * Y * (M i)ᴴ
        = (c : ℂ) • dualChan V Y + ((1 - (c : ℂ) • kQ V) * Y).trace • Matrix.vecMulVec u (star u) := by
  obtain ⟨U, lam, hU1, hU2, hlam, hspec⟩ := exists_spectral _ hΔ
  -- B = diag(√λ) U†, com B† B = Δ
  set B : Matrix r r ℂ := Matrix.diagonal (fun s => ((Real.sqrt (lam s) : ℝ) : ℂ)) * Uᴴ with hB
  have hBB : Bᴴ * B = 1 - (c : ℂ) • kQ V := by
    rw [hspec, hB, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.diagonal_conjTranspose]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
    congr 3
    ext s
    have h := Real.mul_self_sqrt (hlam s)
    apply Complex.ext <;> simp [star, h]
  refine ⟨Sum.elim (fun a => ((Real.sqrt c : ℝ) : ℂ) • (kraus V a)ᴴ)
    (fun k => Matrix.vecMulVec u (fun j => B k j)), ?_, ?_⟩
  · rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    have h1 : ∀ a, (((Real.sqrt c : ℝ) : ℂ) • (kraus V a)ᴴ)ᴴ * (((Real.sqrt c : ℝ) : ℂ) • (kraus V a)ᴴ)
        = (c : ℂ) • (kraus V a * (kraus V a)ᴴ) := by
      intro a
      rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_conjTranspose, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul]
      congr 1
      have h := Real.mul_self_sqrt hc
      apply Complex.ext <;> simp [star, h]
    simp only [h1, vmv_conj_mul u hu, ← Finset.smul_sum]
    have h2 : ∑ k : r, Matrix.vecMulVec (star fun j => B k j) (fun j => B k j) = Bᴴ * B := by
      ext j j'
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, Matrix.sum_apply]
    rw [h2, hBB]
    unfold kQ
    abel
  · intro Y
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, vmv_mul_conj]
    have h1 : ∀ a, (((Real.sqrt c : ℝ) : ℂ) • (kraus V a)ᴴ) * Y * (((Real.sqrt c : ℝ) : ℂ) • (kraus V a)ᴴ)ᴴ
        = (c : ℂ) • ((kraus V a)ᴴ * Y * kraus V a) := by
      intro a
      rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_conjTranspose]
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      congr 1
      have h := Real.mul_self_sqrt hc
      apply Complex.ext <;> simp [star, h]
    simp only [h1, ← Finset.smul_sum]
    rw [← Finset.sum_smul]
    congr 1
    rw [← hBB, Matrix.trace_mul_comm]
    congr 1
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j' _ => ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    ring

lemma trace_chan_of_isometry {V : Matrix (r × e) l ℂ} (hV : Vᴴ * V = 1) (ρ : Matrix l l ℂ) :
    (chan V ρ).trace = ρ.trace := by
  unfold chan
  rw [trace_traceE, Matrix.trace_mul_cycle, hV, Matrix.one_mul]

lemma vecMulVec_single_eq (l0 : l) :
    Matrix.vecMulVec (Pi.single l0 (1 : ℂ) : l → ℂ) (star (Pi.single l0 (1 : ℂ) : l → ℂ))
      = Matrix.single l0 l0 (1 : ℂ) := by
  ext i j
  by_cases hi : i = l0 <;> by_cases hj : j = l0 <;>
    simp [Matrix.vecMulVec_apply, Matrix.single_apply, hi, hj, Pi.single_apply,
      eq_comm (a := l0)]

/-- **Recuperação aproximada por canal CPTP em norma de traço** (condicional em `c·𝒩(1_L) ≤ 1`).
Para `c ≥ 0` com `Δ = 1 − c Q ⪰ 0` existe uma família de Kraus `M` com `Σ M†M = 1` (canal) tal que
`‖ℛ(𝒩(ρ)) − ρ‖₁ ≤ (1+√|L|) · √|L| · ( c (2ε‖ω‖_F + |L|²ε²) + |cτ − 1| ) · ‖ρ‖_F`, `τ = ‖ω‖_F²`.
O caso `c = τ⁻¹` zera o segundo termo, mas **exige** `Q ≤ τ·1`, que **falha** em códigos de Haar
(docs 6.18); com `c = 1/λ_max(Q)` a hipótese vale sempre, ao custo de `|cτ − 1|`. -/
theorem approx_recovery_cptp_trace [Nonempty l] {V : Matrix (r × e) l ℂ} (hV : Vᴴ * V = 1)
    {ω : Matrix e e ℂ} {ε : ℝ} (hε : 0 ≤ ε) (h : ApproxKL V ω ε) {c : ℝ} (hc : 0 ≤ c)
    (hΔ : (1 - (c : ℂ) • kQ V).PosSemidef) :
    ∃ M : e ⊕ r → Matrix l r ℂ, (∑ i, (M i)ᴴ * M i = 1) ∧ ∀ ρ : Matrix l l ℂ,
      traceNorm (∑ i, M i * chan V ρ * (M i)ᴴ - ρ)
        ≤ (1 + Real.sqrt (Fintype.card l)) * (Real.sqrt (Fintype.card l) *
          (c * (2 * ε * hsNorm ω + (Fintype.card l : ℝ) ^ 2 * ε ^ 2) + |c * hsNorm ω ^ 2 - 1|)
          * hsNorm ρ) := by
  obtain ⟨l0⟩ := ‹Nonempty l›
  set τ : ℝ := hsNorm ω ^ 2 with hτdef
  have hu : star (Pi.single l0 (1 : ℂ) : l → ℂ) ⬝ᵥ (Pi.single l0 (1 : ℂ) : l → ℂ) = 1 := by
    simp [dotProduct, Pi.single_apply]
  obtain ⟨M, hM1, hM2⟩ := exists_cptp_completion V hc hΔ _ hu
  refine ⟨M, hM1, fun ρ => ?_⟩
  set X : Matrix l l ℂ := (c : ℂ) • dualChan V (chan V ρ) - ρ with hX
  set t : ℂ := ((1 - (c : ℂ) • kQ V) * chan V ρ).trace with ht
  have hE : ∑ i, M i * chan V ρ * (M i)ᴴ - ρ
      = X + t • Matrix.single l0 l0 (1 : ℂ) := by
    rw [hM2, vecMulVec_single_eq, hX, ht]
    abel
  have hTrE : (∑ i, M i * chan V ρ * (M i)ᴴ - ρ).trace = 0 := by
    rw [Matrix.trace_sub, Matrix.trace_sum]
    have : ∀ i, (M i * chan V ρ * (M i)ᴴ).trace = ((M i)ᴴ * M i * chan V ρ).trace := by
      intro i
      rw [Matrix.trace_mul_cycle, Matrix.mul_assoc]
    simp only [this, ← Matrix.trace_sum, ← Finset.sum_mul, hM1, Matrix.one_mul]
    rw [trace_chan_of_isometry hV]; simp
  have ht_eq : t = - X.trace := by
    rw [hE, Matrix.trace_add, Matrix.trace_smul] at hTrE
    simp at hTrE
    linear_combination hTrE
  have hP : traceNorm (Matrix.single l0 l0 (1 : ℂ)) ≤ Real.sqrt (Fintype.card l) := by
    have := traceNorm_le_sqrt_card_mul_hsNorm (Matrix.single l0 l0 (1 : ℂ))
    rwa [hsNorm_single, mul_one] at this
  have htX : ‖t‖ ≤ traceNorm X := by
    rw [ht_eq, norm_neg]
    have := norm_trace_mul_le_traceNorm 1 X
    simpa using this
  -- limitar `traceNorm X`
  have hXsplit : X = (c : ℂ) • (dualChan V (chan V ρ) - ((τ : ℝ) : ℂ) • ρ)
      + (((c * τ - 1 : ℝ)) : ℂ) • ρ := by
    rw [hX]; push_cast; module
  have hD := dual_recovery_approx' V ω hε h ρ
  have hsq := Real.sqrt_nonneg (Fintype.card l : ℝ)
  have hXb : traceNorm X ≤ Real.sqrt (Fintype.card l) *
      (c * (2 * ε * hsNorm ω + (Fintype.card l : ℝ) ^ 2 * ε ^ 2) + |c * τ - 1|) * hsNorm ρ := by
    rw [hXsplit]
    refine (traceNorm_add_le _ _).trans ?_
    rw [traceNorm_smul, traceNorm_smul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hc]
    have h1 := traceNorm_le_sqrt_card_mul_hsNorm (dualChan V (chan V ρ) - ((τ : ℝ) : ℂ) • ρ)
    have h2 := traceNorm_le_sqrt_card_mul_hsNorm ρ
    have h3 : c * traceNorm (dualChan V (chan V ρ) - ((τ : ℝ) : ℂ) • ρ)
        ≤ c * (Real.sqrt (Fintype.card l) *
            ((2 * ε * hsNorm ω + (Fintype.card l : ℝ) ^ 2 * ε ^ 2) * hsNorm ρ)) :=
      mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left hD hsq)) hc
    have h4 : |c * τ - 1| * traceNorm ρ ≤ |c * τ - 1| * (Real.sqrt (Fintype.card l) * hsNorm ρ) :=
      mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
    nlinarith [h3, h4]
  rw [hE]
  calc traceNorm (X + t • Matrix.single l0 l0 (1 : ℂ))
      ≤ traceNorm X + traceNorm (t • Matrix.single l0 l0 (1 : ℂ)) := traceNorm_add_le _ _
    _ = traceNorm X + ‖t‖ * traceNorm (Matrix.single l0 l0 (1 : ℂ)) := by rw [traceNorm_smul]
    _ ≤ traceNorm X + traceNorm X * Real.sqrt (Fintype.card l) := by
        exact add_le_add_right (mul_le_mul htX hP (traceNorm_nonneg _) (traceNorm_nonneg _)) _
    _ = (1 + Real.sqrt (Fintype.card l)) * traceNorm X := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hXb (by positivity)

end Horizon

#print axioms Horizon.exists_cptp_completion
#print axioms Horizon.approx_recovery_cptp_trace
