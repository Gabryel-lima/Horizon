module

public import Horizon.Codes.StabilizerFidelity

@[expose] public section

/-!
# Cota de otimalidade: nenhuma recuperação supera `1/|S|` (seção 6.30)

`THEOREM`. Para `C : StabIso k r e` e **qualquer** recuperação `{R_a}` (Kraus, `Σ R_a†R_a = 𝟙`),
`F_e({R_a K_c}) ≤ 1/|S|`. Junto com `entFid_petz_stabIso` (igualdade para Petz), Petz é ótima.
-/

open Matrix Kronecker
open scoped ComplexOrder

namespace Horizon

variable {k r e : ℕ}

/-- Cauchy–Schwarz (parte real): `Re Tr(X†Y) ≤ (Re Tr(X†X) + Re Tr(Y†Y))/2`. -/
lemma re_trace_le {l : Type*} [Fintype l] [DecidableEq l] (X Y : Matrix l l ℂ) :
    ((Xᴴ * Y).trace).re ≤ (((Xᴴ * X).trace).re + ((Yᴴ * Y).trace).re) / 2 := by
  have h := (Matrix.posSemidef_conjTranspose_mul_self (X - Y)).trace_nonneg
  have h' := (Complex.nonneg_iff.mp h).1
  have e1 : ((X - Y)ᴴ * (X - Y)).trace
      = (Xᴴ * X).trace + (Yᴴ * Y).trace - (Xᴴ * Y).trace - (Yᴴ * X).trace := by
    rw [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.trace_sub,
      Matrix.trace_sub, Matrix.trace_sub]
    ring
  have e2 : (Yᴴ * X).trace = star ((Xᴴ * Y).trace) := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  rw [e1, e2] at h'
  simp only [Complex.sub_re, Complex.add_re, Complex.star_def, Complex.conj_re] at h'
  linarith

/-- `Re Σ_i Tr(P† M_i P M_i†) ≤ 2^k` se `P` é unitário e `Σ M_i†M_i = 𝟙`. -/
lemma re_trace_sum_le {ι : Type*} [Fintype ι] (M : ι → Matrix (Fin k → ZMod 2) (Fin k → ZMod 2) ℂ)
    (hM : ∑ i, (M i)ᴴ * M i = 1) (p : PauliVec k) :
    (((pauli k p)ᴴ * ∑ i, M i * pauli k p * (M i)ᴴ).trace).re ≤ (2 : ℝ) ^ k := by
  have hP1 := pauli_unitary_left p
  have hP2 := pauli_unitary_right p
  have per : ∀ i, (((pauli k p)ᴴ * (M i * pauli k p * (M i)ᴴ)).trace).re
      ≤ (((M i)ᴴ * M i).trace).re := by
    intro i
    set P := pauli k p
    have := re_trace_le ((M i)ᴴ * P) (P * (M i)ᴴ)
    have eA : (((M i)ᴴ * P)ᴴ * (P * (M i)ᴴ)) = Pᴴ * (M i * P * (M i)ᴴ) := by
      simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    have eB : (((M i)ᴴ * P)ᴴ * ((M i)ᴴ * P)).trace = ((M i)ᴴ * M i).trace := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      rw [show Pᴴ * M i * ((M i)ᴴ * P) = Pᴴ * (M i * (M i)ᴴ * P) by simp only [Matrix.mul_assoc]]
      rw [Matrix.trace_mul_comm, Matrix.mul_assoc (M i * (M i)ᴴ) P Pᴴ, hP2, Matrix.mul_one,
        Matrix.trace_mul_comm]
    have eC : ((P * (M i)ᴴ)ᴴ * (P * (M i)ᴴ)).trace = ((M i)ᴴ * M i).trace := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      rw [show M i * Pᴴ * (P * (M i)ᴴ) = M i * (Pᴴ * P) * (M i)ᴴ by simp only [Matrix.mul_assoc],
        hP1, Matrix.mul_one, Matrix.trace_mul_comm]
    rw [eA, eB, eC] at this
    linarith
  rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  calc ∑ i, (((pauli k p)ᴴ * (M i * pauli k p * (M i)ᴴ)).trace).re
      ≤ ∑ i, (((M i)ᴴ * M i).trace).re := Finset.sum_le_sum fun i _ => per i
    _ = (2 : ℝ) ^ k := by
      rw [← Complex.re_sum, ← Matrix.trace_sum, hM]
      have h := Complex.ofReal_re ((2 : ℝ) ^ k)
      push_cast at h
      simpa using h

lemma sum_comp_general {ι : Type*} [Fintype ι]
    (K : (Fin e → ZMod 2) → Matrix (Fin r → ZMod 2) (Fin k → ZMod 2) ℂ)
    (R : ι → Matrix (Fin k → ZMod 2) (Fin r → ZMod 2) ℂ)
    (X : Matrix (Fin k → ZMod 2) (Fin k → ZMod 2) ℂ) :
    ∑ x : ι × (Fin e → ZMod 2), (R x.1 * K x.2) * X * (R x.1 * K x.2)ᴴ
      = ∑ a, R a * krausMap K X * (R a)ᴴ := by
  unfold krausMap
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]

namespace StabIso

variable (C : StabIso k r e)

lemma krausMap_pauli_of_not_mem (a : PauliVec k) (ha : a ∉ (sympForm k).orthogonal C.Ssub) :
    krausMap (kraus C.V) (pauli k a) = 0 := by
  rw [LinearMap.BilinForm.mem_orthogonal_iff] at ha
  push_neg at ha
  obtain ⟨b, hbS, hb⟩ := ha
  have hω : sympForm k b a = 1 := by
    have : ∀ u : ZMod 2, ¬ u = 0 → u = 1 := by intro u hu; fin_cases u <;> simp_all [ZMod]
    exact this _ hb
  obtain ⟨q, μ, hbq⟩ := hbS
  have h0 := chan_pauli_eq_zero C.V C.isometry b a q μ hbq hω
  rw [← h0, chan_eq_sum_kraus]; rfl

/-- **Cota de otimalidade.** Para qualquer recuperação `{R_a}` com `Σ R_a†R_a = 𝟙`,
`F_e({R_a K_c}) ≤ 1/|S|`. -/
theorem entFid_le_inv_card {ι : Type*} [Fintype ι]
    (R : ι → Matrix (Fin k → ZMod 2) (Fin r → ZMod 2) ℂ) (hR : ∑ a, (R a)ᴴ * R a = 1) :
    entFid (fun x : ι × (Fin e → ZMod 2) => R x.1 * kraus C.V x.2) ≤ 1 / (Nat.card C.Ssub : ℝ) := by
  classical
  set M : ι × (Fin e → ZMod 2) → Matrix (Fin k → ZMod 2) (Fin k → ZMod 2) ℂ :=
    fun x => R x.1 * kraus C.V x.2 with hMdef
  have hTP : ∑ x, (M x)ᴴ * M x = 1 := by
    rw [Fintype.sum_prod_type_right]
    have : ∀ c : Fin e → ZMod 2, ∑ a, (M (a, c))ᴴ * M (a, c)
        = (kraus C.V c)ᴴ * kraus C.V c := by
      intro c
      simp only [hMdef, Matrix.conjTranspose_mul]
      calc ∑ a, ((kraus C.V c)ᴴ * (R a)ᴴ) * (R a * kraus C.V c)
          = (kraus C.V c)ᴴ * (∑ a, (R a)ᴴ * R a) * kraus C.V c := by
            rw [Matrix.mul_sum, Matrix.sum_mul]
            exact Finset.sum_congr rfl fun a _ => by simp only [Matrix.mul_assoc]
        _ = (kraus C.V c)ᴴ * kraus C.V c := by rw [hR, Matrix.mul_one]
    simp_rw [this]
    rw [sum_kraus_gram, C.isometry]
  have h1 := entFid_eq_sum_pauli M
  set T : PauliVec k → ℂ := fun p =>
    ((pauli k p)ᴴ * ∑ i, M i * pauli k p * (M i)ᴴ).trace with hT
  have hT0 : ∀ p, p ∉ (sympForm k).orthogonal C.Ssub → T p = 0 := by
    intro p hp
    simp only [hT, hMdef]
    rw [sum_comp_general, C.krausMap_pauli_of_not_mem p hp]
    simp
  have hTle : ∀ p, p ∈ (sympForm k).orthogonal C.Ssub → (T p).re ≤ (2 : ℝ) ^ k := fun p _ =>
    re_trace_sum_le M hTP p
  have hre : entFid M = (∑ p, (T p).re) / ((2 : ℝ) ^ k * (4 : ℝ) ^ k) := by
    have hc : (entFid M : ℂ) = (∑ p, T p) / (((2 : ℝ) ^ k * (4 : ℝ) ^ k : ℝ) : ℂ) := by
      rw [h1]
      push_cast
      rw [← Finset.sum_div, div_div]
    have := congrArg Complex.re hc
    rw [Complex.ofReal_re, Complex.div_ofReal_re, Complex.re_sum] at this
    exact this
  have hsum : ∑ p, (T p).re ≤ (Nat.card ((sympForm k).orthogonal C.Ssub) : ℝ) * (2 : ℝ) ^ k := by
    calc ∑ p, (T p).re
        = ∑ p ∈ Finset.univ.filter (fun p => p ∈ (sympForm k).orthogonal C.Ssub), (T p).re := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun p _ => ?_
          by_cases hp : p ∈ (sympForm k).orthogonal C.Ssub
          · simp [hp]
          · simp [hp, hT0 p hp]
      _ ≤ ∑ p ∈ Finset.univ.filter (fun p => p ∈ (sympForm k).orthogonal C.Ssub), (2 : ℝ) ^ k :=
          Finset.sum_le_sum fun p hp => hTle p (Finset.mem_filter.mp hp).2
      _ = (Nat.card ((sympForm k).orthogonal C.Ssub) : ℝ) * (2 : ℝ) ^ k := by
          rw [Finset.sum_const, nsmul_eq_mul, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hre, ← card_orthogonal_div k C.Ssub]
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have h4k : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
  rw [div_le_div_iff₀ (by positivity) h4k]
  have : (Nat.card ((sympForm k).orthogonal C.Ssub) : ℝ) * (2 : ℝ) ^ k * (4 : ℝ) ^ k
      = (Nat.card ((sympForm k).orthogonal C.Ssub) : ℝ) * ((2 : ℝ) ^ k * (4 : ℝ) ^ k) := by ring
  nlinarith [hsum, h4k]

#print axioms StabIso.entFid_le_inv_card

end StabIso

end Horizon
