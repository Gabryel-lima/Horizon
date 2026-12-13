module

public import Horizon.Codes.StabilizerCode
public import Horizon.Quantum.PauliBasis
public import Horizon.Recovery.PetzIntertwine

@[expose] public section

/-!
# H17 formalizada: `F_e(ℛ_Petz ∘ 𝒩) = 1/|S|` para isometrias estabilizadoras

`THEOREM` (ver `docs/MATEMATICA.md`, seção 6.27).

Para `C : StabIso k r e` (ver `StabilizerCode.lean`), `K_c = kraus C.V c`, `s = 𝟙` (o mapa de Petz
com `σ ∝ 𝟙` não depende da escala de `σ`) e `S` a pseudo-inversa da raiz de `τ = 𝒩(𝟙)`:

* `petz_krausMap_pauli_of_mem`: `a ∈ S^⊥ ⇒ ℛ(𝒩(P_a)) = P_a` (L1 + `petz_recovers_of_unitary_intertwine`);
* `petz_krausMap_pauli_of_not_mem`: `a ∉ S^⊥ ⇒ ℛ(𝒩(P_a)) = 0` (T2);
* `entFid_petz_stabIso`: `F_e(ℛ ∘ 𝒩) = 1/|S|`, `S = C.Ssub`.

**O que NÃO está provado aqui:** que os códigos de Hayden–Preskill–Clifford são `StabIso`
(hipótese estrutural de `StabIso`, não deduzida da construção `W ⊗ Bell`).
-/

open Matrix Kronecker

namespace Horizon

variable {k r e : ℕ}

lemma sum_kraus_gram (V : Matrix ((Fin r → ZMod 2) × (Fin e → ZMod 2)) (Fin k → ZMod 2) ℂ) :
    ∑ c, (kraus V c)ᴴ * kraus V c = Vᴴ * V := by
  ext m n
  simp only [Matrix.sum_apply, Matrix.mul_apply, kraus, Matrix.conjTranspose_apply,
    Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]

lemma sum_comp_kraus
    (K : (Fin e → ZMod 2) → Matrix (Fin r → ZMod 2) (Fin k → ZMod 2) ℂ)
    (s : Matrix (Fin k → ZMod 2) (Fin k → ZMod 2) ℂ) (S : Matrix (Fin r → ZMod 2) (Fin r → ZMod 2) ℂ)
    (X : Matrix (Fin k → ZMod 2) (Fin k → ZMod 2) ℂ) :
    ∑ x : (Fin e → ZMod 2) × (Fin e → ZMod 2),
        (petzM K s S x.1 * K x.2) * X * (petzM K s S x.1 * K x.2)ᴴ
      = petz K s S (krausMap K X) := by
  unfold petz krausMap
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]

namespace StabIso

variable (C : StabIso k r e)

theorem petz_krausMap_pauli_of_mem {S : Matrix (Fin r → ZMod 2) (Fin r → ZMod 2) ℂ}
    (hS : IsPinvSqrt (krausMap (kraus C.V) ((1 : Matrix (Fin k → ZMod 2) (Fin k → ZMod 2) ℂ) * 1)) S)
    (a : PauliVec k) (ha : a ∈ (sympForm k).orthogonal C.Ssub) :
    petz (kraus C.V) 1 S (krausMap (kraus C.V) (pauli k a)) = pauli k a := by
  obtain ⟨h, hh, hint⟩ := C.exists_intertwine a ha
  have hK : ∑ c, (kraus C.V c)ᴴ * kraus C.V c = 1 := by
    rw [sum_kraus_gram, C.isometry]
  exact petz_recovers_of_unitary_intertwine (c := 1) one_ne_zero (pauli k a) h
    (pauli_unitary_right a) hh hK hint (by simp) hS

theorem petz_krausMap_pauli_of_not_mem {S : Matrix (Fin r → ZMod 2) (Fin r → ZMod 2) ℂ}
    (a : PauliVec k) (ha : a ∉ (sympForm k).orthogonal C.Ssub) :
    petz (kraus C.V) 1 S (krausMap (kraus C.V) (pauli k a)) = 0 := by
  rw [LinearMap.BilinForm.mem_orthogonal_iff] at ha
  push_neg at ha
  obtain ⟨b, hbS, hb⟩ := ha
  have hω : sympForm k b a = 1 := by
    have : ∀ u : ZMod 2, ¬ u = 0 → u = 1 := by intro u hu; fin_cases u <;> simp_all [ZMod]
    exact this _ hb
  obtain ⟨q, μ, hbq⟩ := hbS
  have h0 := chan_pauli_eq_zero C.V C.isometry b a q μ hbq hω
  have h1 : krausMap (kraus C.V) (pauli k a) = 0 := by
    rw [← h0, chan_eq_sum_kraus]; rfl
  rw [h1]
  unfold petz
  simp

/-- **H17 (formalizada).** Para qualquer isometria estabilizadora, a fidelidade de emaranhamento do
canal composto `ℛ_Petz ∘ 𝒩` (família de Kraus `M_a K_c`) é `1/|S|`, `S = C.Ssub`. -/
theorem entFid_petz_stabIso {S : Matrix (Fin r → ZMod 2) (Fin r → ZMod 2) ℂ}
    (hS : IsPinvSqrt (krausMap (kraus C.V) ((1 : Matrix (Fin k → ZMod 2) (Fin k → ZMod 2) ℂ) * 1)) S) :
    entFid (fun x : (Fin e → ZMod 2) × (Fin e → ZMod 2) =>
        petzM (kraus C.V) 1 S x.1 * kraus C.V x.2) = 1 / (Nat.card C.Ssub : ℝ) := by
  apply entFid_eq_inv_card_of_ptm
  intro p
  rw [sum_comp_kraus]
  by_cases hp : p ∈ (sympForm k).orthogonal C.Ssub
  · rw [C.petz_krausMap_pauli_of_mem hS p hp, if_pos hp, pauli_unitary_left]
    have : ((1 : Matrix (Fin k → ZMod 2) (Fin k → ZMod 2) ℂ)).trace = (2 : ℂ) ^ k := by
      simp
    rw [this, div_self (pow_ne_zero _ two_ne_zero)]
  · rw [C.petz_krausMap_pauli_of_not_mem p hp, if_neg hp]
    simp

#print axioms entFid_petz_stabIso

end StabIso

end Horizon
