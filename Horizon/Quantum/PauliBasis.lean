module

public import Horizon.Quantum.EntanglementPTM
public import Horizon.Codes.SymplecticDuality

@[expose] public section

/-!
# A base de Pauli em `k` qubits tem a propriedade de twirl com `c = 2ᵏ`

`THEOREM` (ver `docs/MATEMATICA.md`, seção 6.22).

Índices computacionais `Fin k → ZMod 2`. Para `p = (x, z) : PauliVec k` (de `SymplecticDuality`),

  `pauli p = X^x Z^z`,   `(pauli p) i j = [i = j + x] · χ_z(j)`,   `χ_z(j) = ∏ₜ (-1)^{zₜ jₜ}`.

Provado: `pauli_twirl`: `Σ_p (pauli p)† X (pauli p) = 2ᵏ · Tr(X) · 𝟙`, a hipótese de
`EntanglementPTM` com `c = 2ᵏ`; logo (`entFid_eq_sum_pauli`) `F_e = (1/4ᵏ) Σ_p Λ_pp` com
`Λ_pp = Tr(P_p† Λ(P_p)) / 2ᵏ`, a identidade usada na §7.28.

**O que NÃO está provado aqui:** que `pauli p` é a imagem lógica dos Paulis de um código concreto
(o PTM *de Petz∘𝒩* e H17 continuam fora do Lean; ver §7.50, prova no papel).
-/

open Matrix

namespace Horizon

variable (k : ℕ)

/-- Sinal `χ_z(j) = ∏ₜ (-1)^{zₜ jₜ}`. -/
def chi (z j : Fin k → ZMod 2) : ℂ := ∏ t, if z t = 1 ∧ j t = 1 then (-1 : ℂ) else 1

/-- Pauli `X^x Z^z` em `k` qubits (base computacional `Fin k → ZMod 2`). -/
def pauli (p : PauliVec k) : Matrix (Fin k → ZMod 2) (Fin k → ZMod 2) ℂ :=
  fun i j => if i = j + p.1 then chi k p.2 j else 0

variable {k}

lemma conj_chi (z j : Fin k → ZMod 2) : (starRingEnd ℂ) (chi k z j) = chi k z j := by
  unfold chi
  rw [map_prod]
  refine Finset.prod_congr rfl fun t _ => ?_
  split_ifs <;> simp

lemma star_chi (z j : Fin k → ZMod 2) : star (chi k z j) = chi k z j := by
  unfold chi
  rw [star_prod]
  refine Finset.prod_congr rfl fun t _ => ?_
  split_ifs <;> simp

lemma chi_mul (z a b : Fin k → ZMod 2) :
    chi k z a * chi k z b = chi k z (a + b) := by
  unfold chi
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun t _ => ?_
  have : ∀ zt at' bt : ZMod 2,
      (if zt = 1 ∧ at' = 1 then (-1 : ℂ) else 1) * (if zt = 1 ∧ bt = 1 then (-1 : ℂ) else 1)
        = if zt = 1 ∧ at' + bt = 1 then (-1 : ℂ) else 1 := by
    intro zt at' bt
    fin_cases zt <;> fin_cases at' <;> fin_cases bt <;> simp [ZMod]
  exact this _ _ _

/-- Ortogonalidade de caracteres: `Σ_z χ_z(d) = 2ᵏ [d = 0]`. -/
lemma sum_chi (d : Fin k → ZMod 2) :
    ∑ z : Fin k → ZMod 2, chi k z d = if d = 0 then (2 : ℂ) ^ k else 0 := by
  unfold chi
  have h := Finset.prod_univ_sum (fun _ : Fin k => (Finset.univ : Finset (ZMod 2)))
    (fun t s => if s = 1 ∧ d t = 1 then (-1 : ℂ) else 1)
  rw [Fintype.piFinset_univ] at h
  rw [← h]
  have h2 : ∀ u : ZMod 2, (∑ s : ZMod 2, if s = 1 ∧ u = 1 then (-1 : ℂ) else 1)
      = if u = 0 then 2 else 0 := by
    intro u; fin_cases u <;> simp [ZMod, Fin.sum_univ_succ]
  simp_rw [h2]
  by_cases hd : d = 0
  · subst hd; simp
  · obtain ⟨t, ht⟩ := Function.ne_iff.mp hd
    simp only [hd, ↓reduceIte]
    exact Finset.prod_eq_zero (Finset.mem_univ t) (by simpa using ht)

/-- Entrada `(a,b)` de `P† X P`. -/
lemma pauli_conj_apply (p : PauliVec k) (X : Matrix (Fin k → ZMod 2) (Fin k → ZMod 2) ℂ)
    (a b : Fin k → ZMod 2) :
    ((pauli k p)ᴴ * X * pauli k p) a b = chi k p.2 a * X (a + p.1) (b + p.1) * chi k p.2 b := by
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, pauli, conj_chi, apply_ite]

/-- **Twirl de Pauli**: `Σ_p P_p† X P_p = 2ᵏ · Tr(X) · 𝟙`. -/
theorem pauli_twirl (X : Matrix (Fin k → ZMod 2) (Fin k → ZMod 2) ℂ) :
    ∑ p : PauliVec k, (pauli k p)ᴴ * X * pauli k p
      = (((2 : ℂ) ^ k) * X.trace) • (1 : Matrix (Fin k → ZMod 2) (Fin k → ZMod 2) ℂ) := by
  ext a b
  rw [Matrix.sum_apply]
  simp_rw [pauli_conj_apply]
  rw [Fintype.sum_prod_type]
  have h1 : ∀ x z : Fin k → ZMod 2,
      chi k z a * X (a + x) (b + x) * chi k z b = chi k z (a + b) * X (a + x) (b + x) := by
    intro x z
    rw [mul_right_comm, chi_mul]
  simp_rw [h1]
  simp_rw [← Finset.sum_mul, sum_chi]
  have key : ∀ u v : ZMod 2, u + v = 0 ↔ u = v := by decide
  have hab : a + b = 0 ↔ a = b := by
    constructor
    · intro h; funext t; exact (key _ _).1 (congrFun h t)
    · intro h; funext t; exact (key _ _).2 (congrFun h t)
  simp only [hab, Matrix.smul_apply, Matrix.one_apply]
  by_cases h : a = b
  · subst h
    simp only [ite_true, smul_eq_mul, mul_one, Matrix.trace, Matrix.diag_apply]
    rw [← Finset.mul_sum]
    congr 1
    exact Fintype.sum_equiv (Equiv.addLeft a) _ _ (fun x => by simp)
  · simp [h]

/-- **`F_e = (1/4ᵏ) Σ_p Λ_pp`** com `Λ_pp = Tr(P_p† Λ(P_p))/2ᵏ` (identidade da §7.28) para qualquer
canal de Kraus `M` em `k` qubits. -/
theorem entFid_eq_sum_pauli {ι : Type*} [Fintype ι]
    (M : ι → Matrix (Fin k → ZMod 2) (Fin k → ZMod 2) ℂ) :
    (entFid M : ℂ) = (∑ p : PauliVec k,
        ((pauli k p)ᴴ * ∑ i, M i * pauli k p * (M i)ᴴ).trace / (2 : ℂ) ^ k) / (4 : ℂ) ^ k := by
  have h := entFid_eq_sum_trace_basis (pauli k) ((2 : ℂ) ^ k) pauli_twirl M
  have hc : (Fintype.card (Fin k → ZMod 2) : ℂ) = 2 ^ k := by simp
  rw [hc] at h
  have h2 : (2 : ℂ) ^ k ≠ 0 := pow_ne_zero _ two_ne_zero
  have h4 : (4 : ℂ) ^ k = (2 ^ k) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [← Finset.sum_div, h4, ← h]
  field_simp

open Classical in
/-- **Ponte `PTM ⇒ F_e = 1/|S|`.** Se o PTM de `Λ` é o indicador de `S^⊥` na diagonal
(`Λ_pp = 1[p ∈ S^⊥]`, hipótese H17 do §7.28/§7.50), então `F_e = 1/|S|`. -/
theorem entFid_eq_inv_card_of_ptm {ι : Type*} [Fintype ι]
    (M : ι → Matrix (Fin k → ZMod 2) (Fin k → ZMod 2) ℂ) (S : Submodule (ZMod 2) (PauliVec k))
    (h : ∀ p : PauliVec k,
      ((pauli k p)ᴴ * ∑ i, M i * pauli k p * (M i)ᴴ).trace / (2 : ℂ) ^ k
        = if p ∈ (sympForm k).orthogonal S then 1 else 0) :
    entFid M = 1 / (Nat.card S : ℝ) := by
  have h1 := entFid_eq_sum_pauli M
  simp_rw [h] at h1
  have hcard : (∑ p : PauliVec k, if p ∈ (sympForm k).orthogonal S then (1 : ℂ) else 0)
      = (Nat.card ((sympForm k).orthogonal S) : ℂ) := by
    rw [Finset.sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hcard] at h1
  have h2 := card_orthogonal_div k S
  have h3 : (entFid M : ℂ) = ((1 / (Nat.card S : ℝ) : ℝ) : ℂ) := by
    rw [← h2, h1]; push_cast; ring
  exact_mod_cast h3

#print axioms pauli_twirl
#print axioms entFid_eq_sum_pauli
#print axioms entFid_eq_inv_card_of_ptm

end Horizon
