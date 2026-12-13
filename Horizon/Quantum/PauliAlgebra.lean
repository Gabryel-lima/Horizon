module

public import Horizon.Quantum.PauliBasis

@[expose] public section

/-!
# Álgebra de Paulis em `k` qubits: produto, comutação, traço e completude

`THEOREM` (ver `docs/MATEMATICA.md`, seção 6.24). Com `P_p = X^x Z^z` (`pauli`):

* `pauli_zero`: `P_0 = 𝟙`;
* `pauli_mul`: `P_p P_q = χ_{z}(x') · P_{p+q}` (sinal `χ_z(x') = (-1)^{z·x'}`);
* `pauli_unitary`: `P_p† P_p = 𝟙` e `P_p P_p† = 𝟙`;
* `pauli_comm`: `P_p P_q = (-1)^{ω(p,q)} P_q P_p`, com `ω` = `sympForm`;
* `trace_pauli`: `Tr P_p = 2ᵏ [p = 0]`;
* `pauli_complete`: `Σ_p Tr(P_p† Y) P_p = 2ᵏ Y` (os Paulis geram todas as matrizes).

**O que NÃO está provado aqui:** nada sobre códigos; é a álgebra de Pauli pura.
-/

open Matrix

namespace Horizon

variable {k : ℕ}

/-- `χ` é aditivo no 1º argumento: `χ_{z+z'}(j) = χ_z(j) χ_{z'}(j)`. -/
lemma chi_add_left (z z' j : Fin k → ZMod 2) :
    chi k (z + z') j = chi k z j * chi k z' j := by
  unfold chi
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun t _ => ?_
  have : ∀ zt zt' jt : ZMod 2,
      (if zt + zt' = 1 ∧ jt = 1 then (-1 : ℂ) else 1)
        = (if zt = 1 ∧ jt = 1 then (-1 : ℂ) else 1) * (if zt' = 1 ∧ jt = 1 then (-1 : ℂ) else 1) := by
    intro zt zt' jt
    fin_cases zt <;> fin_cases zt' <;> fin_cases jt <;> simp [ZMod]
  exact this _ _ _

lemma chi_zero_left (j : Fin k → ZMod 2) : chi k 0 j = 1 := by
  unfold chi; simp

lemma chi_zero_right (z : Fin k → ZMod 2) : chi k z 0 = 1 := by
  unfold chi; simp

/-- `P_0 = 𝟙`. -/
lemma pauli_zero : pauli k 0 = 1 := by
  ext i j
  simp [pauli, chi_zero_left, Matrix.one_apply]

/-- **Produto de Paulis**: `P_p P_q = χ_{z}(x') P_{p+q}`. -/
theorem pauli_mul (p q : PauliVec k) :
    pauli k p * pauli k q = (chi k p.2 q.1) • pauli k (p + q) := by
  ext i j
  simp only [Matrix.mul_apply, pauli, Matrix.smul_apply, smul_eq_mul, Prod.fst_add, Prod.snd_add]
  rw [Finset.sum_eq_single (j + q.1)]
  · by_cases h : i = j + (p.1 + q.1)
    · have h' : i = j + q.1 + p.1 := by rw [h]; abel
      rw [if_pos h', if_pos rfl, if_pos h, chi_add_left,
        show chi k p.2 (j + q.1) = chi k p.2 j * chi k p.2 q.1 from (chi_mul p.2 j q.1).symm]
      ring
    · have h' : ¬ i = j + q.1 + p.1 := by
        intro hh; apply h; rw [hh]; abel
      simp [h, h']
  · intro m _ hm
    have : ¬ m = j + q.1 := hm
    simp [this]
  · simp

/-- Sinal `(-1)^u` para `u ∈ 𝔽₂`. -/
def sg (u : ZMod 2) : ℂ := if u = 0 then 1 else -1

lemma sg_add (u v : ZMod 2) : sg (u + v) = sg u * sg v := by
  fin_cases u <;> fin_cases v <;> simp [sg, ZMod]

lemma sg_mul_self (u : ZMod 2) : sg u * sg u = 1 := by
  fin_cases u <;> simp [sg, ZMod]

/-- `χ_z(x) = (-1)^{z·x}`. -/
lemma chi_eq_sg (z x : Fin k → ZMod 2) : chi k z x = sg (z ⬝ᵥ x) := by
  unfold chi dotProduct
  have : ∀ (s : Finset (Fin k)),
      ∏ t ∈ s, (if z t = 1 ∧ x t = 1 then (-1 : ℂ) else 1) = sg (∑ t ∈ s, z t * x t) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [sg]
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, sg_add]
      congr 1
      have : ∀ u v : ZMod 2, (if u = 1 ∧ v = 1 then (-1 : ℂ) else 1) = sg (u * v) := by
        intro u v; fin_cases u <;> fin_cases v <;> simp [sg, ZMod]
      exact this _ _
  exact this Finset.univ

/-- `P_p` é unitário (à esquerda). -/
theorem pauli_unitary_left (p : PauliVec k) : (pauli k p)ᴴ * pauli k p = 1 := by
  ext a b
  have h := pauli_conj_apply p (1 : Matrix (Fin k → ZMod 2) (Fin k → ZMod 2) ℂ) a b
  rw [Matrix.mul_one] at h
  rw [h]
  by_cases hab : a = b
  · subst hab
    have h2 : chi k p.2 a * chi k p.2 a = 1 := by
      rw [chi_mul]
      have : a + a = 0 := by funext t; simp only [Pi.add_apply, Pi.zero_apply]; revert t; generalize a = u; intro t; generalize u t = v; revert v; decide
      rw [this, chi_zero_right]
    simp [h2]
  · have : ¬ a + p.1 = b + p.1 := fun hh => hab (add_right_cancel hh)
    simp [Matrix.one_apply, hab, this]

theorem pauli_unitary_right (p : PauliVec k) : pauli k p * (pauli k p)ᴴ = 1 :=
  mul_eq_one_comm.mp (pauli_unitary_left p)

/-- **Comutação**: `P_p P_q = (-1)^{ω(p,q)} P_q P_p`. -/
theorem pauli_comm (p q : PauliVec k) :
    pauli k p * pauli k q = sg (sympForm k p q) • (pauli k q * pauli k p) := by
  rw [pauli_mul, pauli_mul, add_comm q p, smul_smul, chi_eq_sg, chi_eq_sg, sympForm_apply]
  congr 1
  rw [dotProduct_comm q.2 p.1, sg_add, mul_comm (sg (p.1 ⬝ᵥ q.2)) (sg (p.2 ⬝ᵥ q.1)), mul_assoc,
    sg_mul_self, mul_one]

lemma chi_symm (z x : Fin k → ZMod 2) : chi k z x = chi k x z := by
  unfold chi
  refine Finset.prod_congr rfl fun t _ => ?_
  simp only [and_comm]

/-- `Tr P_p = 2ᵏ [p = 0]`. -/
theorem trace_pauli (p : PauliVec k) :
    (pauli k p).trace = if p = 0 then (2 : ℂ) ^ k else 0 := by
  unfold Matrix.trace
  simp only [Matrix.diag_apply, pauli]
  by_cases hx : p.1 = 0
  · have h1 : ∀ i : Fin k → ZMod 2, (if i = i + p.1 then chi k p.2 i else 0) = chi k p.2 i := by
      intro i; simp [hx]
    simp_rw [h1]
    simp_rw [chi_symm p.2]
    rw [sum_chi]
    by_cases hz : p.2 = 0
    · have : p = 0 := Prod.ext hx hz
      simp [this, hz]
    · have : p ≠ 0 := fun h => hz (by rw [h]; rfl)
      simp [this, hz]
  · have : p ≠ 0 := fun h => hx (by rw [h]; rfl)
    have h1 : ∀ i : Fin k → ZMod 2, (if i = i + p.1 then chi k p.2 i else 0) = 0 := by
      intro i
      rw [if_neg]
      intro hh
      apply hx
      have := congrArg (fun w => w - i) hh
      simpa using this.symm
    simp_rw [h1]
    simp [this]

lemma add_eq_zero_iff_fn (a b : Fin k → ZMod 2) : a + b = 0 ↔ a = b := by
  have key : ∀ u v : ZMod 2, u + v = 0 ↔ u = v := by decide
  constructor
  · intro h; funext t; exact (key _ _).1 (congrFun h t)
  · intro h; funext t; exact (key _ _).2 (congrFun h t)

/-- Soma de produtos de entradas: `Σ_p conj(P_p)(b,a) P_p(i,j) = 2ᵏ [a = j][b = i]`. -/
lemma sum_star_pauli_mul (b a i j : Fin k → ZMod 2) :
    ∑ p : PauliVec k, star (pauli k p b a) * pauli k p i j
      = if a = j ∧ b = i then (2 : ℂ) ^ k else 0 := by
  have hz : ∀ x z : Fin k → ZMod 2, star (pauli k (x, z) b a) * pauli k (x, z) i j
      = if (b = a + x ∧ i = j + x) then chi k z (a + j) else 0 := by
    intro x z
    simp only [pauli]
    by_cases h1 : b = a + x <;> by_cases h2 : i = j + x <;>
      simp [h1, h2, ← chi_mul, star_chi]
  rw [Fintype.sum_prod_type]
  simp_rw [hz]
  have hin : ∀ x : Fin k → ZMod 2,
      (∑ z : Fin k → ZMod 2, if (b = a + x ∧ i = j + x) then chi k z (a + j) else 0)
        = if (b = a + x ∧ i = j + x) then (if a + j = 0 then (2 : ℂ) ^ k else 0) else 0 := by
    intro x
    by_cases hc : (b = a + x ∧ i = j + x)
    · simp [hc, sum_chi]
    · simp [hc]
  simp_rw [hin]
  rw [Finset.sum_eq_single (b - a)]
  · by_cases hab : a = j
    · by_cases hbi : b = i
      · subst hab; subst hbi
        have h0 : a + a = 0 := (add_eq_zero_iff_fn a a).2 rfl
        simp [h0]
      · have : ¬ (b = a + (b - a) ∧ i = j + (b - a)) := by
          intro h; apply hbi; rw [h.2, ← hab]; abel
        rw [if_neg this, if_neg (fun h => hbi h.2)]
    · have : ¬ a + j = 0 := fun h => hab ((add_eq_zero_iff_fn _ _).1 h)
      simp [this, hab]
  · intro x _ hx
    have : ¬ (b = a + x ∧ i = j + x) := by
      intro h; apply hx; rw [h.1]; abel
    simp [this]
  · simp

/-- **Completude**: `Σ_p Tr(P_p† Y) P_p = 2ᵏ Y`. -/
theorem pauli_complete (Y : Matrix (Fin k → ZMod 2) (Fin k → ZMod 2) ℂ) :
    ∑ p : PauliVec k, ((pauli k p)ᴴ * Y).trace • pauli k p = ((2 : ℂ) ^ k) • Y := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply]
  calc ∑ p : PauliVec k, (∑ a, ∑ b, star (pauli k p b a) * Y b a) * pauli k p i j
      = ∑ a, ∑ b, Y b a * ∑ p : PauliVec k, star (pauli k p b a) * pauli k p i j := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        refine Finset.sum_congr rfl fun p _ => ?_
        ring
    _ = (2 : ℂ) ^ k * Y i j := by
        simp_rw [sum_star_pauli_mul]
        simp [ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq', mul_comm]

end Horizon

#print axioms Horizon.pauli_mul
#print axioms Horizon.pauli_comm
#print axioms Horizon.trace_pauli
#print axioms Horizon.pauli_complete
