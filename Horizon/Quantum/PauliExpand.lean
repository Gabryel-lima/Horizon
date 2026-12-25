module

public import Horizon.Quantum.PauliAlgebra

@[expose] public section

/-!
# Expansão em Paulis e caracterização de operadores "Pauli-covariantes"

`THEOREM` (ver `docs/MATEMATICA.md`, seção 6.25).

* `pauli_adj`: `P_p† = (-1)^{z·x} P_p`;
* `trace_adj_pauli_mul`: `Tr(P_a† P_b) = 2ᵏ [a = b]`;
* `pauli_conj_pauli`: `P_c† P_b P_c = (-1)^{ω(b,c)} P_b`;
* `pauli_eigen_char`: se `X ≠ 0` e `X P_c = (-1)^{χ(c)} P_c X` para todo `c`, então `X = μ P_b`
  para algum `b` e `χ(c) = ω(b, c)` (só a existência de `b` está no enunciado).
-/

open Matrix

namespace Horizon

variable {k : ℕ}

lemma sg_injective {u v : ZMod 2} (h : sg u = sg v) : u = v := by
  have h1 : (1 : ℂ) ≠ -1 := by norm_num
  fin_cases u <;> fin_cases v <;> simp [sg, ZMod] at h ⊢ <;> first | exact absurd h h1 | exact absurd h.symm h1

lemma sg_eq_one {u : ZMod 2} (h : sg u = 1) : u = 0 := by
  have h1 : (-1 : ℂ) ≠ 1 := by norm_num
  fin_cases u <;> simp [sg, ZMod] at h ⊢ <;> exact absurd h h1

lemma sg_zero : sg 0 = 1 := by simp [sg]

lemma eq_add_symm_fn (i j x : Fin k → ZMod 2) : j = i + x ↔ i = j + x := by
  have key : ∀ a b c : ZMod 2, b = a + c → a = b + c := by decide
  constructor
  · intro h; funext t; exact key _ _ _ (congrFun h t)
  · intro h; funext t; exact key _ _ _ (congrFun h t)

/-- `P_p† = (-1)^{z·x} P_p`. -/
lemma pauli_adj (p : PauliVec k) : (pauli k p)ᴴ = sg (p.2 ⬝ᵥ p.1) • pauli k p := by
  ext i j
  simp only [Matrix.conjTranspose_apply, pauli, Matrix.smul_apply, smul_eq_mul]
  have hc : star (if j = i + p.1 then chi k p.2 i else 0)
      = if j = i + p.1 then chi k p.2 i else 0 := by
    split_ifs <;> simp [star_chi]
  rw [hc]
  by_cases h : j = i + p.1
  · have h' : i = j + p.1 := (eq_add_symm_fn i j p.1).1 h
    rw [if_pos h, if_pos h']
    conv_lhs => rw [h']
    rw [← chi_mul, chi_eq_sg p.2 p.1]
    ring
  · have h' : ¬ i = j + p.1 := fun hh => h ((eq_add_symm_fn i j p.1).2 hh)
    simp [h, h']

lemma add_eq_zero_iff_pv (a b : PauliVec k) : a + b = 0 ↔ a = b := by
  constructor
  · intro h
    have h1 : a.1 + b.1 = 0 := congrArg Prod.fst h
    have h2 : a.2 + b.2 = 0 := congrArg Prod.snd h
    exact Prod.ext ((add_eq_zero_iff_fn _ _).1 h1) ((add_eq_zero_iff_fn _ _).1 h2)
  · intro h; subst h
    exact Prod.ext ((add_eq_zero_iff_fn _ _).2 rfl) ((add_eq_zero_iff_fn _ _).2 rfl)

/-- `Tr(P_a† P_b) = 2ᵏ [a = b]`. -/
lemma trace_adj_pauli_mul (a b : PauliVec k) :
    ((pauli k a)ᴴ * pauli k b).trace = if a = b then (2 : ℂ) ^ k else 0 := by
  rw [pauli_adj, Matrix.smul_mul, pauli_mul, smul_smul, Matrix.trace_smul, trace_pauli]
  by_cases h : a = b
  · subst h
    have h0 : a + a = 0 := (add_eq_zero_iff_pv a a).2 rfl
    rw [if_pos h0, if_pos rfl, smul_eq_mul, chi_eq_sg, mul_comm (sg (a.2 ⬝ᵥ a.1)) (sg _),
      mul_assoc, ← mul_assoc (sg _) (sg _), dotProduct_comm a.2 a.1, sg_mul_self, one_mul]
  · have h0 : ¬ a + b = 0 := fun hh => h ((add_eq_zero_iff_pv a b).1 hh)
    simp [h, h0]

/-- `P_c† P_b P_c = (-1)^{ω(b,c)} P_b`. -/
lemma pauli_conj_pauli (b c : PauliVec k) :
    (pauli k c)ᴴ * pauli k b * pauli k c = sg (sympForm k b c) • pauli k b := by
  rw [Matrix.mul_assoc, pauli_comm b c, Matrix.mul_smul, ← Matrix.mul_assoc,
    pauli_unitary_left, Matrix.one_mul]

/-- **Operadores Pauli-covariantes.** Se `X ≠ 0` e `X P_c = (-1)^{χ(c)} P_c X` para todo `c`, então
`X = μ P_b` e `χ(c) = ω(b,c)`. -/
theorem pauli_eigen_char (X : Matrix (Fin k → ZMod 2) (Fin k → ZMod 2) ℂ) (hX : X ≠ 0)
    (χ : PauliVec k → ZMod 2) (h : ∀ c, X * pauli k c = sg (χ c) • (pauli k c * X)) :
    ∃ (b : PauliVec k) (μ : ℂ), X = μ • pauli k b ∧ ∀ c, χ c = sympForm k b c := by
  set t : PauliVec k → ℂ := fun b => ((pauli k b)ᴴ * X).trace with ht
  have hcomp := pauli_complete X
  have hconj : ∀ c, (pauli k c)ᴴ * X * pauli k c = sg (χ c) • X := by
    intro c
    rw [Matrix.mul_assoc, h c, Matrix.mul_smul, ← Matrix.mul_assoc, pauli_unitary_left,
      Matrix.one_mul]
  have h2k : (2 : ℂ) ^ k ≠ 0 := pow_ne_zero _ two_ne_zero
  have hzero : ∀ b c, t b * (sg (sympForm k b c) - sg (χ c)) = 0 := by
    intro b c
    have h1 : ∑ x, t x • ((pauli k c)ᴴ * pauli k x * pauli k c)
        = ((2 : ℂ) ^ k * sg (χ c)) • X := by
      have := congrArg (fun Y => (pauli k c)ᴴ * Y * pauli k c) hcomp
      simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul] at this
      rw [hconj c, smul_smul] at this
      simpa [Matrix.mul_assoc] using this
    have e1 : ∑ x, t x • ((pauli k c)ᴴ * pauli k x * pauli k c)
        = ∑ x, (t x * sg (sympForm k x c)) • pauli k x := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [pauli_conj_pauli, smul_smul]
    have e2 : ((2 : ℂ) ^ k * sg (χ c)) • X = ∑ x, (t x * sg (χ c)) • pauli k x := by
      have : ((2 : ℂ) ^ k * sg (χ c)) • X = sg (χ c) • ∑ x, t x • pauli k x := by
        rw [hcomp, smul_smul, mul_comm]
      rw [this, Finset.smul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [smul_smul, mul_comm]
    have h3 : ∑ x, (t x * (sg (sympForm k x c) - sg (χ c))) • pauli k x = 0 := by
      simp_rw [mul_sub, sub_smul, Finset.sum_sub_distrib]
      rw [← e1, ← e2, h1, sub_self]
    have h4 := congrArg (fun Y => ((pauli k b)ᴴ * Y).trace) h3
    simp only [Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul,
      trace_adj_pauli_mul, smul_eq_mul, Matrix.mul_zero, Matrix.trace_zero] at h4
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true] at h4
    rcases mul_eq_zero.mp h4 with h5 | h5
    · exact h5
    · exact absurd h5 h2k
  -- existe b0 com t b0 ≠ 0
  have hex : ∃ b0, t b0 ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    apply hX
    have : ((2 : ℂ) ^ k) • X = 0 := by
      rw [← hcomp]
      exact Finset.sum_eq_zero fun b _ => by rw [show ((pauli k b)ᴴ * X).trace = 0 from hcon b, zero_smul]
    rcases smul_eq_zero.mp this with h5 | h5
    · exact absurd h5 h2k
    · exact h5
  obtain ⟨b0, hb0⟩ := hex
  have hchar : ∀ c, sg (χ c) = sg (sympForm k b0 c) := by
    intro c
    have := hzero b0 c
    rcases mul_eq_zero.mp this with h5 | h5
    · exact absurd h5 hb0
    · exact (sub_eq_zero.mp h5).symm
  have huniq : ∀ b, t b ≠ 0 → b = b0 := by
    intro b hb
    have hb1 : ∀ c, sympForm k b c = sympForm k b0 c := by
      intro c
      have := hzero b c
      rcases mul_eq_zero.mp this with h5 | h5
      · exact absurd h5 hb
      · exact sg_injective ((sub_eq_zero.mp h5).trans (hchar c))
    have hnd := (sympForm_nondegenerate k).1
    have : b - b0 = 0 := by
      apply hnd
      intro c
      rw [map_sub, LinearMap.sub_apply, hb1 c, sub_self]
    exact sub_eq_zero.mp this
  refine ⟨b0, t b0 / (2 : ℂ) ^ k, ?_, fun c => sg_injective (hchar c)⟩
  have hsum : ((2 : ℂ) ^ k) • X = t b0 • pauli k b0 := by
    rw [← hcomp, Finset.sum_eq_single b0]
    · intro b _ hb
      by_contra hne
      exact hb (huniq b (by intro h0; apply hne; simp [ht] at h0 ⊢; simp [h0]))
    · intro h; exact absurd (Finset.mem_univ b0) h
  have : X = ((2 : ℂ) ^ k)⁻¹ • (t b0 • pauli k b0) := by
    rw [← hsum, smul_smul, inv_mul_cancel₀ h2k, one_smul]
  rw [this, smul_smul, div_eq_inv_mul]

end Horizon
