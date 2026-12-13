module

public import Horizon.Quantum.ApproxBlind
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section

/-!
# Fidelidade de emaranhamento: produto, desfasamento e apagamento

`THEOREM` (ver `docs/MATEMATICA.md`, seção 6.19).

Para um canal com operadores de Kraus `M : ι → Matrix l l ℂ`, a fidelidade de emaranhamento com
entrada maximamente emaranhada é

  `F_e = Σᵢ |Tr Mᵢ|² / l²`        (`entFid`).

Provado aqui, sem `sorry`:

* `entFid_le_one`: `F_e ≤ 1` se `Σ Mᵢ† Mᵢ = 1` (Cauchy–Schwarz em Hilbert–Schmidt);
* `entFid_kron`: **fatoração** `F_e(Φ ⊗ Ψ) = F_e(Φ) · F_e(Ψ)` (Kraus `Aᵢ ⊗ Bⱼ`);
* `one_div_card_le_entFid`: desfasamento completo em `m` setores (projetores com `Σ Pᵢ = 1`)
  tem `F_e ≥ 1/m`;
* `entFid_dephase`: **igualdade** `F_e = 1/m` quando os setores têm o mesmo traço (mesmo posto);
* `entFid_erase`: apagar e substituir por um estado puro `u` (Kraus `|u⟩⟨i|`) dá `F_e = 1/l²`;
* `entFid_dephase_kron_erase`: **desfasamento ⊗ apagamento** `F_e = 1/(m · l₂²)`.

`entFid_dephase_kron_erase` é a aritmética por trás da fórmula `1 − F_e = 1 − 1/|S|`
(§7.25–7.26): um subgrupo `S` de Paulis lógicos com centro de tamanho `2^c` (desfasamento em
`m = 2^c` setores) e `j` qubits lógicos inteiros (apagamento, `l₂² = 4^j`) dá `|S| = m · l₂²`.

**Notas.** EF3/EF4 (`one_div_card_le_entFid`, `entFid_dephase`) só usam `Σ Pᵢ = 1` (e traços iguais): não exigem que os `Pᵢ` sejam projetores nem hermitianos. `entFid_erase` cobre só reposição de estado **puro** (para estado misto fixo `σ` o valor é o mesmo, `Tr σ / l² = 1/l²`, mas não está formalizado). Algumas hipóteses `Nonempty` são inofensivas/redundantes.

**O que NÃO está provado aqui:** que o canal efetivo de um código estabilizador *é*
desfasamento ⊗ apagamento (decomposição centro/simplética de `S`), nem que o mapa de Petz
atinge essa fidelidade; esta é só a **aritmética** da fidelidade para esses dois canais-modelo.
-/

open Matrix Kronecker

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Horizon

variable {l l' ι κ : Type*} [Fintype l] [DecidableEq l] [Fintype l'] [DecidableEq l']
  [Fintype ι] [Fintype κ]

/-- Fidelidade de emaranhamento (entrada maximamente emaranhada) de um canal de Kraus `M`. -/
noncomputable def entFid (M : ι → Matrix l l ℂ) : ℝ :=
  (∑ i, ‖(M i).trace‖ ^ 2) / (Fintype.card l : ℝ) ^ 2

lemma entFid_nonneg (M : ι → Matrix l l ℂ) : 0 ≤ entFid M := by
  unfold entFid
  positivity

/-- A fidelidade de emaranhamento é multiplicativa sob produto tensorial de canais. -/
theorem entFid_kron (A : ι → Matrix l l ℂ) (B : κ → Matrix l' l' ℂ) :
    entFid (fun p : ι × κ => A p.1 ⊗ₖ B p.2) = entFid A * entFid B := by
  unfold entFid
  rw [Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type]
  simp only [Matrix.trace_kronecker, norm_mul, mul_pow]
  rw [← Finset.sum_mul_sum]
  rw [div_mul_div_comm]

/-- `|Tr M|² ≤ l · Tr(M†M)` (Cauchy–Schwarz com a identidade). -/
lemma norm_trace_sq_le (M : Matrix l l ℂ) :
    ‖M.trace‖ ^ 2 ≤ (Fintype.card l : ℝ) * ‖(Mᴴ * M).trace‖ := by
  have h := norm_trace_conjTranspose_mul_le (1 : Matrix l l ℂ) M
  rw [Matrix.conjTranspose_one, Matrix.one_mul] at h
  have h1 : hsNorm (1 : Matrix l l ℂ) ^ 2 = (Fintype.card l : ℝ) := by
    have := hsNorm_sq_eq_trace (1 : Matrix l l ℂ)
    rw [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.trace_one] at this
    exact_mod_cast this
  have h2 : hsNorm M ^ 2 = ‖(Mᴴ * M).trace‖ := by
    have := hsNorm_sq_eq_trace M
    have h3 : ‖(Mᴴ * M).trace‖ = hsNorm M ^ 2 := by
      rw [← this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact h3.symm
  calc ‖M.trace‖ ^ 2 ≤ (hsNorm (1 : Matrix l l ℂ) * hsNorm M) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = (Fintype.card l : ℝ) * ‖(Mᴴ * M).trace‖ := by
        rw [mul_pow, h1, h2]

/-- `F_e ≤ 1` para um canal que preserva traço (`Σ Mᵢ† Mᵢ = 1`). -/
theorem entFid_le_one [Nonempty l] (M : ι → Matrix l l ℂ) (h : ∑ i, (M i)ᴴ * M i = 1) :
    entFid M ≤ 1 := by
  unfold entFid
  have hc : (0 : ℝ) < (Fintype.card l : ℝ) := by
    exact_mod_cast Fintype.card_pos
  rw [div_le_one (by positivity)]
  have htr : ∑ i, ‖((M i)ᴴ * M i).trace‖ = (Fintype.card l : ℝ) := by
    have hs : ∑ i, ((M i)ᴴ * M i).trace = (Fintype.card l : ℂ) := by
      rw [← Matrix.trace_sum, h, Matrix.trace_one]
    have hnn : ∀ i, ((M i)ᴴ * M i).trace = ((‖((M i)ᴴ * M i).trace‖ : ℝ) : ℂ) := by
      intro i
      have := hsNorm_sq_eq_trace (M i)
      rw [← this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have : ((∑ i, ‖((M i)ᴴ * M i).trace‖ : ℝ) : ℂ) = (Fintype.card l : ℂ) := by
      rw [← hs, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun i _ => (hnn i).symm
    exact_mod_cast this
  calc ∑ i, ‖(M i).trace‖ ^ 2 ≤ ∑ i, (Fintype.card l : ℝ) * ‖((M i)ᴴ * M i).trace‖ :=
        Finset.sum_le_sum fun i _ => norm_trace_sq_le (M i)
    _ = (Fintype.card l : ℝ) * (Fintype.card l : ℝ) := by rw [← Finset.mul_sum, htr]
    _ = (Fintype.card l : ℝ) ^ 2 := by ring

/-- Desfasamento completo em `m` setores: `F_e ≥ 1/m` (só usa `Σ Pᵢ = 1`). -/
theorem one_div_card_le_entFid [Nonempty l] [Nonempty ι] (P : ι → Matrix l l ℂ)
    (hsum : ∑ i, P i = 1) : 1 / (Fintype.card ι : ℝ) ≤ entFid P := by
  unfold entFid
  have hl : (0 : ℝ) < (Fintype.card l : ℝ) := by exact_mod_cast Fintype.card_pos
  have hm : (0 : ℝ) < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have hs : ∑ i, (P i).trace = (Fintype.card l : ℂ) := by
    rw [← Matrix.trace_sum, hsum, Matrix.trace_one]
  have hnorm : (Fintype.card l : ℝ) ≤ ∑ i, ‖(P i).trace‖ := by
    have := norm_sum_le Finset.univ fun i => (P i).trace
    rw [hs] at this
    simpa using this
  have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset ι)) (f := fun i => ‖(P i).trace‖)
  simp only [Finset.card_univ] at hcs
  rw [div_le_div_iff₀ hm (by positivity)]
  have h1 : (Fintype.card l : ℝ) ^ 2 ≤ (∑ i, ‖(P i).trace‖) ^ 2 :=
    pow_le_pow_left₀ hl.le hnorm 2
  nlinarith

/-- Desfasamento completo em `m` setores de **mesmo traço** (mesmo posto): `F_e = 1/m`. -/
theorem entFid_dephase [Nonempty l] [Nonempty ι] (P : ι → Matrix l l ℂ) (hsum : ∑ i, P i = 1)
    (htr : ∀ i j, (P i).trace = (P j).trace) : entFid P = 1 / (Fintype.card ι : ℝ) := by
  unfold entFid
  have hl : (0 : ℝ) < (Fintype.card l : ℝ) := by exact_mod_cast Fintype.card_pos
  have hm : (0 : ℝ) < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  obtain ⟨i0⟩ := ‹Nonempty ι›
  have hs : (Fintype.card ι : ℂ) * (P i0).trace = (Fintype.card l : ℂ) := by
    rw [← Matrix.trace_one (n := l) (R := ℂ), ← hsum, Matrix.trace_sum]
    rw [Finset.sum_congr rfl fun i _ => htr i i0]
    simp
  have hn : (Fintype.card ι : ℝ) * ‖(P i0).trace‖ = (Fintype.card l : ℝ) := by
    have := congrArg norm hs
    rw [norm_mul] at this
    simpa using this
  have ht : ‖(P i0).trace‖ = (Fintype.card l : ℝ) / (Fintype.card ι : ℝ) := by
    field_simp
    linarith
  rw [Finset.sum_congr rfl fun i _ => by rw [htr i i0]]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ht]
  field_simp

/-- Apagar e substituir por um estado puro `u` (`‖u‖ = 1`): Kraus `|u⟩⟨i|`, `F_e = 1/l²`. -/
theorem entFid_erase [Nonempty l] (u : l → ℂ) (hu : ∑ a, ‖u a‖ ^ 2 = 1) :
    entFid (fun i : l => (Matrix.of fun a b => if b = i then u a else 0 : Matrix l l ℂ))
      = 1 / (Fintype.card l : ℝ) ^ 2 := by
  unfold entFid
  have : ∀ i : l, (Matrix.of fun a b => if b = i then u a else 0 : Matrix l l ℂ).trace = u i := by
    intro i
    simp [Matrix.trace, Matrix.diag]
  simp only [this, hu]

/-- Desfasamento (em `m` setores de mesmo posto, em `l`) ⊗ apagamento (em `l'`):
`F_e = 1 / (m · l'²)` — o esqueleto de `1 − F_e = 1 − 1/|S|` (§7.26). -/
theorem entFid_dephase_kron_erase [Nonempty l] [Nonempty l'] [Nonempty ι]
    (P : ι → Matrix l l ℂ) (hsum : ∑ i, P i = 1) (htr : ∀ i j, (P i).trace = (P j).trace)
    (u : l' → ℂ) (hu : ∑ a, ‖u a‖ ^ 2 = 1) :
    entFid (fun p : ι × l' =>
        P p.1 ⊗ₖ (Matrix.of fun a b => if b = p.2 then u a else 0 : Matrix l' l' ℂ))
      = 1 / ((Fintype.card ι : ℝ) * (Fintype.card l' : ℝ) ^ 2) := by
  have h := entFid_kron P (fun i : l' => (Matrix.of fun a b => if b = i then u a else 0 : Matrix l' l' ℂ))
  rw [h, entFid_dephase P hsum htr, entFid_erase u hu]
  have hm : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hl : (Fintype.card l' : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

end Horizon

#print axioms Horizon.entFid_kron
#print axioms Horizon.entFid_le_one
#print axioms Horizon.one_div_card_le_entFid
#print axioms Horizon.entFid_dephase
#print axioms Horizon.entFid_erase
#print axioms Horizon.entFid_dephase_kron_erase
