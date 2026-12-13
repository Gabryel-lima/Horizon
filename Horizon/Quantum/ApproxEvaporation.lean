module

public import Horizon.Quantum.Evaporation
public import Horizon.Quantum.ApproxRecovery
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section

/-!
# Evaporação com cegueira aproximada (HS)

`THEOREM` (ver `docs/MATEMATICA.md`, seção 6.15).

Se `V` é `ε`-cego em Hilbert–Schmidt, o passo de evaporação `stepV V U` (com `U†U = 1`) é
`(|E|·ε)`-cego com resíduo `ω' = Σ_j K_j ω K_j†`: o defeito evolui pelo **mesmo** canal de
emissão, `D_C' = Σ_j K_j D_C K_j†` (`defectC_step`), e esse canal expande a norma de HS por no
máximo `Σ_j ‖K_j‖_F² = |E|` (`sum_hsNorm_emitK_sq`).

**O que isto NÃO é:** uma cota justa. O fator `|E|` é pessimista (canais *unitais* contraem a
norma de HS; canais gerais podem expandi-la até `√d` em casos extremos); só mostra que a cegueira
aproximada **não é destruída de forma descontrolada** por um passo de evaporação. Não há cota em
norma de traço.
-/

open Matrix Kronecker

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Horizon

variable {l r e r' e' : Type*} [Fintype l] [Fintype r] [Fintype e] [Fintype r'] [Fintype e']
  [DecidableEq l] [DecidableEq r] [DecidableEq e] [DecidableEq r'] [DecidableEq e']

/-- O defeito de cegueira evolui pelo canal de emissão. -/
lemma defectC_step (V : Matrix (r × e) l ℂ) (U : Matrix (r' × e') e ℂ) (ω : Matrix e e ℂ)
    (ρ : Matrix l l ℂ) :
    defectC (stepV V U) (∑ j, emitK U j * ω * (emitK U j)ᴴ) ρ
      = ∑ j, emitK U j * defectC V ω ρ * (emitK U j)ᴴ := by
  unfold defectC
  rw [chanC_step]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Finset.sum_sub_distrib, Finset.smul_sum,
    Matrix.mul_smul, Matrix.smul_mul]

lemma hsNorm_kraus_sum_le {J : Type*} [Fintype J] (K : J → Matrix e' e ℂ) (X : Matrix e e ℂ) :
    hsNorm (∑ j, K j * X * (K j)ᴴ) ≤ (∑ j, hsNorm (K j) ^ 2) * hsNorm X := by
  calc hsNorm (∑ j, K j * X * (K j)ᴴ) ≤ ∑ j, hsNorm (K j * X * (K j)ᴴ) := hsNorm_sum_le _ _
    _ ≤ ∑ j, hsNorm (K j) ^ 2 * hsNorm X := by
        refine Finset.sum_le_sum fun j _ => ?_
        have a1 := hsNorm_mul_le (K j * X) (K j)ᴴ
        have a2 := hsNorm_mul_le (K j) X
        rw [hsNorm_conjTranspose] at a1
        have h0 := hsNorm_nonneg (K j)
        calc hsNorm (K j * X * (K j)ᴴ) ≤ hsNorm (K j * X) * hsNorm (K j) := a1
          _ ≤ (hsNorm (K j) * hsNorm X) * hsNorm (K j) := mul_le_mul_of_nonneg_right a2 h0
          _ = _ := by ring
    _ = _ := by rw [Finset.sum_mul]

/-- `Σ_j ‖K_j‖_F² = |E|` quando `U†U = 1`. -/
lemma sum_hsNorm_emitK_sq {U : Matrix (r' × e') e ℂ} (hU : Uᴴ * U = 1) :
    ∑ j, hsNorm (emitK U j) ^ 2 = (Fintype.card e : ℝ) := by
  have hdiag : ∀ a, ∑ p : r' × e', ‖U p a‖ ^ 2 = 1 := by
    intro a
    have h := congrFun (congrFun hU a) a
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h
    have h' : ((∑ p : r' × e', ‖U p a‖ ^ 2 : ℝ) : ℂ) = 1 := by
      push_cast
      rw [← h]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [mul_comm, mul_conj_eq]; push_cast; ring
    exact_mod_cast h'
  have h1 : ∀ j, hsNorm (emitK U j) ^ 2 = ∑ b, ∑ a, ‖U (j, b) a‖ ^ 2 := by
    intro j; rw [hsNorm_sq]; rfl
  simp only [h1]
  have h2 : ∑ j, ∑ b, ∑ a, ‖U (j, b) a‖ ^ 2 = ∑ p : r' × e', ∑ a, ‖U p a‖ ^ 2 := by
    rw [Fintype.sum_prod_type]
  rw [h2, Finset.sum_comm]
  simp [hdiag]


/-- `K_j X K_j†` é o bloco diagonal `j` de `U X U†`. -/
lemma emitK_conj_eq_block (U : Matrix (r' × e') e ℂ) (X : Matrix e e ℂ) (j : r') :
    emitK U j * X * (emitK U j)ᴴ
      = (U * X * Uᴴ).submatrix (fun b => (j, b)) (fun b => (j, b)) := by
  ext b b'
  simp [emitK, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply]

/-- Conjugar por uma isometria preserva a norma de HS. -/
lemma hsNorm_isometry_conj {U : Matrix (r' × e') e ℂ} (hU : Uᴴ * U = 1) (X : Matrix e e ℂ) :
    hsNorm (U * X * Uᴴ) = hsNorm X := by
  have h : hsNorm (U * X * Uᴴ) ^ 2 = hsNorm X ^ 2 := by
    have h1 := hsNorm_sq_eq_trace (U * X * Uᴴ)
    have h2 := hsNorm_sq_eq_trace X
    have : ((U * X * Uᴴ)ᴴ * (U * X * Uᴴ)).trace = (Xᴴ * X).trace := by
      have e1 : (U * X * Uᴴ)ᴴ * (U * X * Uᴴ) = U * (Xᴴ * X) * Uᴴ := by
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Uᴴ U, hU, Matrix.one_mul]
      rw [e1, Matrix.trace_mul_cycle, ← Matrix.mul_assoc, hU, Matrix.one_mul]
    exact_mod_cast h1.trans (this.trans h2.symm)
  exact (pow_left_inj₀ (hsNorm_nonneg _) (hsNorm_nonneg _) two_ne_zero).mp h

/-- Cota alternativa: o canal de emissão expande a norma de HS por no máximo `√|R'|`
(traço parcial sobre `R'` de `U X U†`). -/
theorem hsNorm_kraus_sum_le_sqrt {U : Matrix (r' × e') e ℂ} (hU : Uᴴ * U = 1) (X : Matrix e e ℂ) :
    hsNorm (∑ j, emitK U j * X * (emitK U j)ᴴ) ≤ Real.sqrt (Fintype.card r') * hsNorm X := by
  set Y := U * X * Uᴴ with hY
  have hb : ∀ j, emitK U j * X * (emitK U j)ᴴ
      = Y.submatrix (fun b => (j, b)) (fun b => (j, b)) := fun j => emitK_conj_eq_block U X j
  simp only [hb]
  have hblocks : ∑ j, hsNorm (Y.submatrix (fun b => (j, b)) (fun b => (j, b))) ^ 2
      ≤ hsNorm Y ^ 2 := by
    simp only [hsNorm_sq, Matrix.submatrix_apply]
    have hR : ∑ p : r' × e', ∑ q : r' × e', ‖Y p q‖ ^ 2
        = ∑ j, ∑ b, ∑ j', ∑ b', ‖Y (j, b) (j', b')‖ ^ 2 := by
      simp only [Fintype.sum_prod_type]
    rw [hR]
    refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun b _ => ?_
    exact Finset.single_le_sum (f := fun j' => ∑ b', ‖Y (j, b) (j', b')‖ ^ 2)
      (fun j' _ => Finset.sum_nonneg fun _ _ => by positivity) (Finset.mem_univ j)
  have h1 := hsNorm_sum_le (Finset.univ : Finset r')
    (fun j => Y.submatrix (fun b => (j, b)) (fun b => (j, b)))
  have h2 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset r'))
    (f := fun j => hsNorm (Y.submatrix (fun b => (j, b)) (fun b => (j, b))))
  rw [hY, hsNorm_isometry_conj hU] at hblocks
  have hn : (0 : ℝ) ≤ Fintype.card r' := Nat.cast_nonneg _
  have hs : 0 ≤ ∑ j : r', hsNorm (Y.submatrix (fun b => (j, b)) (fun b => (j, b))) :=
    Finset.sum_nonneg fun _ _ => hsNorm_nonneg _
  refine (sq_le_sq₀ (hsNorm_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (hsNorm_nonneg _))).mp ?_
  calc hsNorm (∑ j, Y.submatrix (fun b => (j, b)) (fun b => (j, b))) ^ 2
      ≤ (∑ j : r', hsNorm (Y.submatrix (fun b => (j, b)) (fun b => (j, b)))) ^ 2 :=
        pow_le_pow_left₀ (hsNorm_nonneg _) h1 2
    _ ≤ (Fintype.card r' : ℝ) * ∑ j : r', hsNorm (Y.submatrix (fun b => (j, b)) (fun b => (j, b))) ^ 2 := by
        simpa using h2
    _ ≤ (Fintype.card r' : ℝ) * hsNorm X ^ 2 := mul_le_mul_of_nonneg_left hblocks hn
    _ = (Real.sqrt (Fintype.card r') * hsNorm X) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hn]

/-- **A cegueira aproximada (HS) sobrevive a um passo de evaporação**, com a constante degradada
por `|E|`. -/
theorem approxBlind_step {V : Matrix (r × e) l ℂ} {ω : Matrix e e ℂ} {ε : ℝ}
    (h : ApproxBlind V ω ε) {U : Matrix (r' × e') e ℂ} (hU : Uᴴ * U = 1) :
    ApproxBlind (stepV V U) (∑ j, emitK U j * ω * (emitK U j)ᴴ) ((Fintype.card e : ℝ) * ε) := by
  intro ρ
  rw [defectC_step]
  calc _ ≤ (∑ j, hsNorm (emitK U j) ^ 2) * hsNorm (defectC V ω ρ) := hsNorm_kraus_sum_le _ _
    _ = (Fintype.card e : ℝ) * hsNorm (defectC V ω ρ) := by rw [sum_hsNorm_emitK_sq hU]
    _ ≤ (Fintype.card e : ℝ) * (ε * hsNorm ρ) :=
        mul_le_mul_of_nonneg_left (h ρ) (Nat.cast_nonneg _)
    _ = _ := by ring

/-- **Segunda cota**: a constante pode ser `√|R'|` em vez de `|E|` (vale a menor das duas). -/
theorem approxBlind_step_sqrt {V : Matrix (r × e) l ℂ} {ω : Matrix e e ℂ} {ε : ℝ}
    (h : ApproxBlind V ω ε) {U : Matrix (r' × e') e ℂ} (hU : Uᴴ * U = 1) :
    ApproxBlind (stepV V U) (∑ j, emitK U j * ω * (emitK U j)ᴴ)
      (Real.sqrt (Fintype.card r') * ε) := by
  intro ρ
  rw [defectC_step]
  calc _ ≤ Real.sqrt (Fintype.card r') * hsNorm (defectC V ω ρ) :=
        hsNorm_kraus_sum_le_sqrt hU _
    _ ≤ Real.sqrt (Fintype.card r') * (ε * hsNorm ρ) :=
        mul_le_mul_of_nonneg_left (h ρ) (Real.sqrt_nonneg _)
    _ = _ := by ring

/-- Dois passos de emissão: a constante degrada por `|E|·|E'|` (cota grosseira, ver doc 6.15). -/
theorem approxBlind_step_two {r'' e'' : Type*} [Fintype r''] [Fintype e''] [DecidableEq r'']
    [DecidableEq e''] {V : Matrix (r × e) l ℂ} {ω : Matrix e e ℂ} {ε : ℝ}
    (h : ApproxBlind V ω ε) {U : Matrix (r' × e') e ℂ} (hU : Uᴴ * U = 1)
    {U' : Matrix (r'' × e'') e' ℂ} (hU' : U'ᴴ * U' = 1) :
    ApproxBlind (stepV (stepV V U) U')
      (∑ j, emitK U' j * (∑ k, emitK U k * ω * (emitK U k)ᴴ) * (emitK U' j)ᴴ)
      ((Fintype.card e' : ℝ) * ((Fintype.card e : ℝ) * ε)) :=
  approxBlind_step (approxBlind_step h hU) hU'

end Horizon

#print axioms Horizon.approxBlind_step
#print axioms Horizon.approxBlind_step_two
#print axioms Horizon.approxBlind_step_sqrt
