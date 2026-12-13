module

public import Horizon.Quantum.ApproxBlind
public import Horizon.Quantum.Recovery
public import Mathlib.Analysis.Matrix.Normed

@[expose] public section

/-!
# Recuperação aproximada pelo canal dual, em norma de Hilbert–Schmidt

`THEOREM` (ver `docs/MATEMATICA.md`, seção 6.14).

Se `V` é `ε`-Knill–Laflamme em HS (`ApproxKL V ω ε`), então o **canal dual** `𝒩†` desfaz `𝒩` até
um fator escalar, com erro explícito:

    ‖ 𝒩†(𝒩(ρ)) − ‖ω‖_F² · ρ ‖_F  ≤  (2 S ε + |E|² ε²) ‖ρ‖_F ,     S = Σ_{a,b} |ω_{ab}| ;

(`dual_recovery_approx'` melhora para `(2 ε ‖ω‖_F + |L|² ε²) ‖ρ‖_F`, sem dependência em `|E|`).

No caso exato (`ε = 0`) é `𝒩†∘𝒩 = ‖ω‖_F² · id` — a recuperação **não precisa** da raiz inversa de
Petz. **O que isto NÃO é:** um recuperador CPTP, nem uma cota em norma de traço, nem uma cota
ótima: as constantes de `dual_recovery_approx` dependem de `|E|` (a versão refinada `dual_recovery_approx'`
depende só de `|L|`); nada foi comparado formalmente com Petz/Uhlmann, e só é útil quando
`|L| ε ≪ ‖ω‖_F`.
-/

open Matrix Kronecker

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Horizon

section HSAlg

variable {m n k : Type*} [Fintype m] [Fintype n] [Fintype k]

lemma hsVec_add (A B : Matrix m n ℂ) : hsVec (A + B) = hsVec A + hsVec B := by
  ext p; simp [hsVec]

lemma hsVec_smul (c : ℂ) (A : Matrix m n ℂ) : hsVec (c • A) = c • hsVec A := by
  ext p; simp [hsVec]

lemma hsVec_sub (A B : Matrix m n ℂ) : hsVec (A - B) = hsVec A - hsVec B := by
  ext p; simp [hsVec]

lemma hsNorm_add_le (A B : Matrix m n ℂ) : hsNorm (A + B) ≤ hsNorm A + hsNorm B := by
  unfold hsNorm; rw [hsVec_add]; exact norm_add_le _ _

lemma hsNorm_smul (c : ℂ) (A : Matrix m n ℂ) : hsNorm (c • A) = ‖c‖ * hsNorm A := by
  unfold hsNorm; rw [hsVec_smul, norm_smul]

lemma hsNorm_sq (A : Matrix m n ℂ) : hsNorm A ^ 2 = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  unfold hsNorm hsVec
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fintype.sum_prod_type]

end HSAlg

section Frob
open scoped Matrix.Norms.Frobenius

variable {m n k : Type*} [Fintype m] [Fintype n] [Fintype k]

lemma hsNorm_eq_frobenius (A : Matrix m n ℂ) : hsNorm A = ‖A‖ := by
  have h1 : ‖A‖ ^ 2 = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
    rw [Matrix.frobenius_norm_def]
    have hnn : 0 ≤ ∑ i, ∑ j, ‖A i j‖ ^ (2 : ℝ) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
    rw [← Real.rpow_natCast, ← Real.rpow_mul hnn]
    norm_num
  have h2 := hsNorm_sq A
  exact (sq_eq_sq₀ (hsNorm_nonneg _) (norm_nonneg _)).mp (h2.trans h1.symm)

lemma hsNorm_mul_le (A : Matrix m n ℂ) (B : Matrix n k ℂ) :
    hsNorm (A * B) ≤ hsNorm A * hsNorm B := by
  rw [hsNorm_eq_frobenius, hsNorm_eq_frobenius, hsNorm_eq_frobenius]
  exact Matrix.frobenius_norm_mul A B

end Frob

section Recovery

variable {l r e : Type*} [Fintype l] [Fintype r] [Fintype e]
  [DecidableEq l] [DecidableEq r] [DecidableEq e]

lemma hsNorm_single (a b : e) : hsNorm (Matrix.single a b (1 : ℂ)) = 1 := by
  have h : hsNorm (Matrix.single a b (1 : ℂ)) ^ 2 = 1 := by
    rw [hsNorm_sq]
    have hij : ∀ i j : e, ‖Matrix.single a b (1 : ℂ) i j‖ ^ 2 = if i = a then (if j = b then 1 else 0) else 0 := by
      intro i j
      by_cases hi : i = a <;> by_cases hj : j = b <;> simp only [Matrix.single_apply] <;> aesop
    simp only [hij]
    rw [Finset.sum_eq_single a]
    · simp
    · intro i _ hi; simp [hi]
    · simp
  have h0 := hsNorm_nonneg (Matrix.single a b (1 : ℂ))
  nlinarith

/-- O canal dual (imagem de Heisenberg) `𝒩†(Y) = Σ_a K_a† Y K_a`. -/
def dualChan (V : Matrix (r × e) l ℂ) (Y : Matrix r r ℂ) : Matrix l l ℂ :=
  ∑ a, (kraus V a)ᴴ * Y * kraus V a

lemma dualChan_chan (V : Matrix (r × e) l ℂ) (ρ : Matrix l l ℂ) :
    dualChan V (chan V ρ) = ∑ a, ∑ b,
      ((kraus V a)ᴴ * kraus V b) * ρ * ((kraus V a)ᴴ * kraus V b)ᴴ := by
  unfold dualChan
  rw [chan_eq_sum_kraus]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]

lemma gram_eq_defect (V : Matrix (r × e) l ℂ) (ω : Matrix e e ℂ) (a b : e) :
    (kraus V a)ᴴ * kraus V b
      = ω b a • (1 : Matrix l l ℂ) + defectKL V ω (Matrix.single a b (1 : ℂ)) := by
  unfold defectKL
  have : (Matrix.single a b (1 : ℂ) * ω).trace = ω b a := by simp [Matrix.trace_single_mul]
  rw [kraus_gram, this]; abel

/-- Uma parcela: `(z·1 + Δ) ρ (z·1 + Δ)† − |z|² ρ`. -/
lemma term_bound (z : ℂ) (Δ ρ : Matrix l l ℂ) {ε : ℝ} (hΔ : hsNorm Δ ≤ ε) :
    hsNorm ((z • (1 : Matrix l l ℂ) + Δ) * ρ * (z • (1 : Matrix l l ℂ) + Δ)ᴴ
        - (z * star z) • ρ) ≤ (2 * ‖z‖ * ε + ε ^ 2) * hsNorm ρ := by
  have hε : 0 ≤ ε := le_trans (hsNorm_nonneg _) hΔ
  have heq : (z • (1 : Matrix l l ℂ) + Δ) * ρ * (z • (1 : Matrix l l ℂ) + Δ)ᴴ - (z * star z) • ρ
      = z • (ρ * Δᴴ) + (star z) • (Δ * ρ) + Δ * ρ * Δᴴ := by
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, smul_smul]
    module
  rw [heq]
  have h1 : hsNorm (z • (ρ * Δᴴ)) ≤ ‖z‖ * ε * hsNorm ρ := by
    rw [hsNorm_smul]
    have := hsNorm_mul_le ρ Δᴴ
    rw [hsNorm_conjTranspose] at this
    calc ‖z‖ * hsNorm (ρ * Δᴴ) ≤ ‖z‖ * (hsNorm ρ * hsNorm Δ) :=
          mul_le_mul_of_nonneg_left this (norm_nonneg _)
      _ ≤ ‖z‖ * (hsNorm ρ * ε) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hΔ (hsNorm_nonneg _)) (norm_nonneg _)
      _ = ‖z‖ * ε * hsNorm ρ := by ring
  have h2 : hsNorm ((star z) • (Δ * ρ)) ≤ ‖z‖ * ε * hsNorm ρ := by
    rw [hsNorm_smul, norm_star]
    have := hsNorm_mul_le Δ ρ
    calc ‖z‖ * hsNorm (Δ * ρ) ≤ ‖z‖ * (hsNorm Δ * hsNorm ρ) :=
          mul_le_mul_of_nonneg_left this (norm_nonneg _)
      _ ≤ ‖z‖ * (ε * hsNorm ρ) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hΔ (hsNorm_nonneg _)) (norm_nonneg _)
      _ = ‖z‖ * ε * hsNorm ρ := by ring
  have h3 : hsNorm (Δ * ρ * Δᴴ) ≤ ε ^ 2 * hsNorm ρ := by
    have a1 := hsNorm_mul_le (Δ * ρ) Δᴴ
    have a2 := hsNorm_mul_le Δ ρ
    rw [hsNorm_conjTranspose] at a1
    have hρ := hsNorm_nonneg ρ
    have hD := hsNorm_nonneg Δ
    calc hsNorm (Δ * ρ * Δᴴ) ≤ hsNorm (Δ * ρ) * hsNorm Δ := a1
      _ ≤ (hsNorm Δ * hsNorm ρ) * hsNorm Δ := mul_le_mul_of_nonneg_right a2 hD
      _ ≤ (ε * hsNorm ρ) * ε := by gcongr
      _ = ε ^ 2 * hsNorm ρ := by ring
  calc hsNorm (z • (ρ * Δᴴ) + (star z) • (Δ * ρ) + Δ * ρ * Δᴴ)
      ≤ hsNorm (z • (ρ * Δᴴ) + (star z) • (Δ * ρ)) + hsNorm (Δ * ρ * Δᴴ) := hsNorm_add_le _ _
    _ ≤ (hsNorm (z • (ρ * Δᴴ)) + hsNorm ((star z) • (Δ * ρ))) + hsNorm (Δ * ρ * Δᴴ) := by
        gcongr; exact hsNorm_add_le _ _
    _ ≤ (‖z‖ * ε * hsNorm ρ + ‖z‖ * ε * hsNorm ρ) + ε ^ 2 * hsNorm ρ := by gcongr
    _ = (2 * ‖z‖ * ε + ε ^ 2) * hsNorm ρ := by ring

lemma hsNorm_zero' {m n : Type*} [Fintype m] [Fintype n] : hsNorm (0 : Matrix m n ℂ) = 0 :=
  hsNorm_eq_zero.mpr rfl

lemma hsNorm_sum_le {m n ι : Type*} [Fintype m] [Fintype n] (s : Finset ι)
    (f : ι → Matrix m n ℂ) : hsNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, hsNorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hsNorm_zero']
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (hsNorm_add_le _ _).trans (by gcongr)

lemma mul_conj_eq (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- `D_KL` é linear: combinação linear finita. -/
lemma defectKL_add (V : Matrix (r × e) l ℂ) (ω Y Y' : Matrix e e ℂ) :
    defectKL V ω (Y + Y') = defectKL V ω Y + defectKL V ω Y' := by
  unfold defectKL
  rw [Matrix.kronecker_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, Matrix.trace_add,
    add_smul]
  abel

lemma defectKL_smul (V : Matrix (r × e) l ℂ) (ω Y : Matrix e e ℂ) (c : ℂ) :
    defectKL V ω (c • Y) = c • defectKL V ω Y := by
  unfold defectKL
  simp [Matrix.kronecker_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_sub,
    smul_smul]

lemma defectKL_zero (V : Matrix (r × e) l ℂ) (ω : Matrix e e ℂ) :
    defectKL V ω 0 = 0 := by
  unfold defectKL; simp

lemma defectKL_sum {ι : Type*} (V : Matrix (r × e) l ℂ) (ω : Matrix e e ℂ) (s : Finset ι)
    (c : ι → ℂ) (Y : ι → Matrix e e ℂ) :
    defectKL V ω (∑ i ∈ s, c i • Y i) = ∑ i ∈ s, c i • defectKL V ω (Y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [defectKL_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, defectKL_add, defectKL_smul, ih]

lemma defectKL_sum_plain {ι : Type*} (V : Matrix (r × e) l ℂ) (ω : Matrix e e ℂ) (s : Finset ι)
    (Y : ι → Matrix e e ℂ) : defectKL V ω (∑ i ∈ s, Y i) = ∑ i ∈ s, defectKL V ω (Y i) := by
  simpa using defectKL_sum V ω s (fun _ => (1 : ℂ)) Y

/-- `ωᴴ = Σ_{a,b} conj(ω_{ba}) · E_{ab}`. -/
lemma conjTranspose_eq_sum_single (ω : Matrix e e ℂ) :
    ωᴴ = ∑ a, ∑ b, star (ω b a) • Matrix.single a b (1 : ℂ) := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, mul_ite,
    mul_one, mul_zero, Matrix.conjTranspose_apply]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  · intro a _ ha; simp [ha]
  · simp

lemma term_expand (z : ℂ) (Δ ρ : Matrix l l ℂ) :
    (z • (1 : Matrix l l ℂ) + Δ) * ρ * (z • (1 : Matrix l l ℂ) + Δ)ᴴ - (z * star z) • ρ
      = z • (ρ * Δᴴ) + (star z) • (Δ * ρ) + Δ * ρ * Δᴴ := by
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
    Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, smul_smul]
  module

/-- Entrada trocada (sem hipótese sobre `ω`): `D_C(E_{mn})_{ab} = D_KL(E_{ba})_{nm}`. -/
lemma defect_entry_swap (V : Matrix (r × e) l ℂ) (ω : Matrix e e ℂ)
    (a b : e) (m n : l) :
    defectC V ω (Matrix.single m n (1 : ℂ)) a b
      = defectKL V ω (Matrix.single b a (1 : ℂ)) n m := by
  have h := defect_adjoint' V ω (Matrix.single a b (1 : ℂ)) (Matrix.single m n (1 : ℂ))
  rw [Matrix.conjTranspose_single, Matrix.trace_single_mul, Matrix.trace_single_mul] at h
  simpa using h

/-- **Parseval nas matrizes-unidade:** `Σ_{ab} ‖D_KL(E_{ab})‖_F² ≤ |L|² ε²` (em vez de `|E|² ε²`). -/
lemma sum_defectKL_sq_le (V : Matrix (r × e) l ℂ) (ω : Matrix e e ℂ) {ε : ℝ}
    (h : ApproxBlind V ω ε) :
    ∑ a, ∑ b, hsNorm (defectKL V ω (Matrix.single a b (1 : ℂ))) ^ 2
      ≤ (Fintype.card l : ℝ) ^ 2 * ε ^ 2 := by
  have h1 : ∀ a b, hsNorm (defectKL V ω (Matrix.single b a (1 : ℂ))) ^ 2
      = ∑ m, ∑ n, ‖defectC V ω (Matrix.single m n (1 : ℂ)) a b‖ ^ 2 := by
    intro a b
    rw [hsNorm_sq, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
    rw [defect_entry_swap V ω a b m n]
  rw [Finset.sum_comm]
  simp only [h1]
  have hswap : ∑ a, ∑ b, ∑ m, ∑ n, ‖defectC V ω (Matrix.single m n (1 : ℂ)) a b‖ ^ 2
      = ∑ m, ∑ n, ∑ a, ∑ b, ‖defectC V ω (Matrix.single m n (1 : ℂ)) a b‖ ^ 2 := by
    calc _ = ∑ a, ∑ m, ∑ b, ∑ n, ‖defectC V ω (Matrix.single m n (1 : ℂ)) a b‖ ^ 2 :=
          Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ m, ∑ a, ∑ b, ∑ n, ‖defectC V ω (Matrix.single m n (1 : ℂ)) a b‖ ^ 2 := Finset.sum_comm
      _ = ∑ m, ∑ a, ∑ n, ∑ b, ‖defectC V ω (Matrix.single m n (1 : ℂ)) a b‖ ^ 2 :=
          Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun m _ => Finset.sum_comm
  rw [hswap]
  have h2 : ∀ m n, ∑ a, ∑ b, ‖defectC V ω (Matrix.single m n (1 : ℂ)) a b‖ ^ 2 ≤ ε ^ 2 := by
    intro m n
    rw [← hsNorm_sq]
    have := h (Matrix.single m n (1 : ℂ))
    rw [hsNorm_single, mul_one] at this
    have h0 := hsNorm_nonneg (defectC V ω (Matrix.single m n (1 : ℂ)))
    nlinarith
  calc _ ≤ ∑ m : l, ∑ n : l, ε ^ 2 :=
        Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun n _ => h2 m n
    _ = _ := by simp [Finset.sum_const, Finset.card_univ]; ring

/-- **Recuperação aproximada pelo canal dual, em HS.** Se `V` é `ε`-Knill–Laflamme (HS) com
resíduo `ω`, então `𝒩†∘𝒩 ≈ ‖ω‖_F² · id`, com erro `(2 S ε + |E|² ε²) ‖ρ‖_F`,
`S = Σ_{ij} |ω_{ij}|`. -/
theorem dual_recovery_approx (V : Matrix (r × e) l ℂ) (ω : Matrix e e ℂ) {ε : ℝ}
    (h : ApproxKL V ω ε) (ρ : Matrix l l ℂ) :
    hsNorm (dualChan V (chan V ρ) - ((hsNorm ω ^ 2 : ℝ) : ℂ) • ρ)
      ≤ (2 * ε * (∑ i, ∑ j, ‖ω i j‖) + (Fintype.card e : ℝ) ^ 2 * ε ^ 2) * hsNorm ρ := by
  have hc : ((hsNorm ω ^ 2 : ℝ) : ℂ) • ρ
      = ∑ a, ∑ b, (ω b a * star (ω b a)) • ρ := by
    rw [hsNorm_sq, Finset.sum_comm (f := fun a b => (ω b a * star (ω b a)) • ρ)]
    simp only [mul_conj_eq, ← Finset.sum_smul]
    push_cast; rfl
  have hsplit : dualChan V (chan V ρ) - ((hsNorm ω ^ 2 : ℝ) : ℂ) • ρ
      = ∑ a, ∑ b, (((kraus V a)ᴴ * kraus V b) * ρ * ((kraus V a)ᴴ * kraus V b)ᴴ
          - (ω b a * star (ω b a)) • ρ) := by
    rw [dualChan_chan, hc]
    simp only [Finset.sum_sub_distrib]
  rw [hsplit]
  have hterm : ∀ a b, hsNorm (((kraus V a)ᴴ * kraus V b) * ρ * ((kraus V a)ᴴ * kraus V b)ᴴ
          - (ω b a * star (ω b a)) • ρ) ≤ (2 * ‖ω b a‖ * ε + ε ^ 2) * hsNorm ρ := by
    intro a b
    rw [gram_eq_defect V ω a b]
    refine term_bound (ω b a) _ ρ ?_
    have := h (Matrix.single a b (1 : ℂ))
    rwa [hsNorm_single, mul_one] at this
  calc _ ≤ ∑ a, hsNorm (∑ b, (((kraus V a)ᴴ * kraus V b) * ρ * ((kraus V a)ᴴ * kraus V b)ᴴ
          - (ω b a * star (ω b a)) • ρ)) := hsNorm_sum_le _ _
    _ ≤ ∑ a, ∑ b, (2 * ‖ω b a‖ * ε + ε ^ 2) * hsNorm ρ :=
        Finset.sum_le_sum fun a _ => (hsNorm_sum_le _ _).trans
          (Finset.sum_le_sum fun b _ => hterm a b)
    _ = _ := by
        rw [Finset.sum_comm (f := fun a b => (2 * ‖ω b a‖ * ε + ε ^ 2) * hsNorm ρ)]
        simp only [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, ← Finset.mul_sum, mul_assoc]
        ring

/-- **Cota com termo linear separado:** com `ε`-KL em HS,
`‖𝒩†𝒩(ρ) − ‖ω‖_F² ρ‖_F ≤ (2 ‖D_KL(ω†)‖_F + |L|² ε²) ‖ρ‖_F`. O termo linear é `δ = ‖D_KL(ω†)‖_F`,
que a hipótese `ε`-KL só limita por `ε‖ω‖_F`, mas que pode ser **muito menor** (numericamente
`~ε²` para Haar). -/
theorem dual_recovery_approx_split (V : Matrix (r × e) l ℂ) (ω : Matrix e e ℂ) {ε : ℝ}
    (hε : 0 ≤ ε) (h : ApproxKL V ω ε) (ρ : Matrix l l ℂ) :
    hsNorm (dualChan V (chan V ρ) - ((hsNorm ω ^ 2 : ℝ) : ℂ) • ρ)
      ≤ (2 * hsNorm (defectKL V ω ωᴴ) + (Fintype.card l : ℝ) ^ 2 * ε ^ 2) * hsNorm ρ := by
  have hB : ApproxBlind V ω ε := (approxBlind_iff_approxKL' V ω hε).mpr h
  set Δ : e → e → Matrix l l ℂ := fun a b => defectKL V ω (Matrix.single a b (1 : ℂ)) with hΔ
  have hc : ((hsNorm ω ^ 2 : ℝ) : ℂ) • ρ
      = ∑ a, ∑ b, (ω b a * star (ω b a)) • ρ := by
    rw [hsNorm_sq, Finset.sum_comm (f := fun a b => (ω b a * star (ω b a)) • ρ)]
    simp only [mul_conj_eq, ← Finset.sum_smul]
    push_cast; rfl
  have hsplit : dualChan V (chan V ρ) - ((hsNorm ω ^ 2 : ℝ) : ℂ) • ρ
      = (ρ * (∑ a, ∑ b, star (ω b a) • Δ a b)ᴴ) + (∑ a, ∑ b, star (ω b a) • Δ a b) * ρ
        + ∑ a, ∑ b, Δ a b * ρ * (Δ a b)ᴴ := by
    have h0 : dualChan V (chan V ρ) - ((hsNorm ω ^ 2 : ℝ) : ℂ) • ρ
        = ∑ a, ∑ b, (((kraus V a)ᴴ * kraus V b) * ρ * ((kraus V a)ᴴ * kraus V b)ᴴ
            - (ω b a * star (ω b a)) • ρ) := by
      rw [dualChan_chan, hc]; simp only [Finset.sum_sub_distrib]
    rw [h0]
    have h1 : ∀ a b, ((kraus V a)ᴴ * kraus V b) * ρ * ((kraus V a)ᴴ * kraus V b)ᴴ
            - (ω b a * star (ω b a)) • ρ
        = ω b a • (ρ * (Δ a b)ᴴ) + star (ω b a) • (Δ a b * ρ) + Δ a b * ρ * (Δ a b)ᴴ := by
      intro a b
      rw [gram_eq_defect V ω a b]
      exact term_expand _ _ _
    simp only [h1, Finset.sum_add_distrib, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul,
      Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, star_star]
  have hD : (∑ a, ∑ b, star (ω b a) • Δ a b) = defectKL V ω ωᴴ := by
    conv_rhs => rw [conjTranspose_eq_sum_single ω]
    rw [defectKL_sum_plain]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [defectKL_sum]
  rw [hsplit, hD]
  have hs1 : hsNorm (ρ * (defectKL V ω ωᴴ)ᴴ) ≤ hsNorm (defectKL V ω ωᴴ) * hsNorm ρ := by
    have := hsNorm_mul_le ρ (defectKL V ω ωᴴ)ᴴ
    rw [hsNorm_conjTranspose] at this
    calc _ ≤ hsNorm ρ * hsNorm (defectKL V ω ωᴴ) := this
      _ = _ := by ring
  have hs2 : hsNorm (defectKL V ω ωᴴ * ρ) ≤ hsNorm (defectKL V ω ωᴴ) * hsNorm ρ := by
    exact hsNorm_mul_le _ _
  have hs3 : hsNorm (∑ a, ∑ b, Δ a b * ρ * (Δ a b)ᴴ)
      ≤ (Fintype.card l : ℝ) ^ 2 * ε ^ 2 * hsNorm ρ := by
    have hper : ∀ a b, hsNorm (Δ a b * ρ * (Δ a b)ᴴ) ≤ hsNorm (Δ a b) ^ 2 * hsNorm ρ := by
      intro a b
      have a1 := hsNorm_mul_le (Δ a b * ρ) (Δ a b)ᴴ
      have a2 := hsNorm_mul_le (Δ a b) ρ
      rw [hsNorm_conjTranspose] at a1
      have hD0 := hsNorm_nonneg (Δ a b)
      calc _ ≤ hsNorm (Δ a b * ρ) * hsNorm (Δ a b) := a1
        _ ≤ (hsNorm (Δ a b) * hsNorm ρ) * hsNorm (Δ a b) :=
            mul_le_mul_of_nonneg_right a2 hD0
        _ = _ := by ring
    calc _ ≤ ∑ a, hsNorm (∑ b, Δ a b * ρ * (Δ a b)ᴴ) := hsNorm_sum_le _ _
      _ ≤ ∑ a, ∑ b, hsNorm (Δ a b * ρ * (Δ a b)ᴴ) :=
          Finset.sum_le_sum fun a _ => hsNorm_sum_le _ _
      _ ≤ ∑ a, ∑ b, hsNorm (Δ a b) ^ 2 * hsNorm ρ :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hper a b
      _ = (∑ a, ∑ b, hsNorm (Δ a b) ^ 2) * hsNorm ρ := by
          simp only [Finset.sum_mul]
      _ ≤ ((Fintype.card l : ℝ) ^ 2 * ε ^ 2) * hsNorm ρ :=
          mul_le_mul_of_nonneg_right (sum_defectKL_sq_le V ω hB) (hsNorm_nonneg _)
  calc _ ≤ hsNorm (ρ * (defectKL V ω ωᴴ)ᴴ + defectKL V ω ωᴴ * ρ)
        + hsNorm (∑ a, ∑ b, Δ a b * ρ * (Δ a b)ᴴ) := hsNorm_add_le _ _
    _ ≤ (hsNorm (ρ * (defectKL V ω ωᴴ)ᴴ) + hsNorm (defectKL V ω ωᴴ * ρ))
        + hsNorm (∑ a, ∑ b, Δ a b * ρ * (Δ a b)ᴴ) := by
        gcongr; exact hsNorm_add_le _ _
    _ ≤ (hsNorm (defectKL V ω ωᴴ) * hsNorm ρ + hsNorm (defectKL V ω ωᴴ) * hsNorm ρ)
        + (Fintype.card l : ℝ) ^ 2 * ε ^ 2 * hsNorm ρ := by gcongr
    _ = _ := by ring


/-- **Cota refinada (independente de `|E|`, qualquer `ω`):**
`‖𝒩†𝒩(ρ) − ‖ω‖_F² ρ‖_F ≤ (2 ε ‖ω‖_F + |L|² ε²) ‖ρ‖_F`. -/
theorem dual_recovery_approx' (V : Matrix (r × e) l ℂ) (ω : Matrix e e ℂ) {ε : ℝ}
    (hε : 0 ≤ ε) (h : ApproxKL V ω ε) (ρ : Matrix l l ℂ) :
    hsNorm (dualChan V (chan V ρ) - ((hsNorm ω ^ 2 : ℝ) : ℂ) • ρ)
      ≤ (2 * ε * hsNorm ω + (Fintype.card l : ℝ) ^ 2 * ε ^ 2) * hsNorm ρ := by
  have hDn : hsNorm (defectKL V ω ωᴴ) ≤ ε * hsNorm ω := by
    have := h ωᴴ
    rwa [hsNorm_conjTranspose] at this
  refine (dual_recovery_approx_split V ω hε h ρ).trans ?_
  have := hsNorm_nonneg ρ
  nlinarith [hDn]

/-- `ε = 0`: `𝒩†∘𝒩 = ‖ω‖_F² · id` (recuperação exata sem raiz inversa de Petz). -/
theorem dual_recovery_exact (V : Matrix (r × e) l ℂ) (ω : Matrix e e ℂ)
    (h : ApproxKL V ω 0) (ρ : Matrix l l ℂ) :
    dualChan V (chan V ρ) = ((hsNorm ω ^ 2 : ℝ) : ℂ) • ρ := by
  have := dual_recovery_approx V ω h ρ
  simp only [mul_zero, zero_mul, zero_pow two_ne_zero, add_zero, mul_zero, zero_mul] at this
  exact sub_eq_zero.mp (hsNorm_eq_zero.mp (le_antisymm this (hsNorm_nonneg _)))

/-- **Recuperador normalizado:** com `τ = ‖ω‖_F² > 0`,
`‖τ⁻¹ 𝒩†(𝒩(ρ)) − ρ‖_F ≤ ((2 S ε + |E|² ε²)/τ) ‖ρ‖_F`. -/
theorem dual_recovery_scaled (V : Matrix (r × e) l ℂ) (ω : Matrix e e ℂ) {ε : ℝ}
    (h : ApproxKL V ω ε) (hτ : 0 < hsNorm ω ^ 2) (ρ : Matrix l l ℂ) :
    hsNorm ((((hsNorm ω ^ 2 : ℝ) : ℂ)⁻¹) • dualChan V (chan V ρ) - ρ)
      ≤ ((2 * ε * (∑ i, ∑ j, ‖ω i j‖) + (Fintype.card e : ℝ) ^ 2 * ε ^ 2) / hsNorm ω ^ 2)
        * hsNorm ρ := by
  have hne : ((hsNorm ω ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hτ.ne'
  have heq : (((hsNorm ω ^ 2 : ℝ) : ℂ)⁻¹) • dualChan V (chan V ρ) - ρ
      = (((hsNorm ω ^ 2 : ℝ) : ℂ)⁻¹) • (dualChan V (chan V ρ) - ((hsNorm ω ^ 2 : ℝ) : ℂ) • ρ) := by
    rw [smul_sub, smul_smul, inv_mul_cancel₀ hne, one_smul]
  rw [heq, hsNorm_smul]
  have hn : ‖(((hsNorm ω ^ 2 : ℝ) : ℂ)⁻¹)‖ = (hsNorm ω ^ 2)⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hτ.le]
  rw [hn]
  calc (hsNorm ω ^ 2)⁻¹ * hsNorm (dualChan V (chan V ρ) - ((hsNorm ω ^ 2 : ℝ) : ℂ) • ρ)
      ≤ (hsNorm ω ^ 2)⁻¹ * ((2 * ε * (∑ i, ∑ j, ‖ω i j‖)
          + (Fintype.card e : ℝ) ^ 2 * ε ^ 2) * hsNorm ρ) :=
        mul_le_mul_of_nonneg_left (dual_recovery_approx V ω h ρ) (inv_nonneg.mpr hτ.le)
    _ = _ := by field_simp

/-! ### O recuperador dual **não** é, em geral, um canal (não preserva traço) -/

lemma trace_dualChan (V : Matrix (r × e) l ℂ) (X : Matrix r r ℂ) :
    (dualChan V X).trace = (chan V (1 : Matrix l l ℂ) * X).trace := by
  unfold dualChan
  rw [chan_eq_sum_kraus, Matrix.sum_mul, Matrix.trace_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.trace_mul_comm, Matrix.mul_one, Matrix.mul_assoc]

lemma trace_chan_one (V : Matrix (r × e) l ℂ) (hV : Vᴴ * V = 1) :
    (chan V (1 : Matrix l l ℂ)).trace = (Fintype.card l : ℂ) := by
  unfold chan
  rw [trace_traceE, Matrix.mul_one, Matrix.trace_mul_comm, hV]
  simp

/-- **`c·𝒩†` preserva o traço se, e somente se, `c·𝒩(1) = 1`.** (`c·𝒩†` é completamente positivo
por construção — é um mapa de Kraus com operadores `√c·K_a†` — então isto decide se é um canal.) -/
theorem dual_tp_iff (V : Matrix (r × e) l ℂ) (c : ℂ) :
    (∀ X : Matrix r r ℂ, (c • dualChan V X).trace = X.trace) ↔
      c • chan V (1 : Matrix l l ℂ) = 1 := by
  constructor
  · intro h
    apply eq_of_trace_mul_eq
    intro X
    rw [Matrix.mul_one, ← h X, Matrix.trace_smul, trace_dualChan, Matrix.mul_smul,
      Matrix.trace_smul, Matrix.trace_mul_comm]
  · intro h X
    rw [Matrix.trace_smul, trace_dualChan, smul_eq_mul, ← smul_eq_mul, ← Matrix.trace_smul,
      ← Matrix.smul_mul, h, Matrix.one_mul]

/-- **Condição necessária de dimensão:** se `c·𝒩†` preserva o traço (e `V` é isometria), então
`c · |L| = |R|`. Com `c = τ⁻¹`: `|L| = τ |R|`, onde `τ = ‖ω‖_F²`. -/
theorem dual_tp_card (V : Matrix (r × e) l ℂ) (hV : Vᴴ * V = 1) (c : ℂ)
    (h : c • chan V (1 : Matrix l l ℂ) = 1) :
    c * (Fintype.card l : ℂ) = (Fintype.card r : ℂ) := by
  have := congrArg Matrix.trace h
  rwa [Matrix.trace_smul, trace_chan_one V hV, smul_eq_mul, Matrix.trace_one] at this

end Recovery

end Horizon

#print axioms Horizon.dual_recovery_approx
#print axioms Horizon.dual_recovery_approx_split
#print axioms Horizon.dual_recovery_approx'
#print axioms Horizon.dual_tp_iff
#print axioms Horizon.dual_tp_card
#print axioms Horizon.dual_recovery_exact
#print axioms Horizon.dual_recovery_scaled
