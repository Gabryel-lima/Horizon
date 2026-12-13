module

public import Horizon.Codes.HPBase

@[expose] public section

/-!
# Cliffords em `N` qubits como `U` do código HP (seção 6.29)

`IsCl W`: `W` normaliza os Paulis (`W P_p = c P_q W`), a definição usual de Clifford.
`PChart r e N`: identificação `R ⊗ E ≃ N` qubits que leva `Q_g` em `P_{lab g}`.
Teorema: um Clifford unitário `W` em `N` qubits dá `U = W` reindexada com as hipóteses de
`entFid_hp_clifford`.
-/

open Matrix Kronecker

namespace Horizon

/-- `W` normaliza o grupo de Pauli (a menos de escalar) em `N` qubits. -/
def IsCl {N : ℕ} (W : Matrix (Fin N → ZMod 2) (Fin N → ZMod 2) ℂ) : Prop :=
  ∀ p : PauliVec N, ∃ (q : PauliVec N) (c : ℂ), W * pauli N p = c • (pauli N q * W)

/-- Carta: `R ⊗ E ≃ N` qubits com `Q_g = P_{lab g}` reindexado. -/
structure PChart (r e N : ℕ) where
  eqv : ((Fin r → ZMod 2) × (Fin e → ZMod 2)) ≃ (Fin N → ZMod 2)
  lab : PhysVec r e → PauliVec N
  lab_surj : Function.Surjective lab
  Qm_eq : ∀ g, Qm g = (pauli N (lab g)).submatrix eqv eqv

theorem isCl_hCl {r e r0 e0 N : ℕ} (cO : PChart r e N) (cI : PChart r0 e0 N)
    (W : Matrix (Fin N → ZMod 2) (Fin N → ZMod 2) ℂ) (hW : IsCl W) (g0 : PhysVec r0 e0) :
    ∃ (g : PhysVec r e) (c : ℂ),
      W.submatrix cO.eqv cI.eqv * Qm g0 = c • (Qm g * W.submatrix cO.eqv cI.eqv) := by
  obtain ⟨q, c, h⟩ := hW (cI.lab g0)
  obtain ⟨g, rfl⟩ := cO.lab_surj q
  refine ⟨g, c, ?_⟩
  rw [cI.Qm_eq, cO.Qm_eq, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, h]
  ext x y
  simp [Matrix.submatrix_apply]

theorem isCl_unitary {r e r0 e0 N : ℕ} (cO : PChart r e N) (cI : PChart r0 e0 N)
    (W : Matrix (Fin N → ZMod 2) (Fin N → ZMod 2) ℂ) (h1 : Wᴴ * W = 1) (h2 : W * Wᴴ = 1) :
    (W.submatrix cO.eqv cI.eqv)ᴴ * W.submatrix cO.eqv cI.eqv = 1 ∧
    W.submatrix cO.eqv cI.eqv * (W.submatrix cO.eqv cI.eqv)ᴴ = 1 := by
  constructor
  · rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, h1, Matrix.submatrix_one_equiv]
  · rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, h2, Matrix.submatrix_one_equiv]

namespace IsCl

variable {N : ℕ}

lemma one : IsCl (1 : Matrix (Fin N → ZMod 2) (Fin N → ZMod 2) ℂ) :=
  fun p => ⟨p, 1, by simp⟩

lemma mul {W1 W2 : Matrix (Fin N → ZMod 2) (Fin N → ZMod 2) ℂ} (h1 : IsCl W1) (h2 : IsCl W2) :
    IsCl (W1 * W2) := by
  intro p
  obtain ⟨q, c, h⟩ := h2 p
  obtain ⟨q', c', h'⟩ := h1 q
  refine ⟨q', c * c', ?_⟩
  rw [Matrix.mul_assoc, h, Matrix.mul_smul, ← Matrix.mul_assoc, h', Matrix.smul_mul, smul_smul,
    Matrix.mul_assoc, mul_comm]

lemma pauli (a : PauliVec N) : IsCl (pauli N a) :=
  fun p => ⟨p, sg (sympForm N a p), pauli_comm a p⟩

end IsCl

/-- Matriz de permutação de um automorfismo linear `L` de `𝔽₂ᴺ` (CNOT, permutações de qubits). -/
def permMat {N : ℕ} (L : (Fin N → ZMod 2) ≃ₗ[ZMod 2] (Fin N → ZMod 2)) :
    Matrix (Fin N → ZMod 2) (Fin N → ZMod 2) ℂ :=
  fun i j => if i = L j then 1 else 0

lemma permMat_unitary {N : ℕ} (L : (Fin N → ZMod 2) ≃ₗ[ZMod 2] (Fin N → ZMod 2)) :
    (permMat L)ᴴ * permMat L = 1 ∧ permMat L * (permMat L)ᴴ = 1 := by
  have h1 : (permMat L)ᴴ * permMat L = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, permMat, Matrix.one_apply,
      apply_ite star, star_one, star_zero]
    simp [L.injective.eq_iff, eq_comm]
  exact ⟨h1, mul_eq_one_comm.mp h1⟩

lemma exists_dual {N : ℕ} (L : (Fin N → ZMod 2) ≃ₗ[ZMod 2] (Fin N → ZMod 2))
    (z : Fin N → ZMod 2) : ∃ z' : Fin N → ZMod 2, ∀ j, z' ⬝ᵥ L j = z ⬝ᵥ j := by
  refine ⟨fun t => z ⬝ᵥ L.symm (Pi.single t 1), fun j => ?_⟩
  have hj : L j = ∑ t, L j t • (Pi.single t (1 : ZMod 2) : Fin N → ZMod 2) := by
    funext u; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [← L.symm_apply_apply j, hj]
  simp only [map_sum, map_smul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun t _ => ?_
  ring

lemma permMat_isCl {N : ℕ} (L : (Fin N → ZMod 2) ≃ₗ[ZMod 2] (Fin N → ZMod 2)) :
    IsCl (permMat L) := by
  intro p
  obtain ⟨z', hz'⟩ := exists_dual L p.2
  refine ⟨(L p.1, z'), 1, ?_⟩
  ext i j
  have e1 : (permMat L * pauli N p) i j = if L.symm i = j + p.1 then chi N p.2 j else 0 := by
    simp only [Matrix.mul_apply, permMat]
    simp_rw [show ∀ k, (i = L k) ↔ (L.symm i = k) from fun k => L.symm_apply_eq.symm]
    simp [pauli]
  have e2 : (pauli N (L p.1, z') * permMat L) i j
      = if i = L j + L p.1 then chi N z' (L j) else 0 := by
    simp only [Matrix.mul_apply, permMat, pauli, mul_ite, mul_one, mul_zero]
    simp
  have e3 : chi N z' (L j) = chi N p.2 j := by
    rw [chi_eq_sg, chi_eq_sg, hz']
  rw [Matrix.smul_apply, e1, e2, e3, one_smul, ← map_add]
  simp [L.symm_apply_eq, eq_comm]

lemma zmod2_cases (u : ZMod 2) : u = 0 ∨ u = 1 := by fin_cases u <;> simp [ZMod]

lemma chi_single {N : ℕ} (t : Fin N) (j : Fin N → ZMod 2) :
    chi N (Pi.single t 1) j = sg (j t) := by
  rw [chi_eq_sg, single_dotProduct, one_mul]

/-- Porta de fase `S_t = diag(i^{j_t})`. -/
noncomputable def sGate {N : ℕ} (t : Fin N) : Matrix (Fin N → ZMod 2) (Fin N → ZMod 2) ℂ :=
  Matrix.diagonal fun j => if j t = 1 then Complex.I else 1

lemma sGate_unitary {N : ℕ} (t : Fin N) :
    (sGate t)ᴴ * sGate t = 1 ∧ sGate t * (sGate t)ᴴ = 1 := by
  have h1 : (sGate t)ᴴ * sGate t = 1 := by
    unfold sGate
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext j
    by_cases h : j t = 1 <;> simp [h, Complex.conj_I]
  exact ⟨h1, mul_eq_one_comm.mp h1⟩

lemma sGate_isCl {N : ℕ} (t : Fin N) : IsCl (sGate t) := by
  intro p
  refine ⟨(p.1, p.2 + p.1 t • Pi.single t 1), if p.1 t = 1 then Complex.I else 1, ?_⟩
  ext i j
  simp only [sGate, Matrix.diagonal_mul, Matrix.mul_diagonal, pauli, Matrix.smul_apply,
    smul_eq_mul]
  by_cases hij : i = j + p.1
  · subst hij
    simp only [if_true, chi_add_left]
    rcases zmod2_cases (p.1 t) with hx | hx <;> rcases zmod2_cases (j t) with hj | hj <;>
      simp [hx, hj, chi_single, chi_zero_left, sg, Pi.add_apply] <;> (try ring_nf) <;> (try simp [Complex.I_sq]) <;> (try ring_nf)
  · simp [hij]

/-- `i` e `j` coincidem fora do qubit `t`. -/
def Agree {N : ℕ} (t : Fin N) (i j : Fin N → ZMod 2) : Prop := ∀ s, s ≠ t → i s = j s

noncomputable def c0 : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)

lemma c0_mul_c0 : c0 * c0 = 1 / 2 := by
  unfold c0
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
  push_cast; ring

open Classical in
/-- Porta de Hadamard no qubit `t`. -/
noncomputable def hGate {N : ℕ} (t : Fin N) : Matrix (Fin N → ZMod 2) (Fin N → ZMod 2) ℂ :=
  fun i j => if Agree t i j then c0 * sg (i t * j t) else 0

lemma dot_update {N : ℕ} (z y : Fin N → ZMod 2) (t : Fin N) (a : ZMod 2) :
    Function.update z t a ⬝ᵥ y = z ⬝ᵥ y + (a + z t) * y t := by
  have : Function.update z t a = z + Pi.single t (a + z t) := by
    funext s
    by_cases h : s = t
    · subst h
      have key : ∀ u v : ZMod 2, u = v + (u + v) := by decide
      simpa using key a (z s)
    · simp [h]
  rw [this, add_dotProduct, single_dotProduct]

open Classical in
lemma sum_agree {N : ℕ} (t : Fin N) (i : Fin N → ZMod 2) (F : (Fin N → ZMod 2) → ℂ) :
    ∑ k, (if Agree t i k then F k else 0) = ∑ u : ZMod 2, F (Function.update i t u) := by
  classical
  rw [← Finset.sum_filter]
  have hset : (Finset.univ.filter fun k => Agree t i k)
      = Finset.univ.image (fun u : ZMod 2 => Function.update i t u) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h
      refine ⟨k t, funext fun s => ?_⟩
      by_cases hs : s = t
      · subst hs; simp
      · simp [Function.update_of_ne hs, h s hs]
    · rintro ⟨u, rfl⟩ s hs
      simp [Function.update_of_ne hs]
  rw [hset, Finset.sum_image]
  intro u _ v _ h
  have := congrFun h t
  simpa using this

lemma agree_symm {N : ℕ} {t : Fin N} {i j : Fin N → ZMod 2} : Agree t i j ↔ Agree t j i :=
  ⟨fun h s hs => (h s hs).symm, fun h s hs => (h s hs).symm⟩

lemma star_sg (u : ZMod 2) : star (sg u) = sg u := by
  rcases zmod2_cases u with rfl | rfl <;> simp [sg]

lemma star_c0 : star c0 = c0 := by simp [c0]

open Classical in
lemma hGate_unitary {N : ℕ} (t : Fin N) :
    (hGate t)ᴴ * hGate t = 1 ∧ hGate t * (hGate t)ᴴ = 1 := by
  have h1 : (hGate t)ᴴ * hGate t = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hGate, Matrix.one_apply]
    have step : ∀ k : Fin N → ZMod 2,
        star (if Agree t k i then c0 * sg (k t * i t) else 0) *
          (if Agree t k j then c0 * sg (k t * j t) else 0)
        = if Agree t i k then (if Agree t k j then c0 * c0 * (sg (k t * i t) * sg (k t * j t))
            else 0) else 0 := by
      intro k
      by_cases h1 : Agree t i k
      · have h1' : Agree t k i := agree_symm.mp h1
        by_cases h2 : Agree t k j <;> simp [h1, h1', h2, star_c0, star_sg] <;> ring
      · have h1' : ¬ Agree t k i := fun h => h1 (agree_symm.mp h)
        simp [h1, h1']
    simp_rw [step]
    rw [sum_agree]
    by_cases hij : i = j
    · subst hij
      have hA : ∀ u : ZMod 2, Agree t (Function.update i t u) i := fun u s hs => by
        simp [Function.update_of_ne hs]
      simp only [hA, if_true, Function.update_self, c0_mul_c0, if_true]
      rcases zmod2_cases (i t) with h | h <;>
        simp [ZMod, Fin.sum_univ_succ, sg, h] <;> norm_num
    · by_cases hA : Agree t i j
      · have hne : i t ≠ j t := fun h => hij (funext fun s => by
          by_cases hs : s = t
          · subst hs; exact h
          · exact hA s hs)
        have hB : ∀ u : ZMod 2, Agree t (Function.update i t u) j := fun u s hs => by
          simp [Function.update_of_ne hs, hA s hs]
        simp only [hB, if_true, Function.update_self, c0_mul_c0, if_neg hij]
        rcases zmod2_cases (i t) with h | h <;> rcases zmod2_cases (j t) with h' | h' <;>
          simp_all [ZMod, Fin.sum_univ_succ, sg]
      · have hB : ∀ u : ZMod 2, ¬ Agree t (Function.update i t u) j := fun u h => hA (fun s hs => by
          have := h s hs
          simpa [Function.update_of_ne hs] using this)
        simp [hB, hij]
  exact ⟨h1, mul_eq_one_comm.mp h1⟩

lemma phase_id (a b α β w : ZMod 2) :
    sg (α * (β + a)) * sg w
      = sg (a * b) * (sg (w + b * (α + b + β) + (a + b) * (α + b)) * sg ((α + b) * β)) := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    rcases zmod2_cases α with rfl | rfl <;> rcases zmod2_cases β with rfl | rfl <;>
    rcases zmod2_cases w with rfl | rfl <;> simp [sg, ZMod] <;> decide

open Classical in
lemma hGate_isCl {N : ℕ} (t : Fin N) : IsCl (hGate t) := by
  intro p
  refine ⟨(Function.update p.1 t (p.2 t), Function.update p.2 t (p.1 t)), sg (p.1 t * p.2 t), ?_⟩
  ext i j
  have L : (hGate t * pauli N p) i j
      = (if Agree t i (j + p.1) then c0 * sg (i t * (j + p.1) t) else 0) * chi N p.2 j := by
    simp only [Matrix.mul_apply, hGate, pauli, mul_ite, mul_zero]
    simp
  have R : (pauli N (Function.update p.1 t (p.2 t), Function.update p.2 t (p.1 t)) * hGate t) i j
      = chi N (Function.update p.2 t (p.1 t)) (i + Function.update p.1 t (p.2 t)) *
        (if Agree t (i + Function.update p.1 t (p.2 t)) j then
          c0 * sg ((i + Function.update p.1 t (p.2 t)) t * j t) else 0) := by
    simp only [Matrix.mul_apply, hGate, pauli]
    simp_rw [show ∀ k, (i = k + Function.update p.1 t (p.2 t)) ↔
      (k = i + Function.update p.1 t (p.2 t)) from fun k => eq_add_symm_fn k i _]
    rw [Finset.sum_eq_single (i + Function.update p.1 t (p.2 t))]
    · simp
    · intro x _ hx
      simp [hx]
    · simp
  rw [L, Matrix.smul_apply, R, smul_eq_mul]
  have key : ∀ a b c : ZMod 2, a = b + c → a + c = b := by decide
  have hAA : Agree t i (j + p.1) ↔ Agree t (i + Function.update p.1 t (p.2 t)) j := by
    constructor
    · intro h s hs
      have := h s hs
      simp only [Pi.add_apply, Function.update_of_ne hs] at this ⊢
      exact key _ _ _ this
    · intro h s hs
      have := h s hs
      simp only [Pi.add_apply, Function.update_of_ne hs] at this ⊢
      revert this; generalize i s = u; generalize j s = v; generalize p.1 s = w
      revert u v w; decide
  by_cases hA : Agree t i (j + p.1)
  · have hA' := hAA.mp hA
    have hy : i + Function.update p.1 t (p.2 t) = j + Pi.single t (i t + p.2 t + j t) := by
      funext s
      by_cases hs : s = t
      · subst hs
        simp only [Pi.add_apply, Function.update_self, Pi.single_eq_same]
        have key2 : ∀ u v w : ZMod 2, u + v = w + (u + v + w) := by decide
        exact key2 _ _ _
      · simp only [Pi.add_apply, Function.update_of_ne hs, Pi.single_eq_of_ne hs, add_zero]
        exact key _ _ _ (hA s hs)
    rw [if_pos hA, if_pos hA', chi_eq_sg, chi_eq_sg, dot_update, hy]
    simp only [Pi.add_apply, Pi.single_eq_same, dotProduct_add, dotProduct_single]
    have := phase_id (p.1 t) (p.2 t) (i t) (j t) (p.2 ⬝ᵥ j)
    have e1 : j t + (i t + p.2 t + j t) = i t + p.2 t := by
      have key3 : ∀ u v w : ZMod 2, w + (u + v + w) = u + v := by decide
      exact key3 _ _ _
    rw [e1]
    linear_combination c0 * this
  · rw [if_neg hA, if_neg (fun h => hA (hAA.mpr h))]; simp

/-- CNOT (controle `s`, alvo `t`, `s ≠ t`) como automorfismo linear de `𝔽₂ᴺ`. -/
def cnotEquiv {N : ℕ} (s t : Fin N) (hst : s ≠ t) :
    (Fin N → ZMod 2) ≃ₗ[ZMod 2] (Fin N → ZMod 2) :=
  let f : (Fin N → ZMod 2) →ₗ[ZMod 2] (Fin N → ZMod 2) :=
    LinearMap.id + (LinearMap.proj s : (Fin N → ZMod 2) →ₗ[ZMod 2] ZMod 2).smulRight
      (Pi.single t (1 : ZMod 2))
  have hff : ∀ x, f (f x) = x := by
    intro x
    funext u
    simp only [f, LinearMap.add_apply, LinearMap.id_apply, LinearMap.smulRight_apply,
      LinearMap.proj_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 : (x + x s • (Pi.single t (1 : ZMod 2) : Fin N → ZMod 2)) s = x s := by
      simp [Pi.single_eq_of_ne hst]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1
    rw [h1]
    have key : ∀ a b : ZMod 2, a + b + b = a := by decide
    by_cases hu : u = t
    · subst hu; simp [key]
    · simp [Pi.single_eq_of_ne hu]
  LinearEquiv.ofLinear f f (LinearMap.ext fun x => by simpa using hff x)
    (LinearMap.ext fun x => by simpa using hff x)

/-- Portas do conjunto `{H, S, CNOT}` em `N` qubits. -/
inductive Gate (N : ℕ)
  | H (t : Fin N)
  | S (t : Fin N)
  | CNOT (s t : Fin N) (h : s ≠ t)

noncomputable def Gate.mat {N : ℕ} : Gate N → Matrix (Fin N → ZMod 2) (Fin N → ZMod 2) ℂ
  | .H t => hGate t
  | .S t => sGate t
  | .CNOT s t h => permMat (cnotEquiv s t h)

/-- Matriz de um circuito (produto das portas). -/
noncomputable def circMat {N : ℕ} (l : List (Gate N)) :
    Matrix (Fin N → ZMod 2) (Fin N → ZMod 2) ℂ := (l.map Gate.mat).prod

/-- **Todo circuito de `H`, `S`, `CNOT` é unitário e Clifford.** -/
theorem circMat_clifford {N : ℕ} (l : List (Gate N)) :
    (circMat l)ᴴ * circMat l = 1 ∧ circMat l * (circMat l)ᴴ = 1 ∧ IsCl (circMat l) := by
  induction l with
  | nil => simp [circMat, IsCl.one]
  | cons g l ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have hg : (g.mat)ᴴ * g.mat = 1 ∧ g.mat * (g.mat)ᴴ = 1 ∧ IsCl g.mat := by
      cases g with
      | H t => exact ⟨(hGate_unitary t).1, (hGate_unitary t).2, hGate_isCl t⟩
      | S t => exact ⟨(sGate_unitary t).1, (sGate_unitary t).2, sGate_isCl t⟩
      | CNOT s t h =>
        exact ⟨(permMat_unitary _).1, (permMat_unitary _).2, permMat_isCl _⟩
    obtain ⟨g1, g2, g3⟩ := hg
    have e : circMat (g :: l) = g.mat * circMat l := by simp [circMat]
    rw [e]
    refine ⟨?_, ?_, g3.mul h3⟩
    · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (g.mat)ᴴ, g1,
        Matrix.one_mul, h1]
    · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (circMat l), h2,
        Matrix.one_mul, g2]

/-- Carta canônica: `R` nos primeiros `r` qubits e `E` nos `e` seguintes (concatenação). -/
def appChart (r e : ℕ) : PChart r e (r + e) where
  eqv := Fin.appendEquiv r e
  lab := fun g => appP g.1 g.2
  lab_surj := by
    intro p
    refine ⟨((fun t => p.1 (Fin.castAdd e t), fun t => p.2 (Fin.castAdd e t)),
      (fun t => p.1 (Fin.natAdd r t), fun t => p.2 (Fin.natAdd r t))), ?_⟩
    unfold appP
    ext1
    · exact Fin.append_castAdd_natAdd
    · exact Fin.append_castAdd_natAdd
  Qm_eq := by
    intro g
    ext ⟨ρ, ε⟩ ⟨ρ', ε'⟩
    simp only [Qm, Matrix.kroneckerMap_apply, Matrix.submatrix_apply]
    rw [show (Fin.appendEquiv r e) (ρ, ε) = Fin.append ρ ε from rfl,
      show (Fin.appendEquiv r e) (ρ', ε') = Fin.append ρ' ε' from rfl, pauli_append]

lemma chart_exists {r e N : ℕ} (h : r + e = N) : Nonempty (PChart r e N) := by
  subst h; exact ⟨appChart r e⟩

/-- **H17 para HP–Clifford (forma final).** Qualquer Clifford unitário `W` em `n = n_B + (n_B+k)`
qubits (a saída `(R_e, W(m,B))`, regrupada em `R ⊗ E`, `r + e = n`) dá `F_e = 1/|S|`. -/
theorem entFid_hp_cliffordN {nB k r e : ℕ} (h : r + e = nB + (nB + k))
    (W : Matrix (Fin (nB + (nB + k)) → ZMod 2) (Fin (nB + (nB + k)) → ZMod 2) ℂ)
    (h1 : Wᴴ * W = 1) (h2 : W * Wᴴ = 1) (hW : IsCl W) :
    ∃ cO : PChart r e (nB + (nB + k)),
      ∀ {S : Matrix (Fin r → ZMod 2) (Fin r → ZMod 2) ℂ},
        IsPinvSqrt (krausMap (kraus (W.submatrix cO.eqv (appChart nB (nB + k)).eqv * hpV0 nB k))
          ((1 : Matrix (Fin k → ZMod 2) (Fin k → ZMod 2) ℂ) * 1)) S →
        entFid (fun x : (Fin e → ZMod 2) × (Fin e → ZMod 2) =>
          petzM (kraus (W.submatrix cO.eqv (appChart nB (nB + k)).eqv * hpV0 nB k)) 1 S x.1 *
            kraus (W.submatrix cO.eqv (appChart nB (nB + k)).eqv * hpV0 nB k) x.2)
        = 1 / (Nat.card ((hpBase nB k).mapClifford (W.submatrix cO.eqv (appChart nB (nB + k)).eqv)
            (isCl_unitary cO (appChart nB (nB + k)) W h1 h2).1
            (isCl_unitary cO (appChart nB (nB + k)) W h1 h2).2
            (isCl_hCl cO (appChart nB (nB + k)) W hW)).Ssub : ℝ) := by
  obtain ⟨cO⟩ := chart_exists h
  refine ⟨cO, fun hS => ?_⟩
  exact entFid_hp_clifford _ (isCl_unitary cO (appChart nB (nB + k)) W h1 h2).1
    (isCl_unitary cO (appChart nB (nB + k)) W h1 h2).2
    (isCl_hCl cO (appChart nB (nB + k)) W hW) hS

/-- **H17 para circuitos HP de `{H, S, CNOT}`.** `V = (𝟙_{R_e} ⊗ W) V₀` (mais regrupamento
`R ⊗ E`), `W` = circuito de `H`, `S`, `CNOT` em `n_B + (n_B+k)` qubits: `F_e = 1/|S|`. -/
theorem entFid_hp_circuit {nB k r e : ℕ} (h : r + e = nB + (nB + k))
    (l : List (Gate (nB + (nB + k)))) :
    ∃ cO : PChart r e (nB + (nB + k)),
      ∀ {S : Matrix (Fin r → ZMod 2) (Fin r → ZMod 2) ℂ},
        IsPinvSqrt (krausMap (kraus ((circMat l).submatrix cO.eqv (appChart nB (nB + k)).eqv *
            hpV0 nB k)) ((1 : Matrix (Fin k → ZMod 2) (Fin k → ZMod 2) ℂ) * 1)) S →
        entFid (fun x : (Fin e → ZMod 2) × (Fin e → ZMod 2) =>
          petzM (kraus ((circMat l).submatrix cO.eqv (appChart nB (nB + k)).eqv * hpV0 nB k))
            1 S x.1 * kraus ((circMat l).submatrix cO.eqv (appChart nB (nB + k)).eqv *
              hpV0 nB k) x.2)
        = 1 / (Nat.card ((hpBase nB k).mapClifford
            ((circMat l).submatrix cO.eqv (appChart nB (nB + k)).eqv)
            (isCl_unitary cO (appChart nB (nB + k)) _ (circMat_clifford l).1
              (circMat_clifford l).2.1).1
            (isCl_unitary cO (appChart nB (nB + k)) _ (circMat_clifford l).1
              (circMat_clifford l).2.1).2
            (isCl_hCl cO (appChart nB (nB + k)) _ (circMat_clifford l).2.2)).Ssub : ℝ) :=
  entFid_hp_cliffordN h (circMat l) (circMat_clifford l).1 (circMat_clifford l).2.1
    (circMat_clifford l).2.2

#print axioms entFid_hp_circuit
#print axioms entFid_hp_cliffordN

end Horizon
