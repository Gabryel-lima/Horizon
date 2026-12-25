module

public import Horizon.Quantum.PhysPauli
public import Horizon.Quantum.PauliExpand
public import Horizon.Quantum.Recovery

@[expose] public section

/-!
# Isometrias estabilizadoras (código de Pauli) e os subgrupos `G'` e `S`

`THEOREM`/definições (ver `docs/MATEMATICA.md`, seção 6.26).

`StabIso k r e`: isometria `V : ℂ^{2^k} → ℂ^{2^r} ⊗ ℂ^{2^e}` tal que

* (isometria) `V† V = 𝟙`;
* (covariância) cada Pauli lógico `P_a` é implementado por um Pauli físico: `V P_a = c · Qm(φ) V`;
* (estabilizadores) existe um conjunto finito `Gs` de Paulis físicos que fixam `V` (a menos de
  escalar) e `V V† = Σ_{g ∈ Gs} coef_g Qm g`.

Definimos `Gp` (todos os rótulos físicos `g` com `Qm g V ∝ V`) e `Ssub` (os Paulis lógicos
`b` com `V P_b = μ · Qm(0,q) V` para algum `q`, isto é, cuja ação é feita só no ambiente `E`),
ambos `Submodule (ZMod 2)`.

**O que NÃO está provado aqui:** que os códigos Hayden–Preskill–Clifford são `StabIso`
(provado em `HPBase`, `HPClifford` e `HPCliffordN`, seções 6.28–6.29); aqui só a estrutura e que `Gp`, `Ssub` são subespaços.
-/

open Matrix Kronecker

namespace Horizon

variable {k r e : ℕ}

/-- Isometria estabilizadora (código de Pauli). -/
structure StabIso (k r e : ℕ) where
  V : Matrix ((Fin r → ZMod 2) × (Fin e → ZMod 2)) (Fin k → ZMod 2) ℂ
  isometry : Vᴴ * V = 1
  cov : ∀ a : PauliVec k, ∃ (φ : PhysVec r e) (c : ℂ), V * pauli k a = c • (Qm φ * V)
  Gs : Finset (PhysVec r e)
  stab : ∀ g ∈ Gs, ∃ ε : ℂ, ε • (Qm g * V) = V
  proj : ∃ coef : PhysVec r e → ℂ, V * Vᴴ = ∑ g ∈ Gs, coef g • Qm g

namespace StabIso

variable (C : StabIso k r e)

lemma V_ne_zero_aux {ε : ℂ} {M : Matrix ((Fin r → ZMod 2) × (Fin e → ZMod 2)) (Fin k → ZMod 2) ℂ}
    (h : ε • M = C.V) : ε ≠ 0 := by
  intro h0
  rw [h0, zero_smul] at h
  have := C.isometry
  rw [← h] at this
  simp at this

/-- Rótulos físicos `g` com `Qm g · V ∝ V`. -/
def Gp : Submodule (ZMod 2) (PhysVec r e) where
  carrier := {g | ∃ ε : ℂ, ε • (Qm g * C.V) = C.V}
  zero_mem' := ⟨1, by simp [Qm_zero]⟩
  add_mem' := by
    rintro g g' ⟨ε, hε⟩ ⟨ε', hε'⟩
    have hε0 := C.V_ne_zero_aux hε
    have hε'0 := C.V_ne_zero_aux hε'
    have h1 : Qm g' * C.V = ε'⁻¹ • C.V := by
      conv_rhs => rw [← hε']
      rw [smul_smul, inv_mul_cancel₀ hε'0, one_smul]
    have h2 : Qm g * C.V = ε⁻¹ • C.V := by
      conv_rhs => rw [← hε]
      rw [smul_smul, inv_mul_cancel₀ hε0, one_smul]
    have hκ : (chi r g.1.2 g'.1.1 * chi e g.2.2 g'.2.1) ≠ 0 := by
      rw [chi_eq_sg, chi_eq_sg]
      have : ∀ u : ZMod 2, sg u ≠ 0 := by intro u; fin_cases u <;> simp [sg, ZMod]
      exact mul_ne_zero (this _) (this _)
    refine ⟨(chi r g.1.2 g'.1.1 * chi e g.2.2 g'.2.1) * ε * ε', ?_⟩
    have h3 : (Qm g * Qm g') * C.V = (ε⁻¹ * ε'⁻¹) • C.V := by
      rw [Matrix.mul_assoc, h1, Matrix.mul_smul, h2, smul_smul, mul_comm]
    rw [Qm_mul, Matrix.smul_mul] at h3
    rw [show ((chi r g.1.2 g'.1.1 * chi e g.2.2 g'.2.1) * ε * ε') • (Qm (g + g') * C.V)
        = (ε * ε') • ((chi r g.1.2 g'.1.1 * chi e g.2.2 g'.2.1) • (Qm (g + g') * C.V)) by
          rw [smul_smul]; congr 1; ring, h3, smul_smul]
    rw [show ε * ε' * (ε⁻¹ * ε'⁻¹) = 1 by field_simp, one_smul]
  smul_mem' := by
    intro c g hg
    have hc : c = 0 ∨ c = 1 := by fin_cases c <;> simp [ZMod]
    rcases hc with rfl | rfl
    · rw [zero_smul]; exact ⟨1, by simp [Qm_zero]⟩
    · rw [one_smul]; exact hg

lemma sg_ne_zero' (u : ZMod 2) : sg u ≠ 0 := by
  fin_cases u <;> simp [sg, ZMod]

lemma Ssub_zero_mem :
    ∃ (q : PauliVec e) (μ : ℂ),
      C.V * pauli k (0 : PauliVec k) = μ • (Qm ((0 : PauliVec r), q) * C.V) := by
  have e1 : pauli k (0 : PauliVec k) = 1 := pauli_zero
  have e2 : Qm ((0 : PauliVec r), (0 : PauliVec e)) = 1 := Qm_zero
  exact ⟨0, 1, by rw [e1, e2]; simp⟩

/-- Paulis lógicos cuja ação é feita só no ambiente `E`: `V P_b = μ Qm(0,q) V`. -/
def Ssub : Submodule (ZMod 2) (PauliVec k) where
  carrier := {b | ∃ (q : PauliVec e) (μ : ℂ),
    C.V * pauli k b = μ • (Qm ((0 : PauliVec r), q) * C.V)}
  zero_mem' := C.Ssub_zero_mem
  add_mem' := by
    rintro b b' ⟨q, μ, h⟩ ⟨q', μ', h'⟩
    have hκ : chi k b.2 b'.1 ≠ 0 := by
      rw [chi_eq_sg]; exact sg_ne_zero' _
    refine ⟨q + q', (chi k b.2 b'.1)⁻¹ * (μ * μ' *
      (chi r (0 : PauliVec r).2 (0 : PauliVec r).1 * chi e q.2 q'.1)), ?_⟩
    have h1 : C.V * (pauli k b * pauli k b')
        = (μ * μ' * (chi r (0 : PauliVec r).2 (0 : PauliVec r).1 * chi e q.2 q'.1)) •
          (Qm ((0 : PauliVec r), q + q') * C.V) := by
      rw [← Matrix.mul_assoc, h, Matrix.smul_mul, Matrix.mul_assoc, h', Matrix.mul_smul,
        ← Matrix.mul_assoc, Qm_mul, Matrix.smul_mul, smul_smul, smul_smul]
      have e3 : ((0 : PauliVec r), q) + ((0 : PauliVec r), q') = ((0 : PauliVec r), q + q') := by
        simp
      rw [e3]
    rw [pauli_mul, Matrix.mul_smul] at h1
    have h2 : C.V * pauli k (b + b') = (chi k b.2 b'.1)⁻¹ •
        ((μ * μ' * (chi r (0 : PauliVec r).2 (0 : PauliVec r).1 * chi e q.2 q'.1)) •
          (Qm ((0 : PauliVec r), q + q') * C.V)) := by
      rw [← h1, smul_smul, inv_mul_cancel₀ hκ, one_smul]
    rw [h2, smul_smul]
  smul_mem' := by
    intro c b hb
    have hc : c = 0 ∨ c = 1 := by fin_cases c <;> simp [ZMod]
    rcases hc with rfl | rfl
    · rw [zero_smul]; exact C.Ssub_zero_mem
    · rw [one_smul]; exact hb

/-- Rótulo físico escolhido para o Pauli lógico `a`. -/
noncomputable def phiOf (a : PauliVec k) : PhysVec r e := Classical.choose (C.cov a)

/-- Coeficiente escolhido para o Pauli lógico `a`. -/
noncomputable def cOf (a : PauliVec k) : ℂ := Classical.choose (Classical.choose_spec (C.cov a))

lemma cov_spec (a : PauliVec k) :
    C.V * pauli k a = C.cOf a • (Qm (C.phiOf a) * C.V) :=
  Classical.choose_spec (Classical.choose_spec (C.cov a))

/-- **Afirmação 1 (§7.50).** Se `a ∈ S^⊥` e `q` é ortogonal a todo `g ∈ G'`
(`(0,q)` comuta com os estabilizadores), então `ω_E(q, φ(a)_E) = 0`. -/
theorem claim1 (a : PauliVec k) (ha : a ∈ (sympForm k).orthogonal C.Ssub) (q : PauliVec e)
    (hq : ∀ g ∈ C.Gp, physForm r e ((0 : PauliVec r), q) g = 0) :
    sympForm e q (C.phiOf a).2 = 0 := by
  set V := C.V with hV
  set Q := Qm ((0 : PauliVec r), q) with hQ
  have hiso := C.isometry
  have hPi : Q * (V * Vᴴ) = (V * Vᴴ) * Q := by
    obtain ⟨coef, hcoef⟩ := C.proj
    rw [hcoef, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun g hg => ?_
    have hgG : g ∈ C.Gp := C.stab g hg
    have h0 := hq g hgG
    rw [Matrix.mul_smul, Matrix.smul_mul, hQ, Qm_comm, h0, sg_zero, one_smul]
  have hVV : V * Vᴴ * V = V := by rw [Matrix.mul_assoc, hiso, Matrix.mul_one]
  set X := Vᴴ * Q * V with hX
  have hQV : Q * V = V * X := by
    calc Q * V = Q * (V * Vᴴ * V) := by rw [hVV]
      _ = (Q * (V * Vᴴ)) * V := by rw [← Matrix.mul_assoc]
      _ = ((V * Vᴴ) * Q) * V := by rw [hPi]
      _ = V * X := by simp only [hX, Matrix.mul_assoc]
  have hXX : Xᴴ * X = 1 := by
    have h1 : Xᴴ * X = Vᴴ * (Qᴴ * ((V * Vᴴ) * Q)) * V := by
      simp [hX, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [h1, ← hPi, ← Matrix.mul_assoc Qᴴ, Qm_unitary_left, Matrix.one_mul]
    rw [Matrix.mul_assoc, hVV, hiso]
  have hX0 : X ≠ 0 := by
    intro h
    rw [h] at hXX
    simp at hXX
  have hχ : ∀ c', X * pauli k c'
      = sg (physForm r e ((0 : PauliVec r), q) (C.phiOf c')) • (pauli k c' * X) := by
    intro c'
    have hc : V * pauli k c' = C.cOf c' • (Qm (C.phiOf c') * V) := C.cov_spec c'
    have hP : pauli k c' = C.cOf c' • (Vᴴ * Qm (C.phiOf c') * V) := by
      calc pauli k c' = Vᴴ * (V * pauli k c') := by
            rw [← Matrix.mul_assoc, hiso, Matrix.one_mul]
        _ = _ := by rw [hc, Matrix.mul_smul, Matrix.mul_assoc]
    calc X * pauli k c' = Vᴴ * Q * (V * pauli k c') := by simp only [hX, Matrix.mul_assoc]
      _ = C.cOf c' • (Vᴴ * (Q * Qm (C.phiOf c')) * V) := by
          rw [hc]; simp only [Matrix.mul_smul, Matrix.mul_assoc]
      _ = C.cOf c' • (sg (physForm r e ((0 : PauliVec r), q) (C.phiOf c')) •
            (Vᴴ * Qm (C.phiOf c') * (V * X))) := by
          rw [hQ, Qm_comm, ← hQ, ← hQV]
          simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
      _ = sg (physForm r e ((0 : PauliVec r), q) (C.phiOf c')) • (pauli k c' * X) := by
          rw [hP, Matrix.smul_mul, smul_comm]
          simp only [Matrix.mul_assoc]
  obtain ⟨b0, μ, hXμ, hχb⟩ := pauli_eigen_char X hX0
    (fun c' => physForm r e ((0 : PauliVec r), q) (C.phiOf c')) hχ
  have hμ : μ ≠ 0 := by
    rintro rfl
    apply hX0
    rw [hXμ, zero_smul]
  have hb0S : b0 ∈ C.Ssub := by
    refine ⟨q, μ⁻¹, ?_⟩
    rw [hQ.symm, hQV, hXμ, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hμ, one_smul]
  have h0 : sympForm k b0 a = 0 := (LinearMap.BilinForm.mem_orthogonal_iff.mp ha) b0 hb0S
  have h1 := hχb a
  rw [h0] at h1
  rw [physForm_apply] at h1
  simpa using h1

lemma sympForm_isRefl (n : ℕ) : (sympForm n).IsRefl := by
  intro x y h
  rw [sympForm_apply] at h ⊢
  rw [dotProduct_comm y.1 x.2, dotProduct_comm y.2 x.1, add_comm]
  exact h

/-- `V P = n · (A ⊗ 𝟙) V` implica `K_c P = (n A) K_c` para todo `c`. -/
lemma kraus_mul_of_kron (V : Matrix ((Fin r → ZMod 2) × (Fin e → ZMod 2)) (Fin k → ZMod 2) ℂ)
    (P : Matrix (Fin k → ZMod 2) (Fin k → ZMod 2) ℂ) (A : Matrix (Fin r → ZMod 2) (Fin r → ZMod 2) ℂ)
    (n : ℂ) (h : V * P = n • ((A ⊗ₖ (1 : Matrix (Fin e → ZMod 2) (Fin e → ZMod 2) ℂ)) * V))
    (c : Fin e → ZMod 2) : kraus V c * P = (n • A) * kraus V c := by
  ext ρ m
  have := congrFun (congrFun h (ρ, c)) m
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type, kraus, Matrix.of_apply] at this ⊢
  rw [this, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ρ' _ => ?_
  simp [ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq', mul_assoc]

/-- **L1 (§7.50).** Se `a ∈ S^⊥`, existe `h` **unitário** em `R` com `K_c P_a = h K_c` para todo `c`. -/
theorem exists_intertwine (a : PauliVec k) (ha : a ∈ (sympForm k).orthogonal C.Ssub) :
    ∃ h : Matrix (Fin r → ZMod 2) (Fin r → ZMod 2) ℂ, h * hᴴ = 1 ∧
      ∀ c, kraus C.V c * pauli k a = h * kraus C.V c := by
  set V := C.V with hV
  have hiso := C.isometry
  set A : Submodule (ZMod 2) (PauliVec e) :=
    Submodule.map (LinearMap.snd (ZMod 2) (PauliVec r) (PauliVec e)) C.Gp with hA
  have hmem : (C.phiOf a).2 ∈ (sympForm e).orthogonal ((sympForm e).orthogonal A) := by
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    intro q hq
    have hq' := LinearMap.BilinForm.mem_orthogonal_iff.mp hq
    refine C.claim1 a ha q ?_
    intro g hg
    have h1 : sympForm e g.2 q = 0 := hq' g.2 ⟨g, hg, rfl⟩
    rw [physForm_apply]
    have h2 : sympForm e q g.2 = 0 := sympForm_isRefl e _ _ h1
    simp [h2]
  rw [LinearMap.BilinForm.orthogonal_orthogonal (sympForm_nondegenerate e) (sympForm_isRefl e)] at hmem
  obtain ⟨g0, hg0, hg0e⟩ := hmem
  obtain ⟨ε, hε⟩ := hg0
  have hφ := C.cov_spec a
  rw [← hV] at hε hφ
  set φ := C.phiOf a with hφdef
  set n0 := C.cOf a with hn0
  -- φ + g0 age só em R
  have hsum2 : (φ + g0).2 = 0 := by
    have : g0.2 = φ.2 := hg0e
    show φ.2 + g0.2 = 0
    rw [this]
    exact (add_eq_zero_iff_pv _ _).2 rfl
  have hQ : Qm (φ + g0) = pauli r (φ.1 + g0.1) ⊗ₖ (1 : Matrix (Fin e → ZMod 2) (Fin e → ZMod 2) ℂ) := by
    unfold Qm
    rw [show (φ + g0).2 = 0 from hsum2, pauli_zero]
    rfl
  have hQV : Qm φ * V = ε • (Qm φ * Qm g0 * V) := by
    conv_lhs => rw [← hε]
    simp only [Matrix.mul_smul, Matrix.mul_assoc]
  rw [Qm_mul, Matrix.smul_mul, hQ] at hQV
  set u := φ.1 + g0.1 with hu
  set κ := chi r φ.1.2 g0.1.1 * chi e φ.2.2 g0.2.1 with hκ
  set B : Matrix ((Fin r → ZMod 2) × (Fin e → ZMod 2)) ((Fin r → ZMod 2) × (Fin e → ZMod 2)) ℂ :=
    pauli r u ⊗ₖ (1 : Matrix (Fin e → ZMod 2) (Fin e → ZMod 2) ℂ) with hB
  have hVP : V * pauli k a = (n0 * (ε * κ)) • (B * V) := by
    rw [hφ, hQV, smul_smul, smul_smul, mul_assoc]
  have hBu : Bᴴ * B = 1 := by
    rw [hB, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, pauli_unitary_left,
      Matrix.conjTranspose_one, Matrix.mul_one, Matrix.one_kronecker_one]
  set N := n0 * (ε * κ) with hN
  -- |N|² = 1
  have hNN : star N * N = 1 := by
    have h1 : (V * pauli k a)ᴴ * (V * pauli k a) = 1 := by
      rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ, hiso, Matrix.one_mul,
        pauli_unitary_left]
    rw [hVP] at h1
    have h2 : (N • (B * V))ᴴ * (N • (B * V)) = (star N * N) • (1 : Matrix (Fin k → ZMod 2) (Fin k → ZMod 2) ℂ) := by
      rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        Matrix.conjTranspose_mul]
      rw [show Vᴴ * Bᴴ * (B * V) = Vᴴ * (Bᴴ * B) * V by simp only [Matrix.mul_assoc], hBu,
        Matrix.mul_one, hiso]
    rw [h2] at h1
    have := congrFun (congrFun h1 (fun _ => 0)) (fun _ => 0)
    simpa using this
  refine ⟨N • pauli r u, ?_, fun c => ?_⟩
  · rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, pauli_unitary_right,
      mul_comm, hNN, one_smul]
  · exact kraus_mul_of_kron V (pauli k a) (pauli r u) N hVP c

end StabIso

/-- Conjugar por `𝟙 ⊗ U` (`U` unitário) não muda o traço parcial `Tr_E`. -/
lemma traceE_conj_kron (U : Matrix (Fin e → ZMod 2) (Fin e → ZMod 2) ℂ) (hU : Uᴴ * U = 1)
    (Z : Matrix ((Fin r → ZMod 2) × (Fin e → ZMod 2)) ((Fin r → ZMod 2) × (Fin e → ZMod 2)) ℂ) :
    traceE (((1 : Matrix (Fin r → ZMod 2) (Fin r → ZMod 2) ℂ) ⊗ₖ U) * Z *
      ((1 : Matrix (Fin r → ZMod 2) (Fin r → ZMod 2) ℂ) ⊗ₖ U)ᴴ) = traceE Z := by
  apply eq_of_trace_mul_eq
  intro Y
  rw [trace_mul_traceE, trace_mul_traceE]
  set W : Matrix ((Fin r → ZMod 2) × (Fin e → ZMod 2)) ((Fin r → ZMod 2) × (Fin e → ZMod 2)) ℂ :=
    (1 : Matrix (Fin r → ZMod 2) (Fin r → ZMod 2) ℂ) ⊗ₖ U with hW
  have key : Wᴴ * (Y ⊗ₖ (1 : Matrix (Fin e → ZMod 2) (Fin e → ZMod 2) ℂ)) * W
      = Y ⊗ₖ (1 : Matrix (Fin e → ZMod 2) (Fin e → ZMod 2) ℂ) := by
    rw [hW, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul]
    simp [hU]
  calc ((Y ⊗ₖ (1 : Matrix (Fin e → ZMod 2) (Fin e → ZMod 2) ℂ)) * (W * Z * Wᴴ)).trace
      = (Wᴴ * (Y ⊗ₖ (1 : Matrix (Fin e → ZMod 2) (Fin e → ZMod 2) ℂ)) * W * Z).trace := by
        rw [show (Y ⊗ₖ (1 : Matrix (Fin e → ZMod 2) (Fin e → ZMod 2) ℂ)) * (W * Z * Wᴴ)
            = ((Y ⊗ₖ (1 : Matrix (Fin e → ZMod 2) (Fin e → ZMod 2) ℂ)) * W * Z) * Wᴴ by
              simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]
        simp only [Matrix.mul_assoc]
    _ = ((Y ⊗ₖ (1 : Matrix (Fin e → ZMod 2) (Fin e → ZMod 2) ℂ)) * Z).trace := by rw [key]

/-- **T2 (§7.50).** Se `b` age só no ambiente (`V P_b = μ Qm(0,q) V`) e `ω(b,a) = 1`, então
`𝒩(P_a) = 0`. -/
theorem chan_pauli_eq_zero
    (V : Matrix ((Fin r → ZMod 2) × (Fin e → ZMod 2)) (Fin k → ZMod 2) ℂ) (hiso : Vᴴ * V = 1)
    (b a : PauliVec k) (q : PauliVec e) (μ : ℂ)
    (hb : V * pauli k b = μ • (Qm ((0 : PauliVec r), q) * V)) (hω : sympForm k b a = 1) :
    chan V (pauli k a) = 0 := by
  set Q := Qm ((0 : PauliVec r), q) with hQ
  have hQu : Qᴴ * Q = 1 := Qm_unitary_left _
  have hQE : Q = (1 : Matrix (Fin r → ZMod 2) (Fin r → ZMod 2) ℂ) ⊗ₖ pauli e q := Qm_E q
  -- |μ|² = 1
  have hμ : star μ * μ = 1 := by
    have h1 : (V * pauli k b)ᴴ * (V * pauli k b) = 1 := by
      rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ, hiso, Matrix.one_mul,
        pauli_unitary_left]
    rw [hb] at h1
    have h2 : (μ • (Q * V))ᴴ * (μ • (Q * V)) = (star μ * μ) •
        (1 : Matrix (Fin k → ZMod 2) (Fin k → ZMod 2) ℂ) := by
      rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        Matrix.conjTranspose_mul]
      rw [show Vᴴ * Qᴴ * (Q * V) = Vᴴ * (Qᴴ * Q) * V by simp only [Matrix.mul_assoc], hQu,
        Matrix.mul_one, hiso]
    rw [h2] at h1
    have := congrFun (congrFun h1 (fun _ => 0)) (fun _ => 0)
    simpa using this
  -- P_b P_a P_b† = - P_a
  have hneg : pauli k b * pauli k a * (pauli k b)ᴴ = -pauli k a := by
    rw [pauli_comm, hω, Matrix.smul_mul, Matrix.mul_assoc, pauli_unitary_right, Matrix.mul_one]
    simp [sg, ZMod]
    exact neg_one_smul ℂ _
  have h1 : chan V (pauli k b * pauli k a * (pauli k b)ᴴ) = chan V (pauli k a) := by
    unfold chan
    have : V * (pauli k b * pauli k a * (pauli k b)ᴴ) * Vᴴ
        = (star μ * μ) • (Q * (V * pauli k a * Vᴴ) * Qᴴ) := by
      have e1 : V * (pauli k b * pauli k a * (pauli k b)ᴴ) * Vᴴ
          = (V * pauli k b) * pauli k a * (V * pauli k b)ᴴ := by
        simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [e1, hb, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul]
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
    rw [this, hμ, one_smul, hQE]
    exact traceE_conj_kron (r := r) (e := e) (pauli e q) (pauli_unitary_left q) (V * pauli k a * Vᴴ)
  rw [hneg] at h1
  have hneg' : chan V (-pauli k a) = -chan V (pauli k a) := by
    unfold chan
    rw [Matrix.mul_neg, Matrix.neg_mul]
    ext i j
    simp [traceE, Finset.sum_neg_distrib]
  rw [hneg'] at h1
  have h2 : (2 : ℂ) • chan V (pauli k a) = 0 := by
    rw [two_smul]
    nth_rewrite 1 [← h1]
    simp
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

end Horizon
