module

public import Horizon.Codes.HPClifford

@[expose] public section

open Matrix Kronecker

namespace Horizon

variable {n k : ℕ}

lemma append_add' (a b : Fin n → ZMod 2) (c d : Fin k → ZMod 2) :
    Fin.append a c + Fin.append b d = Fin.append (a + b) (c + d) := by
  funext t
  refine Fin.addCases (fun i => ?_) (fun i => ?_) t <;> simp

lemma append_eq_iff (a b : Fin n → ZMod 2) (c d : Fin k → ZMod 2) :
    Fin.append a c = Fin.append b d ↔ a = b ∧ c = d := by
  constructor
  · intro h
    constructor
    · funext t; have := congrFun h (Fin.castAdd k t); simpa using this
    · funext t; have := congrFun h (Fin.natAdd n t); simpa using this
  · rintro ⟨rfl, rfl⟩; rfl

/-- Concatenação de rótulos de Pauli. -/
def appP (u : PauliVec n) (v : PauliVec k) : PauliVec (n + k) :=
  (Fin.append u.1 v.1, Fin.append u.2 v.2)

lemma chi_append (z1 j1 : Fin n → ZMod 2) (z2 j2 : Fin k → ZMod 2) :
    chi (n + k) (Fin.append z1 z2) (Fin.append j1 j2) = chi n z1 j1 * chi k z2 j2 := by
  unfold chi
  rw [Fin.prod_univ_add]
  simp

lemma pauli_append (u : PauliVec n) (v : PauliVec k) (i1 j1 : Fin n → ZMod 2)
    (i2 j2 : Fin k → ZMod 2) :
    pauli (n + k) (appP u v) (Fin.append i1 i2) (Fin.append j1 j2)
      = pauli n u i1 j1 * pauli k v i2 j2 := by
  unfold pauli appP
  simp only [append_add', append_eq_iff, chi_append]
  by_cases h1 : i1 = j1 + u.1 <;> by_cases h2 : i2 = j2 + v.1 <;> simp [h1, h2]


/-- Soma de Bell: `Σ_p P_p(a,b) P_p(c,d) = 2ⁿ [a = c][b = d]`. -/
lemma bell_sum (a b c d : Fin n → ZMod 2) :
    ∑ p : PauliVec n, pauli n p a b * pauli n p c d
      = if a = c ∧ b = d then (2 : ℂ) ^ n else 0 := by
  have key : ∀ u v w : ZMod 2, u = v + w ↔ w = u + v := by decide
  have hx : ∀ (a b x : Fin n → ZMod 2), a = b + x ↔ x = a + b := by
    intro a b x
    constructor
    · intro h; funext t; exact (key _ _ _).1 (congrFun h t)
    · intro h; funext t; exact (key _ _ _).2 (congrFun h t)
  rw [Fintype.sum_prod_type]
  simp only [pauli, hx a b, hx c d]
  have h1 : ∀ x : Fin n → ZMod 2, (∑ z : Fin n → ZMod 2,
      (if x = a + b then chi n z b else 0) * (if x = c + d then chi n z d else 0))
      = if x = a + b ∧ x = c + d then (if b = d then (2 : ℂ) ^ n else 0) else 0 := by
    intro x
    by_cases h : x = a + b ∧ x = c + d
    · simp only [if_pos h.1, if_pos h.2, if_pos h]
      simp_rw [chi_mul, sum_chi, add_eq_zero_iff_fn]
    · rw [if_neg h]
      refine Finset.sum_eq_zero fun z _ => ?_
      by_cases h1 : x = a + b
      · have : ¬ x = c + d := fun h2 => h ⟨h1, h2⟩
        simp [this]
      · simp [h1]
  simp only [h1]
  by_cases h : a = c ∧ b = d
  · obtain ⟨rfl, rfl⟩ := h
    simp
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases hc : x = a + b ∧ x = c + d
    · rw [if_pos hc]
      by_cases hbd : b = d
      · subst hbd
        have : a = c := by
          have := hc.1.symm.trans hc.2
          funext t
          have h' := congrFun this t
          simp only [Pi.add_apply] at h'
          revert h'; generalize a t = u; generalize c t = v; generalize b t = w
          revert u v w; decide
        exact absurd ⟨this, rfl⟩ h
      · simp [hbd]
    · simp [hc]

/-- Normalização `1/√(2^nB)`. -/
noncomputable def hpc (nB : ℕ) : ℝ := (Real.sqrt ((2 : ℝ) ^ nB))⁻¹

lemma hpc_mul (nB : ℕ) : ((hpc nB : ℝ) : ℂ) * ((hpc nB : ℝ) : ℂ) = ((2 : ℂ) ^ nB)⁻¹ := by
  unfold hpc
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by positivity)]
  push_cast; rfl

/-- Base: `|m⟩ ↦ |Φ⟩_{R E_B} ⊗ |m⟩`, com `R = nB` qubits e `E = nB + k` qubits (`B` e depois `m`). -/
noncomputable def hpV0 (nB k : ℕ) :
    Matrix ((Fin nB → ZMod 2) × (Fin (nB + k) → ZMod 2)) (Fin k → ZMod 2) ℂ :=
  fun x m => if x.2 = Fin.append x.1 m then ((hpc nB : ℝ) : ℂ) else 0

lemma hpV0_isometry (nB k : ℕ) : (hpV0 nB k)ᴴ * hpV0 nB k = 1 := by
  ext m m'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hpV0, Fintype.sum_prod_type,
    Matrix.one_apply]
  have h1 : ∀ x : Fin nB → ZMod 2, (∑ x_1 : Fin (nB + k) → ZMod 2,
      star (if x_1 = Fin.append x m then ((hpc nB : ℝ) : ℂ) else 0) *
        (if x_1 = Fin.append x m' then ((hpc nB : ℝ) : ℂ) else 0))
      = if m = m' then ((hpc nB : ℝ) : ℂ) * ((hpc nB : ℝ) : ℂ) else 0 := by
    intro x
    by_cases h : m = m'
    · subst h; simp [Finset.sum_ite_eq']
    · rw [if_neg h]
      refine Finset.sum_eq_zero fun y _ => ?_
      by_cases hy : y = Fin.append x m
      · have : y ≠ Fin.append x m' := by
          rw [hy]; intro h'; exact h ((append_eq_iff _ _ _ _).mp h').2
        simp [this]
      · simp [hy]
  simp only [h1, Finset.sum_const, Finset.card_univ]
  by_cases h : m = m'
  · simp only [if_pos h, hpc_mul]
    rw [nsmul_eq_mul]
    have : (Fintype.card (Fin nB → ZMod 2) : ℂ) = 2 ^ nB := by simp
    rw [this, mul_inv_cancel₀ (pow_ne_zero _ two_ne_zero)]
  · simp [h]

lemma exists_append (ε : Fin (n + k) → ZMod 2) : ∃ (a : Fin n → ZMod 2) (b : Fin k → ZMod 2),
    ε = Fin.append a b := ⟨_, _, (Fin.append_castAdd_natAdd (f := ε)).symm⟩

lemma hpV0_apply_append (nB k : ℕ) (ρ ε1 : Fin nB → ZMod 2) (ε2 m : Fin k → ZMod 2) :
    hpV0 nB k (ρ, Fin.append ε1 ε2) m
      = if ε1 = ρ ∧ ε2 = m then ((hpc nB : ℝ) : ℂ) else 0 := by
  unfold hpV0
  simp only [append_eq_iff]

/-- Covariância da base: `V₀ P_a = Q_{(0, (0 ⊕ a))} V₀`. -/
lemma hpV0_cov (nB k : ℕ) (a : PauliVec k) :
    hpV0 nB k * pauli k a
      = (1 : ℂ) • (Qm ((0 : PauliVec nB), appP (0 : PauliVec nB) a) * hpV0 nB k) := by
  ext ⟨ρ, ε⟩ m
  obtain ⟨ε1, ε2, rfl⟩ := exists_append ε
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, hpV0_apply_append, Qm,
    Matrix.kroneckerMap_apply, one_smul, pauli_zero, Matrix.one_apply]
  simp only [hpV0, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [pauli_append, pauli_zero, Matrix.one_apply, ite_mul, one_mul, zero_mul]
  by_cases h1 : ε1 = ρ
  · subst h1; simp [mul_comm, mul_assoc]
  · simp [h1]

lemma star_pauli (p : PauliVec n) (i j : Fin n → ZMod 2) :
    star (pauli n p i j) = pauli n p i j := by
  unfold pauli
  split_ifs
  · exact star_chi _ _
  · simp

lemma pauli_mul_self (p : PauliVec n) (a c : Fin n → ZMod 2) :
    ∑ ρ' : Fin n → ZMod 2, pauli n p a ρ' * pauli n p c ρ' = if a = c then 1 else 0 := by
  have := congrFun (congrFun (pauli_unitary_right p) a) c
  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, star_pauli, Matrix.one_apply] using this

/-- Estabilizadores de Bell: `Q_{(p, (p ⊕ 0))} V₀ = V₀`. -/
lemma hpV0_stab (nB k : ℕ) (p : PauliVec nB) :
    (1 : ℂ) • (Qm (p, appP p (0 : PauliVec k)) * hpV0 nB k) = hpV0 nB k := by
  ext ⟨ρ, ε⟩ m
  obtain ⟨ε1, ε2, rfl⟩ := exists_append ε
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, hpV0_apply_append, Qm,
    Matrix.kroneckerMap_apply, one_smul]
  simp only [hpV0, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [pauli_append, pauli_zero, Matrix.one_apply]
  have h : ∀ x, pauli nB p ρ x * (pauli nB p ε1 x * if ε2 = m then (1 : ℂ) else 0) * ((hpc nB : ℝ) : ℂ)
      = (pauli nB p ρ x * pauli nB p ε1 x) * ((if ε2 = m then (1 : ℂ) else 0) * ((hpc nB : ℝ) : ℂ)) := by
    intro x; ring
  simp_rw [h]
  rw [← Finset.sum_mul, pauli_mul_self]
  by_cases h1 : ρ = ε1 <;> by_cases h2 : ε2 = m <;> simp [h1, h2, eq_comm]

/-- `V₀ V₀† = 4⁻ⁿᴮ Σ_p Q_{(p, p ⊕ 0)}` (projetor de Bell). -/
lemma hpV0_proj (nB k : ℕ) :
    hpV0 nB k * (hpV0 nB k)ᴴ
      = ∑ g ∈ (Finset.univ : Finset (PauliVec nB)).image
          (fun p => (p, appP p (0 : PauliVec k))),
          (((4 : ℂ) ^ nB)⁻¹) • Qm g := by
  rw [Finset.sum_image (fun p _ q _ h => congrArg Prod.fst h)]
  ext ⟨ρ, ε⟩ ⟨ρ', ε'⟩
  obtain ⟨ε1, ε2, rfl⟩ := exists_append ε
  obtain ⟨ε1', ε2', rfl⟩ := exists_append ε'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
    hpV0_apply_append, Matrix.sum_apply, Matrix.smul_apply, Qm, Matrix.kroneckerMap_apply,
    pauli_append, pauli_zero, Matrix.one_apply, smul_eq_mul]
  have hR : ∑ p : PauliVec nB, ((4 : ℂ) ^ nB)⁻¹ * (pauli nB p ρ ρ' *
      (pauli nB p ε1 ε1' * if ε2 = ε2' then (1 : ℂ) else 0))
      = ((4 : ℂ) ^ nB)⁻¹ * (if ε2 = ε2' then (1 : ℂ) else 0) *
        (if ρ = ε1 ∧ ρ' = ε1' then (2 : ℂ) ^ nB else 0) := by
    rw [← bell_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    ring
  simp only [Fintype.sum_prod_type] at hR
  rw [hR]
  have h4 : ((4 : ℂ) ^ nB)⁻¹ * (2 : ℂ) ^ nB = ((2 : ℂ) ^ nB)⁻¹ := by
    have : (4 : ℂ) ^ nB = (2 : ℂ) ^ nB * (2 : ℂ) ^ nB := by
      rw [← mul_pow]; norm_num
    rw [this, mul_inv, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero), mul_one]
  have hL : ∑ x : Fin k → ZMod 2, (if ε1 = ρ ∧ ε2 = x then ((hpc nB : ℝ) : ℂ) else 0) *
      star (if ε1' = ρ' ∧ ε2' = x then ((hpc nB : ℝ) : ℂ) else 0)
      = if ε1 = ρ ∧ ε1' = ρ' ∧ ε2 = ε2' then ((hpc nB : ℝ) : ℂ) * ((hpc nB : ℝ) : ℂ) else 0 := by
    by_cases h1 : ε1 = ρ <;> by_cases h2 : ε1' = ρ'
    · by_cases h3 : ε2 = ε2'
      · subst h3; simp [h1, h2, Finset.sum_ite_eq]
      · rw [if_neg (fun h => h3 h.2.2)]
        refine Finset.sum_eq_zero fun x _ => ?_
        by_cases hx : ε2 = x
        · have : ¬ ε2' = x := fun h => h3 (hx.trans h.symm)
          simp [this]
        · simp [hx]
    all_goals
      rw [if_neg (by tauto)]
      refine Finset.sum_eq_zero fun x _ => ?_
      simp [h1, h2]
  rw [hL]
  by_cases h : ε1 = ρ ∧ ε1' = ρ' ∧ ε2 = ε2'
  · obtain ⟨h1, h2, h3⟩ := h
    subst h1 h2 h3
    simp only [and_self, if_true, hpc_mul]
    rw [← h4]
    ring
  · rw [if_neg h]
    by_cases h3 : ε2 = ε2'
    · by_cases hA : ρ = ε1 ∧ ρ' = ε1'
      · exact absurd ⟨hA.1.symm, hA.2.symm, h3⟩ h
      · rw [if_neg hA, mul_zero]
    · rw [if_neg h3]; simp

/-- O código base `|m⟩ ↦ |Φ⟩_{R E_B} ⊗ |m⟩` é uma isometria estabilizadora. -/
noncomputable def hpBase (nB k : ℕ) : StabIso k nB (nB + k) where
  V := hpV0 nB k
  isometry := hpV0_isometry nB k
  cov := fun a => ⟨_, 1, hpV0_cov nB k a⟩
  Gs := (Finset.univ : Finset (PauliVec nB)).image (fun p => (p, appP p (0 : PauliVec k)))
  stab := by
    intro g hg
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hg
    exact ⟨1, hpV0_stab nB k p⟩
  proj := ⟨fun _ => ((4 : ℂ) ^ nB)⁻¹, hpV0_proj nB k⟩

/-- **H17 para Hayden–Preskill–Clifford.** `V = U · V₀`, `V₀|m⟩ = |Φ⟩_{R E_B}|m⟩`, com `U`
unitária que leva Paulis em Paulis (um Clifford `W ⊗ 𝟙` composto com a reindexação de qubits
`(m,B,R_e) → (D,R_e,Z)`). Então `F_e(ℛ_Petz ∘ 𝒩) = 1/|S|`. -/
theorem entFid_hp_clifford {nB r e : ℕ}
    (U : Matrix ((Fin r → ZMod 2) × (Fin e → ZMod 2)) ((Fin nB → ZMod 2) × (Fin (nB + k) → ZMod 2)) ℂ)
    (hU1 : Uᴴ * U = 1) (hU2 : U * Uᴴ = 1)
    (hCl : ∀ g0 : PhysVec nB (nB + k), ∃ (g : PhysVec r e) (c : ℂ), U * Qm g0 = c • (Qm g * U))
    {S : Matrix (Fin r → ZMod 2) (Fin r → ZMod 2) ℂ}
    (hS : IsPinvSqrt (krausMap (kraus (U * hpV0 nB k))
      ((1 : Matrix (Fin k → ZMod 2) (Fin k → ZMod 2) ℂ) * 1)) S) :
    entFid (fun x : (Fin e → ZMod 2) × (Fin e → ZMod 2) =>
        petzM (kraus (U * hpV0 nB k)) 1 S x.1 * kraus (U * hpV0 nB k) x.2)
      = 1 / (Nat.card ((hpBase nB k).mapClifford U hU1 hU2 hCl).Ssub : ℝ) :=
  StabIso.entFid_petz_stabIso ((hpBase nB k).mapClifford U hU1 hU2 hCl) hS

/-- As hipóteses são satisfazíveis: `U = 𝟙` (corte `R = B`, `E = (B,m)`). -/
theorem entFid_hp_base (nB k : ℕ)
    {S : Matrix (Fin nB → ZMod 2) (Fin nB → ZMod 2) ℂ}
    (hS : IsPinvSqrt (krausMap (kraus (hpV0 nB k))
      ((1 : Matrix (Fin k → ZMod 2) (Fin k → ZMod 2) ℂ) * 1)) S) :
    entFid (fun x : (Fin (nB + k) → ZMod 2) × (Fin (nB + k) → ZMod 2) =>
        petzM (kraus (hpV0 nB k)) 1 S x.1 * kraus (hpV0 nB k) x.2)
      = 1 / (Nat.card (hpBase nB k).Ssub : ℝ) :=
  StabIso.entFid_petz_stabIso (hpBase nB k) hS

#print axioms entFid_hp_clifford

end Horizon
