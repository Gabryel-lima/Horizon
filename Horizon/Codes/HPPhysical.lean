module

public import Horizon.Codes.HPCliffordN

@[expose] public section

/-!
# `W` age só em `(B, m)` e é a identidade em `R_e` (seção 6.31)

`idKron nB W = 𝟙_{R_e} ⊗ W` em `nB + n` qubits (concatenação). Se `W` é Clifford, `𝟙 ⊗ W` também;
logo a forma física `V|m⟩ = (𝟙_{R_e} ⊗ W)(|Φ⟩_{R_e B} ⊗ |m⟩)` é um caso de `entFid_hp_cliffordN`.
-/

open Matrix Kronecker

namespace Horizon

variable {nB n k r e : ℕ}

/-- `𝟙_{R_e} ⊗ W` em `nB + n` qubits. -/
noncomputable def idKron (nB : ℕ) (W : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ) :
    Matrix (Fin (nB + n) → ZMod 2) (Fin (nB + n) → ZMod 2) ℂ :=
  ((1 : Matrix (Fin nB → ZMod 2) (Fin nB → ZMod 2) ℂ) ⊗ₖ W).submatrix
    (Fin.appendEquiv nB n).symm (Fin.appendEquiv nB n).symm

lemma idKron_sub (W : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ) :
    (idKron nB W).submatrix (Fin.appendEquiv nB n) (Fin.appendEquiv nB n)
      = (1 : Matrix (Fin nB → ZMod 2) (Fin nB → ZMod 2) ℂ) ⊗ₖ W := by
  ext x y
  simp [idKron, Matrix.submatrix_apply]

lemma idKron_unitary (W : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ)
    (h1 : Wᴴ * W = 1) (h2 : W * Wᴴ = 1) :
    (idKron nB W)ᴴ * idKron nB W = 1 ∧ idKron nB W * (idKron nB W)ᴴ = 1 := by
  unfold idKron
  constructor
  · rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.conjTranspose_kronecker,
      ← Matrix.mul_kronecker_mul, h1, Matrix.conjTranspose_one, Matrix.one_mul,
      Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]
  · rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.conjTranspose_kronecker,
      ← Matrix.mul_kronecker_mul, h2, Matrix.conjTranspose_one, Matrix.one_mul,
      Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

lemma idKron_isCl (W : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ) (hW : IsCl W) :
    IsCl (idKron nB W) := by
  intro p
  obtain ⟨⟨u, v⟩, rfl⟩ := (appChart nB n).lab_surj p
  obtain ⟨v', c, hv⟩ := hW v
  refine ⟨appP u v', c, ?_⟩
  have key : ((idKron nB W) * pauli (nB + n) (appP u v)).submatrix (Fin.appendEquiv nB n)
        (Fin.appendEquiv nB n)
      = c • ((pauli (nB + n) (appP u v') * idKron nB W).submatrix (Fin.appendEquiv nB n)
        (Fin.appendEquiv nB n)) := by
    have hQ : ∀ g : PhysVec nB n, (pauli (nB + n) (appP g.1 g.2)).submatrix
        (Fin.appendEquiv nB n) (Fin.appendEquiv nB n) = Qm g := fun g =>
      ((appChart nB n).Qm_eq g).symm
    rw [Matrix.submatrix_mul _ _ _ (Fin.appendEquiv nB n) _ (Equiv.bijective _),
      Matrix.submatrix_mul _ _ _ (Fin.appendEquiv nB n) _ (Equiv.bijective _), idKron_sub,
      show (pauli (nB + n) (appP u v)).submatrix (Fin.appendEquiv nB n) (Fin.appendEquiv nB n)
        = Qm (u, v) from hQ (u, v),
      show (pauli (nB + n) (appP u v')).submatrix (Fin.appendEquiv nB n) (Fin.appendEquiv nB n)
        = Qm (u, v') from hQ (u, v')]
    unfold Qm
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hv, Matrix.one_mul, Matrix.mul_one,
      Matrix.kronecker_smul]
  have key : ((idKron nB W) * pauli (nB + n) (appP u v)).submatrix (Fin.appendEquiv nB n)
        (Fin.appendEquiv nB n)
      = (c • (pauli (nB + n) (appP u v') * idKron nB W)).submatrix (Fin.appendEquiv nB n)
        (Fin.appendEquiv nB n) := by
    rw [key]; ext x y; simp [Matrix.submatrix_apply]
  show (idKron nB W * pauli (nB + n) (appP u v)) = c • (pauli (nB + n) (appP u v') * idKron nB W)
  ext i j
  have := congrFun (congrFun key ((Fin.appendEquiv nB n).symm i)) ((Fin.appendEquiv nB n).symm j)
  simp only [Matrix.submatrix_apply, Equiv.apply_symm_apply] at this
  exact this

/-- **H17 na forma física.** `V|m⟩ = (𝟙_{R_e} ⊗ W)(|Φ⟩_{R_e B} ⊗ |m⟩)`, `W` Clifford unitário em
`(B, m)` (`n_B + k` qubits), saída regrupada em `R ⊗ E` (`r + e = n_B + (n_B + k)`):
`F_e(ℛ_Petz ∘ 𝒩) = 1/|S|`. -/
theorem entFid_hp_physical (h : r + e = nB + (nB + k))
    (W : Matrix (Fin (nB + k) → ZMod 2) (Fin (nB + k) → ZMod 2) ℂ)
    (h1 : Wᴴ * W = 1) (h2 : W * Wᴴ = 1) (hW : IsCl W) :
    ∃ cO : PChart r e (nB + (nB + k)),
      ∀ {S : Matrix (Fin r → ZMod 2) (Fin r → ZMod 2) ℂ},
        IsPinvSqrt (krausMap (kraus ((idKron nB W).submatrix cO.eqv (appChart nB (nB + k)).eqv *
            hpV0 nB k)) ((1 : Matrix (Fin k → ZMod 2) (Fin k → ZMod 2) ℂ) * 1)) S →
        entFid (fun x : (Fin e → ZMod 2) × (Fin e → ZMod 2) =>
          petzM (kraus ((idKron nB W).submatrix cO.eqv (appChart nB (nB + k)).eqv * hpV0 nB k))
            1 S x.1 * kraus ((idKron nB W).submatrix cO.eqv (appChart nB (nB + k)).eqv *
              hpV0 nB k) x.2)
        = 1 / (Nat.card ((hpBase nB k).mapClifford
            ((idKron nB W).submatrix cO.eqv (appChart nB (nB + k)).eqv)
            (isCl_unitary cO (appChart nB (nB + k)) _ (idKron_unitary W h1 h2).1
              (idKron_unitary W h1 h2).2).1
            (isCl_unitary cO (appChart nB (nB + k)) _ (idKron_unitary W h1 h2).1
              (idKron_unitary W h1 h2).2).2
            (isCl_hCl cO (appChart nB (nB + k)) _ (idKron_isCl W hW))).Ssub : ℝ) :=
  entFid_hp_cliffordN h (idKron nB W) (idKron_unitary W h1 h2).1 (idKron_unitary W h1 h2).2
    (idKron_isCl W hW)

#print axioms entFid_hp_physical

/-- Reetiquetar qubits por `τ ∈ S_N` é um automorfismo linear de `𝔽₂ᴺ`. -/
def permLin {N : ℕ} (τ : Equiv.Perm (Fin N)) : (Fin N → ZMod 2) ≃ₗ[ZMod 2] (Fin N → ZMod 2) :=
  LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) τ

/-- **Ordem dos qubits é irrelevante.** Se `W` é Clifford, `P_τ W P_τ†` também é, para todo
reetiquetamento `τ` (em particular `(m,B)` ↔ `(B,m)`), e continua unitário. -/
theorem isCl_relabel {N : ℕ} (τ : Equiv.Perm (Fin N))
    (W : Matrix (Fin N → ZMod 2) (Fin N → ZMod 2) ℂ) (hW : IsCl W) :
    IsCl (permMat (permLin τ) * W * (permMat (permLin τ))ᴴ) := by
  have hp : (permMat (permLin τ))ᴴ = permMat (permLin τ).symm := by
    ext i j
    simp only [Matrix.conjTranspose_apply, permMat, apply_ite star, star_one, star_zero]
    simp [LinearEquiv.eq_symm_apply, eq_comm]
  rw [hp]
  exact ((permMat_isCl _).mul hW).mul (permMat_isCl _)

theorem relabel_unitary {N : ℕ} (τ : Equiv.Perm (Fin N))
    (W : Matrix (Fin N → ZMod 2) (Fin N → ZMod 2) ℂ) (h1 : Wᴴ * W = 1) (h2 : W * Wᴴ = 1) :
    (permMat (permLin τ) * W * (permMat (permLin τ))ᴴ)ᴴ *
        (permMat (permLin τ) * W * (permMat (permLin τ))ᴴ) = 1 ∧
      (permMat (permLin τ) * W * (permMat (permLin τ))ᴴ) *
        (permMat (permLin τ) * W * (permMat (permLin τ))ᴴ)ᴴ = 1 := by
  obtain ⟨p1, p2⟩ := permMat_unitary (permLin τ)
  constructor
  · simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc _ = permMat (permLin τ) * (Wᴴ * ((permMat (permLin τ))ᴴ * permMat (permLin τ)) * W) *
          (permMat (permLin τ))ᴴ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [p1, Matrix.mul_one, h1, Matrix.mul_one, p2]
  · simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc _ = permMat (permLin τ) * (W * ((permMat (permLin τ))ᴴ * permMat (permLin τ)) * Wᴴ) *
          (permMat (permLin τ))ᴴ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [p1, Matrix.mul_one, h2, Matrix.mul_one, p2]

#print axioms isCl_relabel

end Horizon
