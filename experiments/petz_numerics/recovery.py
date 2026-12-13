"""Recuperação de informação: espelho numérico da formalização em Lean (marco M4/M5).

Camada: verificação numérica cruzada (PLANO_DE_PESQUISA.md, seções 6, 7 e 14).

O que este módulo faz:

1. `partial_traces`, `channel`, `complementary`: o canal 𝒩(ρ)=Tr_E(VρV†) e o complementar
   𝒩ᶜ(ρ)=Tr_R(VρV†) para `V : ℂ^l → ℂ^r ⊗ ℂ^e` (mesma convenção de índices do Lean:
   o índice de V é (i, a) com i em R e a em E).
2. `knill_laflamme_defect(V)`: maior desvio de V†(1⊗Y)V em relação a um múltiplo da
   identidade, sobre uma base de operadores Y de E (0 ⇔ complemento cego).
3. `exact_recovery_kraus(V)`: **a mesma construção do Lean** (`Horizon/Quantum/Recovery.lean`):
   diagonaliza ωᵀ, roda os Kraus F_s = Σ_p U_ps K_p, M_s = F_s†/√λ_s e completa com
   M'_j = |l0><j| (1-P). Devolve a família {M_i}.
4. `petz_map`: mapa de Petz (σ = 1/l) via `N†(N(σ)^{-1/2} X N(σ)^{-1/2})`, pseudo-inversa
   no suporte; `entanglement_fidelity` do canal composto.
5. `five_qubit_code`: isometria do código [[5,1,3]] (estabilizadores XZZXI cíclicos).

O que isto NÃO é: prova. Sucesso numérico não é prova (regra 3 do plano).
"""
from __future__ import annotations

import itertools

import numpy as np
from scipy.stats import unitary_group

# ---------------------------------------------------------------------------
# Canais
# ---------------------------------------------------------------------------


def _split(V: np.ndarray, r: int, e: int) -> np.ndarray:
    """V (r*e × l) como tensor [i, a, m]."""
    return V.reshape(r, e, V.shape[1])


def kraus_ops(V: np.ndarray, r: int, e: int) -> list[np.ndarray]:
    """K_a (r × l): (K_a)_{i m} = V_{(i,a), m}."""
    T = _split(V, r, e)
    return [T[:, a, :] for a in range(e)]


def channel(V: np.ndarray, r: int, e: int, rho: np.ndarray) -> np.ndarray:
    """𝒩(ρ) = Tr_E(V ρ V†)."""
    return sum(K @ rho @ K.conj().T for K in kraus_ops(V, r, e))


def complementary(V: np.ndarray, r: int, e: int, rho: np.ndarray) -> np.ndarray:
    """𝒩ᶜ(ρ) = Tr_R(V ρ V†): (𝒩ᶜ ρ)_{ab} = Tr(K_a ρ K_b†)."""
    ks = kraus_ops(V, r, e)
    return np.array([[np.trace(ks[a] @ rho @ ks[b].conj().T) for b in range(e)]
                     for a in range(e)])


def hs_defect_norms(V: np.ndarray, r: int, e: int, omega: np.ndarray | None = None):
    """(ε_C, ε_KL): normas de operador (Hilbert–Schmidt → Hilbert–Schmidt) dos defeitos

    D_C(ρ) = 𝒩ᶜ(ρ) − Tr(ρ) ω   e   D_KL(Y) = V†(1⊗Y)V − Tr(Yω) 1.
    Espelho de `approxBlind_iff_approxKL` (ApproxBlind.lean): os dois são **iguais**.
    Devolve (ε_C, ε_KL, MC, MK) com as matrizes dos superoperadores nas bases de unidades
    matriciais (ortonormais em HS); AK1 (adjunção) ⇔ MK = MC† quando ω é hermitiana.
    Se `omega` é None usa ω = 𝒩ᶜ(1/l) (hermitiana).
    """
    l = V.shape[1]
    if omega is None:
        omega = complementary(V, r, e, np.eye(l) / l)
    MC = np.zeros((e * e, l * l), dtype=complex)
    for i in range(l):
        for j in range(l):
            rho = np.zeros((l, l), dtype=complex); rho[i, j] = 1
            MC[:, i * l + j] = (complementary(V, r, e, rho) - np.trace(rho) * omega).reshape(-1)
    MK = np.zeros((l * l, e * e), dtype=complex)
    for a in range(e):
        for b in range(e):
            Y = np.zeros((e, e), dtype=complex); Y[a, b] = 1
            D = V.conj().T @ np.kron(np.eye(r), Y) @ V - np.trace(Y @ omega) * np.eye(l)
            MK[:, a * e + b] = D.reshape(-1)
    return float(np.linalg.norm(MC, 2)), float(np.linalg.norm(MK, 2)), MC, MK


def haar_isometry(l: int, r: int, e: int, rng: np.random.Generator) -> np.ndarray:
    """Isometria de Haar ℂ^l → ℂ^{r e} (primeiras l colunas de uma unitária de Haar)."""
    U = unitary_group.rvs(r * e, random_state=rng)
    return U[:, :l]


def knill_laflamme_defect(V: np.ndarray, r: int, e: int) -> float:
    """max_Y ‖V†(1⊗Y)V − (Tr/l)·1‖ sobre as unidades matriciais Y = |a><b| de E."""
    l = V.shape[1]
    worst = 0.0
    for a in range(e):
        for b in range(e):
            Y = np.zeros((e, e), dtype=complex)
            Y[a, b] = 1.0
            X = V.conj().T @ np.kron(np.eye(r), Y) @ V
            worst = max(worst, np.linalg.norm(X - np.trace(X) / l * np.eye(l), 2))
    return float(worst)


# ---------------------------------------------------------------------------
# Construção de recuperação (espelho de Recovery.lean)
# ---------------------------------------------------------------------------


def exact_recovery_kraus(V: np.ndarray, r: int, e: int, tol: float = 1e-9) -> list[np.ndarray]:
    """Kraus {M_i} (l × r) com Σ M_i†M_i = 1 e Σ M_i 𝒩(ρ) M_i† = ρ, se 𝒩ᶜ é constante.

    Passos idênticos aos de `Horizon/Quantum/Recovery.lean`.
    """
    l = V.shape[1]
    ks = kraus_ops(V, r, e)
    # ω_{ab} com K_p†K_q = ω_{qp}·1  ⇒  ω = 𝒩ᶜ(ρ0)/Tr ρ0; usamos ρ0 = 1/l.
    omega = complementary(V, r, e, np.eye(l) / l)
    lam, U = np.linalg.eigh(omega.T)           # ωᵀ = U diag(lam) U†
    lam = np.clip(lam, 0.0, None)
    F = [sum(U[p, s] * ks[p] for p in range(e)) for s in range(e)]
    Ms = [(F[s].conj().T / np.sqrt(lam[s])) if lam[s] > tol else np.zeros((l, r), complex)
          for s in range(e)]
    P = sum(M.conj().T @ M for M in Ms)
    Q = np.eye(r) - P
    for j in range(r):
        Ej = np.zeros((l, r), dtype=complex)
        Ej[0, j] = 1.0
        Ms.append(Ej @ Q)
    return Ms


def harlow_structure(V: np.ndarray, r: int, e: int, tol: float = 1e-9):
    """Dados de `HarlowData` (HarlowStructure.lean): W_s, χ_{ps}, ν_s com K_p = Σ_s χ_{ps} W_s,
    W_s†W_t = δ_{st} ν_s 1, ν_s ∈ {0,1}.  W_s = F_s/√λ_s (λ_s>0), χ_{ps} = conj(U_{ps})√λ_s."""
    l = V.shape[1]
    ks = kraus_ops(V, r, e)
    omega = complementary(V, r, e, np.eye(l) / l)
    lam, U = np.linalg.eigh(omega.T)
    lam = np.clip(lam, 0.0, None)
    F = [sum(U[p, s] * ks[p] for p in range(e)) for s in range(e)]
    nu = np.array([1.0 if lam[s] > tol else 0.0 for s in range(e)])
    W = [F[s] / np.sqrt(lam[s]) if nu[s] else np.zeros((r, l), complex) for s in range(e)]
    chi = np.array([[np.conj(U[p, s]) * np.sqrt(lam[s]) for s in range(e)] for p in range(e)])
    return W, chi, nu


def apply_kraus(Ms: list[np.ndarray], X: np.ndarray) -> np.ndarray:
    return sum(M @ X @ M.conj().T for M in Ms)


def recovery_residuals(V: np.ndarray, r: int, e: int, Ms: list[np.ndarray],
                       rng: np.random.Generator, n: int = 5) -> tuple[float, float]:
    """(erro de trace-preserving, erro máximo de recuperação em n estados aleatórios)."""
    l = V.shape[1]
    tp = np.linalg.norm(sum(M.conj().T @ M for M in Ms) - np.eye(r), 2)
    worst = 0.0
    for _ in range(n):
        A = rng.normal(size=(l, l)) + 1j * rng.normal(size=(l, l))
        rho = A @ A.conj().T
        rho /= np.trace(rho)
        worst = max(worst, np.linalg.norm(apply_kraus(Ms, channel(V, r, e, rho)) - rho, 2))
    return float(tp), worst


def reconstruct_operator(Ms: list[np.ndarray], O: np.ndarray) -> np.ndarray:
    """O_R = Σ_i M_i† O M_i = ℛ†(O_L): espelho de `reconstruction_of_blind` (Reconstruction.lean)."""
    return sum(M.conj().T @ O @ M for M in Ms)


def reconstruction_residuals(V: np.ndarray, r: int, e: int, Ms: list[np.ndarray],
                             O: np.ndarray) -> tuple[float, float]:
    """‖(O_R⊗1)V − V O‖ e ‖(O_R†⊗1)V − V O†‖ (ambos 0 se a reconstrução é exata)."""
    OR = reconstruct_operator(Ms, O)
    e_id = np.eye(e)
    a = np.linalg.norm(np.kron(OR, e_id) @ V - V @ O, 2)
    b = np.linalg.norm(np.kron(OR.conj().T, e_id) @ V - V @ O.conj().T, 2)
    return float(a), float(b)


# ---------------------------------------------------------------------------
# Mapa de Petz (σ = 1/l) e fidelidade de emaranhamento
# ---------------------------------------------------------------------------


def _pinv_sqrt(A: np.ndarray, tol: float = 1e-10) -> np.ndarray:
    w, U = np.linalg.eigh(A)
    d = np.where(w > tol, 1.0 / np.sqrt(np.clip(w, tol, None)), 0.0)
    return (U * d) @ U.conj().T


def petz_kraus(V: np.ndarray, r: int, e: int) -> list[np.ndarray]:
    """Kraus do mapa de Petz com σ = 1/l: ℛ(X) = σ^{1/2} 𝒩†(𝒩(σ)^{-1/2} X 𝒩(σ)^{-1/2}) σ^{1/2}.

    Como 𝒩†(A) = Σ_a K_a† A K_a, os Kraus são M_a = σ^{1/2} K_a† 𝒩(σ)^{-1/2}.
    """
    l = V.shape[1]
    sig = np.eye(l) / l
    Nsig = channel(V, r, e, sig)
    S = _pinv_sqrt(Nsig)
    return [np.sqrt(1.0 / l) * K.conj().T @ S for K in kraus_ops(V, r, e)]


def entanglement_fidelity(V: np.ndarray, r: int, e: int, Ms: list[np.ndarray]) -> float:
    """F_e(ℛ∘𝒩) com entrada maximamente emaranhada: <Φ|(ℛ∘𝒩⊗id)(Φ)|Φ> = Σ|Tr(M_i K_a)|²/l²."""
    l = V.shape[1]
    ks = kraus_ops(V, r, e)
    return float(sum(abs(np.trace(M @ K)) ** 2 for M in Ms for K in ks) / l**2)


# ---------------------------------------------------------------------------
# Código de 5 qubits
# ---------------------------------------------------------------------------

_PAULI = {
    "I": np.eye(2, dtype=complex),
    "X": np.array([[0, 1], [1, 0]], dtype=complex),
    "Y": np.array([[0, -1j], [1j, 0]], dtype=complex),
    "Z": np.array([[1, 0], [0, -1]], dtype=complex),
}


def pauli_string(s: str) -> np.ndarray:
    out = np.array([[1.0 + 0j]])
    for ch in s:
        out = np.kron(out, _PAULI[ch])
    return out


def five_qubit_code() -> np.ndarray:
    """V : ℂ² → (ℂ²)^{⊗5}, colunas |0_L>, |1_L>. Estabilizadores XZZXI e deslocamentos cíclicos."""
    stabs = ["XZZXI", "IXZZX", "XIXZZ", "ZXIXZ"]
    proj = np.eye(32, dtype=complex)
    for s in stabs:
        proj = proj @ (np.eye(32) + pauli_string(s)) / 2
    zero = np.zeros(32, dtype=complex)
    zero[0] = 1.0
    c0 = proj @ zero
    c0 /= np.linalg.norm(c0)
    c1 = pauli_string("XXXXX") @ c0          # X lógico
    return np.stack([c0, c1], axis=1)


def split_qubits(V: np.ndarray, n: int, env: tuple[int, ...]) -> tuple[np.ndarray, int, int]:
    """Reordena as linhas de V (n qubits) para (R ⊗ E) com E = qubits em `env`."""
    rest = [q for q in range(n) if q not in env]
    T = V.reshape([2] * n + [V.shape[1]])
    T = np.transpose(T, rest + list(env) + [n])
    return T.reshape(2 ** len(rest) * 2 ** len(env), V.shape[1]), 2 ** len(rest), 2 ** len(env)


def five_qubit_blindness() -> dict[tuple[int, ...], float]:
    """Defeito de Knill–Laflamme para todo subconjunto E de 1..3 qubits."""
    V = five_qubit_code()
    out = {}
    for k in (1, 2, 3):
        for env in itertools.combinations(range(5), k):
            Vr, r, e = split_qubits(V, 5, env)
            out[env] = knill_laflamme_defect(Vr, r, e)
    return out


def _entropy_bits(rho: np.ndarray) -> float:
    w = np.linalg.eigvalsh(rho)
    w = w[w > 1e-12]
    return float(-(w * np.log2(w)).sum())


def evaporation_step_V(V: np.ndarray, U: np.ndarray, r: int, rp: int, ep: int) -> np.ndarray:
    """V_{t+1} = (1_r ⊗ U) V : (R ⊗ B) → (R ⊗ R') ⊗ B', com U : B → R' ⊗ B' (índices (j,b) ↔ j·ep+b)."""
    assert U.shape == (rp * ep, V.shape[0] // r)
    return np.kron(np.eye(r), U) @ V


def five_qubit_timeline() -> list[dict[str, float]]:
    """Linha do tempo de evaporação do [[5,1,3]]: R_t = t primeiros qubits, B_t = restantes.
    Entrada maximamente emaranhada com L'. Devolve S(R_t), S(L'R_t), I(L':R_t) e o defeito de KL (ambiente B_t)."""
    V = five_qubit_code()
    psi = sum(np.kron(np.eye(2)[m], V[:, m]) for m in range(2)) / np.sqrt(2)   # L' ⊗ (qubits)
    T = psi.reshape([2] + [2] * 5)
    rows = []
    for t in range(6):
        Mr = T.reshape(2, 2 ** t, 2 ** (5 - t))
        # ρ_{L'R}: traça B
        A = Mr.reshape(2 * 2 ** t, 2 ** (5 - t))
        rho_LR = A @ A.conj().T
        B = np.transpose(Mr, (1, 0, 2)).reshape(2 ** t, 2 * 2 ** (5 - t))
        rho_R = B @ B.conj().T
        S_R, S_LR, S_L = _entropy_bits(rho_R), _entropy_bits(rho_LR), 1.0
        kl = knill_laflamme_defect(V, 2 ** t, 2 ** (5 - t))
        rows.append({"t": t, "S_R": S_R, "S_LR": S_LR, "I": S_L + S_R - S_LR, "kl": kl})
    return rows


def haar_hs_scaling(l: int, es: tuple[int, ...], rs: tuple[int, ...], N: int, seed: int):
    """ε_HS (norma de operador HS→HS do defeito de cegueira, ω = 𝒩ᶜ(1/l)) para isometrias de Haar.
    Devolve {(e, r): (média, desvio-padrão amostral ddof=1)} sobre N realizações."""
    rng = np.random.default_rng(seed)
    out = {}
    for e in es:
        for r in rs:
            v = [hs_defect_norms(haar_isometry(l, r, e, rng), r, e)[0] for _ in range(N)]
            out[(e, r)] = (float(np.mean(v)), float(np.std(v, ddof=1)))
    return out


def loglog_slope(xs, ys) -> float:
    """Inclinação do ajuste de mínimos quadrados de log y contra log x (ajuste empírico, não derivação)."""
    return float(np.polyfit(np.log(xs), np.log(ys), 1)[0])


def dual_recovery_check(V: np.ndarray, r: int, e: int):
    """Espelho de `dual_recovery_approx` (ApproxRecovery.lean). Com ω = 𝒩ᶜ(1/l):
    devolve (erro_real, cota, ε, τ) onde erro_real = ‖ρ ↦ τ⁻¹ 𝒩†𝒩(ρ) − ρ‖ (norma de operador HS→HS)
    e cota = (2 S ε + e² ε²)/τ, com S = Σ|ω_ij|, τ = ‖ω‖_F²."""
    l = V.shape[1]
    ks = kraus_ops(V, r, e)
    omega = complementary(V, r, e, np.eye(l) / l)
    eps = hs_defect_norms(V, r, e)[1]
    tau = float(np.linalg.norm(omega) ** 2)
    S = float(np.abs(omega).sum())
    M = np.zeros((l * l, l * l), dtype=complex)
    for i in range(l):
        for j in range(l):
            rho = np.zeros((l, l), dtype=complex); rho[i, j] = 1
            out = sum(Ka.conj().T @ sum(Kb @ rho @ Kb.conj().T for Kb in ks) @ Ka for Ka in ks)
            M[:, i * l + j] = (out / tau - rho).reshape(-1)
    return float(np.linalg.norm(M, 2)), (2 * S * eps + e * e * eps * eps) / tau, eps, tau


def dual_recovery_refined_bound(V: np.ndarray, r: int, e: int) -> float:
    """Cota refinada de `dual_recovery_approx'` (vale para qualquer ω), já dividida por τ:
    (2 ε √τ + |L|² ε²)/τ — independe de |E|."""
    l = V.shape[1]
    omega = complementary(V, r, e, np.eye(l) / l)
    eps = hs_defect_norms(V, r, e)[1]
    tau = float(np.linalg.norm(omega) ** 2)
    return (2 * eps * np.sqrt(tau) + l * l * eps * eps) / tau


def dual_recovery_split(V: np.ndarray, r: int, e: int):
    """Espelho de `dual_recovery_approx_split`: devolve (erro_real, δ, ε‖ω‖_F, cota_split) com
    δ = ‖D_KL(ω†)‖_F (termo linear) e cota_split = (2δ + |L|²ε²)/τ."""
    l = V.shape[1]
    omega = complementary(V, r, e, np.eye(l) / l)
    eps = hs_defect_norms(V, r, e)[1]
    tau = float(np.linalg.norm(omega) ** 2)
    Y = omega.conj().T
    D = V.conj().T @ np.kron(np.eye(r), Y) @ V - np.trace(Y @ omega) * np.eye(l)
    delta = float(np.linalg.norm(D))
    err = dual_recovery_check(V, r, e)[0]
    return err, delta, float(eps * np.sqrt(tau)), (2 * delta + l * l * eps * eps) / tau


def dual_tp_defect(V: np.ndarray, r: int, e: int) -> tuple[float, float, float]:
    """Espelho de `dual_tp_iff`/`dual_tp_card`: τ⁻¹𝒩† preserva traço ⇔ τ⁻¹ 𝒩(1_l) = 1_r.
    Devolve (‖τ⁻¹𝒩(1_l) − 1_r‖_F, τ, |L|/(τ|R|)) — o último vale 1 se a condição de dimensão passa."""
    l = V.shape[1]
    omega = complementary(V, r, e, np.eye(l) / l)
    tau = float(np.linalg.norm(omega) ** 2)
    N1 = sum(K @ K.conj().T for K in kraus_ops(V, r, e))
    return float(np.linalg.norm(N1 / tau - np.eye(r))), tau, l / (tau * r)


def recovery_hs_error(V: np.ndarray, r: int, e: int, Ms: list[np.ndarray]) -> float:
    """‖ρ ↦ Σ_i M_i 𝒩(ρ) M_i† − ρ‖ (norma de operador HS→HS) para um recuperador de Kraus `Ms`."""
    l = V.shape[1]
    ks = kraus_ops(V, r, e)
    M = np.zeros((l * l, l * l), dtype=complex)
    for i in range(l):
        for j in range(l):
            rho = np.zeros((l, l), dtype=complex); rho[i, j] = 1
            out = sum(Mi @ sum(K @ rho @ K.conj().T for K in ks) @ Mi.conj().T for Mi in Ms)
            M[:, i * l + j] = (out - rho).reshape(-1)
    return float(np.linalg.norm(M, 2))


def dual_kraus(V: np.ndarray, r: int, e: int) -> list[np.ndarray]:
    """Kraus (CP, não TP) do recuperador dual τ⁻¹𝒩†: M_a = τ^{-1/2} K_a†, com ω = 𝒩ᶜ(1/l)."""
    l = V.shape[1]
    tau = float(np.linalg.norm(complementary(V, r, e, np.eye(l) / l)) ** 2)
    return [K.conj().T / np.sqrt(tau) for K in kraus_ops(V, r, e)]


def petz_vs_dual_table(l: int, es, rs, N: int, seed: int):
    """{(e, r): (petz_med, petz_dp, dual_med, dual_dp)}: erro HS→HS de ℛ∘𝒩 − id (ddof=1)."""
    rng = np.random.default_rng(seed)
    out = {}
    for e in es:
        for r in rs:
            a, b = [], []
            for _ in range(N):
                V = haar_isometry(l, r, e, rng)
                a.append(recovery_hs_error(V, r, e, petz_kraus(V, r, e)))
                b.append(recovery_hs_error(V, r, e, dual_kraus(V, r, e)))
            out[(e, r)] = (float(np.mean(a)), float(np.std(a, ddof=1)),
                           float(np.mean(b)), float(np.std(b, ddof=1)))
    return out


def delta_over_eps2_table(ls, e: int, rs, N: int, seed: int):
    """{(l, r): (δ/ε² média, dp, δ/(ε‖ω‖_F) média)} com δ = ‖D_KL(ω†)‖_F (ddof=1), Haar, |E| = e."""
    rng = np.random.default_rng(seed)
    out = {}
    for l in ls:
        for r in rs:
            a, b = [], []
            for _ in range(N):
                V = haar_isometry(l, r, e, rng)
                _, d, lin, _ = dual_recovery_split(V, r, e)
                eps = hs_defect_norms(V, r, e)[1]
                a.append(d / eps**2); b.append(d / lin)
            out[(l, r)] = (float(np.mean(a)), float(np.std(a, ddof=1)), float(np.mean(b)))
    return out


def step_blind_ratio_table(l: int, e: int, rp: int, ep: int, rs, N: int, seed: int):
    """{r: (ε'/ε média, dp, N)}: razão entre a cegueira HS depois (ε') e antes (ε) de um passo de
    emissão com U : B → R'⊗B' Haar (|R'|=rp, |B'|=ep, rp·ep ≥ e), V Haar l → R⊗B (|B|=e).
    Compara com a cota `approxBlind_step`: ε' ≤ |E|·ε (|E| = e). ddof=1."""
    rng = np.random.default_rng(seed)
    out = {}
    for r in rs:
        q = []
        for _ in range(N):
            V = haar_isometry(l, r, e, rng)
            U = haar_isometry(e, rp, ep, rng)
            V2 = evaporation_step_V(V, U, r, rp, ep)
            eps = hs_defect_norms(V, r, e)[1]
            eps2 = hs_defect_norms(V2, r * rp, ep)[1]
            q.append(eps2 / eps)
        out[r] = (float(np.mean(q)), float(np.std(q, ddof=1)), N)
    return out


def traceless_norm(Ks: list[np.ndarray]) -> float:
    """‖Φ|_{traço nulo}‖_{HS→HS} do canal Φ(X) = Σ_j K_j X K_j† (Ks: matrizes e'×e)."""
    e = Ks[0].shape[1]
    S = sum(np.kron(K, K.conj()) for K in Ks)
    u = np.eye(e).reshape(-1)
    P = np.eye(e * e) - np.outer(u, u) / e
    return float(np.linalg.norm(S @ P, 2))


def emission_kraus(x: np.ndarray, e: int, rp: int, ep: int) -> list[np.ndarray]:
    """Kraus (K_j)_{ba} = U_{(j,b),a} de uma isometria U : E → R'⊗E' parametrizada por x (QR)."""
    n = rp * ep
    A = (x[: n * e] + 1j * x[n * e:]).reshape(n, e)
    Q, _ = np.linalg.qr(A)
    return [Q.reshape(rp, ep, e)[j] for j in range(rp)]


def max_traceless_norm(e: int, rp: int, ep: int, restarts: int, seed: int):
    """Busca numérica (L-BFGS, `restarts` sementes) do **máximo** de `traceless_norm` sobre
    isometrias de emissão. É um limite inferior do sup verdadeiro (otimização local).
    Devolve (melhor, desvio-padrão amostral dos ótimos locais entre as sementes)."""
    from scipy.optimize import minimize
    rng = np.random.default_rng(seed)
    vals = []
    for _ in range(restarts):
        x0 = rng.normal(size=2 * rp * ep * e)
        r = minimize(lambda x: -traceless_norm(emission_kraus(x, e, rp, ep)), x0,
                     method="L-BFGS-B", options={"maxiter": 500})
        vals.append(-r.fun)
    return float(max(vals)), float(np.std(vals, ddof=1))


def nonunitality(Ks: list[np.ndarray]) -> float:
    """‖Φ(1) − 1‖_F / √e do canal Φ(X) = Σ_j K_j X K_j† (e'=e requerido); 0 ⇔ Φ unital."""
    e = Ks[0].shape[1]
    Phi1 = sum(K @ K.conj().T for K in Ks)
    return float(np.linalg.norm(Phi1 - np.eye(e)) / np.sqrt(e))


def haar_vs_worst_emission(e: int, N: int, seed: int, restarts: int = 4):
    """Compara, para |R'|=|E'|=e: (média, dp ddof=1) de ‖Φ_U|_tl‖ e de `nonunitality` sobre U Haar,
    contra os valores do **pior** U encontrado por `max_traceless_norm` (mesma parametrização)."""
    from scipy.optimize import minimize
    rng = np.random.default_rng(seed)
    hn, hu = [], []
    for _ in range(N):
        Ks = emission_kraus(rng.normal(size=2 * e * e * e), e, e, e)
        hn.append(traceless_norm(Ks)); hu.append(nonunitality(Ks))
    best = None
    for _ in range(restarts):
        r = minimize(lambda x: -traceless_norm(emission_kraus(x, e, e, e)),
                     rng.normal(size=2 * e * e * e), method="L-BFGS-B", options={"maxiter": 500})
        if best is None or r.fun < best.fun:
            best = r
    Kw = emission_kraus(best.x, e, e, e)
    return ((float(np.mean(hn)), float(np.std(hn, ddof=1))), (float(np.mean(hu)), float(np.std(hu, ddof=1))),
            (traceless_norm(Kw), nonunitality(Kw)))


def emission_saturation_ratio(rp: int, ep: int, seed: int) -> tuple[float, float]:
    """Verifica a saturação de `hsNorm_kraus_sum_le_sqrt` (docs §6.15): U unitária
    (|E| = rp·ep) Haar, Z de traço nulo em E', X = U†(1_{R'} ⊗ Z)U. Devolve
    (‖Φ(X)‖_F/‖X‖_F, Tr X) com Φ(X) = Σ_j K_j X K_j†; esperado: (√rp, 0)."""
    rng = np.random.default_rng(seed)
    n = rp * ep
    U = unitary_group.rvs(n, random_state=rng)
    Z = np.diag([1.0] + [-1.0] + [0.0] * (ep - 2)).astype(complex) if ep >= 2 else None
    assert Z is not None, "requer |E'| ≥ 2"
    Y = np.kron(np.eye(rp), Z)
    X = U.conj().T @ Y @ U
    Ks = emission_kraus_from_U(U, rp, ep)
    PhiX = sum(K @ X @ K.conj().T for K in Ks)
    return float(np.linalg.norm(PhiX) / np.linalg.norm(X)), float(abs(np.trace(X)))


def emission_kraus_from_U(U: np.ndarray, rp: int, ep: int) -> list[np.ndarray]:
    """(K_j)_{ba} = U_{(j,b),a} com índice (j,b) ↔ j·ep + b."""
    return [U.reshape(rp, ep, U.shape[1])[j] for j in range(rp)]


def saturating_code(rp: int) -> np.ndarray:
    """Código explícito (não Haar) para o qual ε'/ε → √|R'| (docs §7.15).
    l = 2, R = C^rp, E = R'⊗E' = C^rp ⊗ C^2 (índice j·2+s):
    V|m> = rp^{-1/2} Σ_k |k>_R ⊗ |k, m>_E  (V†V = 1)."""
    V = np.zeros((rp * (rp * 2), 2), dtype=complex)
    for m in range(2):
        for k in range(rp):
            V[k * (rp * 2) + (k * 2 + m), m] = 1 / np.sqrt(rp)
    return V


def saturating_code_ratio(rp: int) -> tuple[float, float, float]:
    """(ε, ε', ε'/ε) em HS para `saturating_code(rp)` e um passo de emissão com U = identidade
    E → R'⊗E' (unitária, |R'| = rp, |E'| = 2)."""
    V = saturating_code(rp)
    r, e = rp, 2 * rp
    eps = hs_defect_norms(V, r, e)[1]
    V2 = evaporation_step_V(V, np.eye(e), r, rp, 2)
    eps2 = hs_defect_norms(V2, r * rp, 2)[1]
    return eps, eps2, eps2 / eps


def trace_norm(A: np.ndarray) -> float:
    return float(np.linalg.svd(A, compute_uv=False).sum())


def trace_blindness_lower(V: np.ndarray, r: int, e: int, n_states: int, seed: int) -> float:
    """Limite INFERIOR de ε_1 = sup_ρ ‖𝒩ᶜ(ρ) − Tr(ρ)ω‖₁ / ‖ρ‖₁ amostrando `n_states` ρ = |ψ><ψ| − |φ><φ|
    (ψ ⊥ φ aleatórios, ‖ρ‖₁ = 2), ω = 𝒩ᶜ(1/l). Amostragem ⇒ só cota inferior do supremo."""
    l = V.shape[1]
    omega = complementary(V, r, e, np.eye(l) / l)
    rng = np.random.default_rng(seed)
    best = 0.0
    for _ in range(n_states):
        A = rng.normal(size=(l, 2)) + 1j * rng.normal(size=(l, 2))
        Q, _ = np.linalg.qr(A)
        rho = np.outer(Q[:, 0], Q[:, 0].conj()) - np.outer(Q[:, 1], Q[:, 1].conj())
        D = complementary(V, r, e, rho)
        best = max(best, trace_norm(D) / 2.0)
    return best


def dual_trace_check(V: np.ndarray, r: int, e: int, n_states: int, seed: int):
    """Confere `dual_recovery_trace` (Lean, §6.17): para ρ puros aleatórios,
    erro = ‖τ⁻¹𝒩†𝒩(ρ) − ρ‖₁ e cota = τ⁻¹ √|L| (2ε‖ω‖_F + |L|²ε²)‖ρ‖_F, com ε = ε_KL (HS),
    ω = 𝒩ᶜ(1/l), τ = ‖ω‖_F². Devolve (max erro, cota, ε, τ); `n_states` amostras ⇒ erro é cota inferior
    do pior caso."""
    l = V.shape[1]
    omega = complementary(V, r, e, np.eye(l) / l)
    tau = float(np.linalg.norm(omega) ** 2)
    eps = hs_defect_norms(V, r, e)[1]
    Ms = dual_kraus(V, r, e)
    ks = kraus_ops(V, r, e)
    rng = np.random.default_rng(seed)
    worst = 0.0
    for _ in range(n_states):
        v = rng.normal(size=l) + 1j * rng.normal(size=l)
        v /= np.linalg.norm(v)
        rho = np.outer(v, v.conj())
        out = sum(M @ sum(K @ rho @ K.conj().T for K in ks) @ M.conj().T for M in Ms)
        worst = max(worst, trace_norm(out - rho))
    bound = (2 * eps * np.linalg.norm(omega) + l**2 * eps**2) * np.sqrt(l) / tau
    return worst, float(bound), eps, tau


def cptp_completion_check(V: np.ndarray, r: int, e: int, n_states: int, seed: int, c: float | None = None):
    """Espelho de `approx_recovery_cptp_trace` (Lean, §6.18). Com Q = Σ K_a K_a†, τ = ‖ω‖_F²,
    ω = 𝒩ᶜ(1/l) e `c` (padrão: 1/λ_max(Q), o maior c com Δ = 1 − cQ ⪰ 0), constrói
    ℛ(Y) = c 𝒩†(Y) + Tr(ΔY)|u><u| (CPTP). Devolve um dict com
    `lam_over_tau` = λ_max(Q)/τ (a hipótese de c = τ⁻¹ vale sse ≤ 1), `c_tau` = cτ,
    `erro` = max_ρ ‖ℛ(𝒩ρ) − ρ‖₁ sobre `n_states` estados puros (cota inferior do pior caso),
    `cota` = (1+√l)·√l·(c(2ε‖ω‖_F + l²ε²) + |cτ − 1|) (com ‖ρ‖_F = 1) e `ok` (Δ ⪰ 0)."""
    l = V.shape[1]
    ks = kraus_ops(V, r, e)
    omega = complementary(V, r, e, np.eye(l) / l)
    tau = float(np.linalg.norm(omega) ** 2)
    eps = hs_defect_norms(V, r, e)[1]
    Q = sum(K @ K.conj().T for K in ks)
    lam = float(np.linalg.eigvalsh(Q).max())
    if c is None:
        c = 1.0 / lam
    Delta = np.eye(r) - c * Q
    ok = bool(np.linalg.eigvalsh(Delta).min() >= -1e-12)
    u = np.zeros(l, dtype=complex); u[0] = 1
    P = np.outer(u, u.conj())
    rng = np.random.default_rng(seed)
    worst = 0.0
    for _ in range(n_states):
        v = rng.normal(size=l) + 1j * rng.normal(size=l); v /= np.linalg.norm(v)
        rho = np.outer(v, v.conj())
        Y = sum(K @ rho @ K.conj().T for K in ks)
        out = c * sum(K.conj().T @ Y @ K for K in ks) + np.trace(Delta @ Y) * P
        worst = max(worst, trace_norm(out - rho))
    bound = (1 + np.sqrt(l)) * np.sqrt(l) * (c * (2 * eps * np.linalg.norm(omega) + l**2 * eps**2) + abs(c * tau - 1))
    return {"lam_over_tau": lam / tau, "c_tau": c * tau, "erro": worst, "cota": float(bound), "ok": ok}


def cptp_completion_table(es, rs, N: int, n_states: int, seed: int):
    """Tabela da §7.18: um único `default_rng(seed)` compartilhado, percorrendo `es` e depois `rs`
    (ordem do laço). {(e, r): (λmax/τ média, cτ média, erro média, erro dp ddof=1, cota média)} com |L| = 2."""
    rng = np.random.default_rng(seed)
    out = {}
    for e in es:
        for r in rs:
            L, CT, W, B = [], [], [], []
            for _ in range(N):
                V = haar_isometry(2, r, e, rng)
                d = cptp_completion_check(V, r, e, n_states, 1)
                L.append(d["lam_over_tau"]); CT.append(d["c_tau"]); W.append(d["erro"]); B.append(d["cota"])
            out[(e, r)] = (float(np.mean(L)), float(np.mean(CT)), float(np.mean(W)),
                           float(np.std(W, ddof=1)), float(np.mean(B)))
    return out


def trace_scaling_table(l: int, es, rs, N: int, n_states: int, seed: int):
    """Hipótese H6 (docs/VALIDACAO.md): ε₁ (norma de traço, cota INFERIOR por amostragem) em Haar.
    {(e, r): (ε_HS média, dp, ε₁ média, dp, N)} (ddof=1); um único default_rng(seed) na ordem dos laços."""
    rng = np.random.default_rng(seed)
    out = {}
    for e in es:
        for r in rs:
            a, b = [], []
            for _ in range(N):
                V = haar_isometry(l, r, e, rng)
                a.append(hs_defect_norms(V, r, e)[1])
                b.append(trace_blindness_lower(V, r, e, n_states, int(rng.integers(1 << 30))))
            out[(e, r)] = (float(np.mean(a)), float(np.std(a, ddof=1)),
                           float(np.mean(b)), float(np.std(b, ddof=1)), N)
    return out


def dual_recovery_table(l: int, es, rs, N: int, seed: int):
    """Tabela da §6.14: {(e, r): (erro_med, erro_dp, cota_med, cota_dp, razão_mín, cota2_med, cota2_dp, razão2_mín)}
    (ddof=1); cota = DR4 (|E|²ε²), cota2 = refinada DR5 (|L|²ε²)."""
    rng = np.random.default_rng(seed)
    out = {}
    for e in es:
        for r in rs:
            a, b, c = [], [], []
            for _ in range(N):
                V = haar_isometry(l, r, e, rng)
                x = dual_recovery_check(V, r, e)
                a.append(x[0]); b.append(x[1]); c.append(dual_recovery_refined_bound(V, r, e))
            out[(e, r)] = (float(np.mean(a)), float(np.std(a, ddof=1)), float(np.mean(b)),
                           float(np.std(b, ddof=1)), min(bb / aa for aa, bb in zip(a, b)),
                           float(np.mean(c)), float(np.std(c, ddof=1)),
                           min(cc / aa for aa, cc in zip(a, c)))
    return out


if __name__ == "__main__":
    rng = np.random.default_rng(0)
    print("== código [[5,1,3]]: defeito de Knill–Laflamme por tamanho de E ==")
    d = five_qubit_blindness()
    for k in (1, 2, 3):
        vals = [v for env, v in d.items() if len(env) == k]
        print(f"  |E|={k}: max defeito = {max(vals):.3e}, min = {min(vals):.3e}")
    print("\n== Haar: l=2, |E| fixo, variando |R| (recuperação de Petz) ==")
    l, e = 2, 4
    for r in (1, 2, 4, 8, 16, 32):
        Fs, KL = [], []
        for _ in range(8):
            V = haar_isometry(l, r, e, rng)
            Fs.append(entanglement_fidelity(V, r, e, petz_kraus(V, r, e)))
            KL.append(knill_laflamme_defect(V, r, e))
        print(f"  dim R={r:3d}: F_e(Petz∘N) = {np.mean(Fs):.4f},  KL-defeito = {np.mean(KL):.3e}")


def hp_code_from_unitary(U: np.ndarray, k: int, n_b: int, d: int):
    """Código de HP V|m> = (U ⊗ 1_{R_e})(|m> ⊗ |Φ>_{B R_e}) para uma unitária U (2^{k+n_B} × 2^{k+n_B}),
    saída (D, Z) com D = d primeiros qubits. Devolve (V, r, e) com R = D ⊗ R_e, E = Z."""
    n = k + n_b
    T = U.reshape(2**d, 2 ** (n - d), 2**k, 2**n_b) / np.sqrt(2**n_b)
    T = np.transpose(T, (0, 3, 1, 2))            # (D, e, Z, m)
    r, e = 2 ** (d + n_b), 2 ** (n - d)
    return T.reshape(r * e, 2**k), r, e


def hp_code_isometry(k: int, n_b: int, d: int, rng: np.random.Generator, kind: str = "haar",
                     depth: int | None = None):
    """Hayden–Preskill como código (hipótese H7): V : ℂ^{2^k} → (D ⊗ R_e) ⊗ Z,
    V|m> = (U ⊗ 1_{R_e})(|m> ⊗ |Φ>_{B R_e}), com U Haar ou circuito Clifford (H,S,CNOT) em k+n_B qubits.
    R = D ⊗ R_e (radiação coletada, |R| = 2^{d+n_B}), E = Z (resto do buraco negro, |E| = 2^{k+n_B−d}).
    Devolve (V, r, e). Usa `clifford_unitary` de experiments/hayden_preskill."""
    import sys
    from pathlib import Path
    sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "hayden_preskill"))
    from hayden_preskill import clifford_unitary
    n = k + n_b
    U = unitary_group.rvs(2**n, random_state=rng) if kind == "haar" else clifford_unitary(n, rng, depth)
    return hp_code_from_unitary(U, k, n_b, d)


def zz_gate(n: int, a: int, b: int, theta: float) -> np.ndarray:
    """exp(−iθ Z_a Z_b) em n qubits (qubit 0 = bit mais significativo): porta não-Clifford para θ ∉ (π/4)ℤ."""
    idx = np.arange(2**n)
    za = 1 - 2 * ((idx >> (n - 1 - a)) & 1)
    zb = 1 - 2 * ((idx >> (n - 1 - b)) & 1)
    return np.diag(np.exp(-1j * theta * za * zb))


def hp_trace_blindness(V: np.ndarray, r: int, e: int, n_states: int, seed: int) -> float:
    """Cota INFERIOR de ε₁ para l = 2: máximo entre `n_states` ρ aleatórios e os 3 eixos de Pauli
    (ρ = |+><+| − |−><−| etc.; para códigos estabilizadores o supremo costuma estar num eixo de Pauli)."""
    best = trace_blindness_lower(V, r, e, n_states, seed)
    l = V.shape[1]
    if l == 2:
        omega = complementary(V, r, e, np.eye(l) / l)
        for P in (np.array([[0, 1], [1, 0]]), np.array([[0, -1j], [1j, 0]]), np.diag([1.0, -1.0])):
            best = max(best, trace_norm(complementary(V, r, e, P.astype(complex))) / 2.0)
    return best


def hp_clifford_vs_haar_table(k: int, n_b: int, ds, N: int, n_states: int, seed: int):
    """{(kind, d): (ε_HS média, dp, ε₁ média, dp, fração de amostras com ε₁ < 0,05)} (ddof=1),
    um `default_rng(seed)` por `kind` (mesma semente, ordem dos laços)."""
    out = {}
    for kind in ("haar", "clifford"):
        rng = np.random.default_rng(seed)
        for d in ds:
            a, b = [], []
            for _ in range(N):
                V, r, e = hp_code_isometry(k, n_b, d, rng, kind)
                a.append(hs_defect_norms(V, r, e)[1])
                b.append(hp_trace_blindness(V, r, e, n_states, int(rng.integers(1 << 30))))
            b = np.array(b)
            out[(kind, d)] = (float(np.mean(a)), float(np.std(a, ddof=1)), float(b.mean()),
                              float(b.std(ddof=1)), float(np.mean(b < 0.05)))
    return out


def hp_depth_table(k: int, n_b: int, d: int, depths, N: int, n_states: int, seed: int):
    """Hipótese H8: {depth: (ε₁ média, dp, fração com ε₁ < 0,05, N, fração com ε₁ ∉ (0,05; 0,95))} para circuito Clifford (H,S,CNOT)
    de `depth` portas (ddof=1; um default_rng(seed) na ordem dos laços). depth=0 ⇒ U = 1."""
    rng = np.random.default_rng(seed)
    out = {}
    for dep in depths:
        b = np.array([hp_trace_blindness(*hp_code_isometry(k, n_b, d, rng, "clifford", dep), n_states,
                                         int(rng.integers(1 << 30))) for _ in range(N)])
        out[dep] = (float(b.mean()), float(b.std(ddof=1)), float(np.mean(b < 0.05)), N,
                    float(np.mean((b < 0.05) | (b > 0.95))))
    return out


def hp_petz_infidelity(V: np.ndarray, r: int, e: int) -> float:
    """1 − F_e(ℛ_Petz ∘ 𝒩) (decodificação **explícita** por Petz, entrada maximamente emaranhada)."""
    return 1.0 - entanglement_fidelity(V, r, e, petz_kraus(V, r, e))


def hp_haar_nb_table(k: int, n_bs, d: int, N: int, seed: int):
    """Hipótese H12/H13 (Haar): {n_b: (ε_HS média, dp, (1−F_e) média, dp, |R|)} para HP com U de Haar
    (ddof=1; um default_rng(seed) na ordem dos laços). d fixo."""
    rng = np.random.default_rng(seed)
    out = {}
    for nb in n_bs:
        a, b = [], []
        for _ in range(N):
            V, r, e = hp_code_isometry(k, nb, d, rng, "haar")
            a.append(hs_defect_norms(V, r, e)[1]); b.append(hp_petz_infidelity(V, r, e))
        out[nb] = (float(np.mean(a)), float(np.std(a, ddof=1)), float(np.mean(b)), float(np.std(b, ddof=1)), r)
    return out


def logical_pauli(xs, zs) -> np.ndarray:
    """⊗_j X^{xs_j} Z^{zs_j} (fase irrelevante para o PTM diagonal)."""
    X = np.array([[0, 1], [1, 0]], dtype=complex); Zm = np.diag([1.0, -1.0]).astype(complex)
    out = np.eye(1, dtype=complex)
    for a, b in zip(xs, zs):
        out = np.kron(out, np.linalg.matrix_power(X, int(a)) @ np.linalg.matrix_power(Zm, int(b)))
    return out


def petz_ptm(V: np.ndarray, r: int, e: int, k: int):
    """Matriz de transferência de Pauli Λ_ab = Tr(P_a† Λ(P_b))/l de Λ = ℛ_Petz ∘ 𝒩, indexada por
    vetores F₂ (xs, zs) (ordem de itertools.product). Devolve (rotulos, PTM)."""
    import itertools
    l = V.shape[1]
    Ms = petz_kraus(V, r, e); Ks = kraus_ops(V, r, e)
    labs = [(tuple(v[:k]), tuple(v[k:])) for v in itertools.product((0, 1), repeat=2 * k)]
    Ps = [logical_pauli(*lab) for lab in labs]
    T = [M @ K for M in Ms for K in Ks]
    ptm = np.zeros((len(Ps), len(Ps)), dtype=complex)
    for b, Pb in enumerate(Ps):
        out = sum(Tm @ Pb @ Tm.conj().T for Tm in T)
        for a, Pa in enumerate(Ps):
            ptm[a, b] = np.trace(Pa.conj().T @ out) / l
    return labs, ptm


def _psd_sqrt(A: np.ndarray) -> np.ndarray:
    w, v = np.linalg.eigh((A + A.conj().T) / 2)
    return (v * np.sqrt(np.clip(w, 0.0, None))) @ v.conj().T


def env_fidelity_bound_pairs(V: np.ndarray, r: int, e: int):
    """H18 (k=1): para cada par (b, a) de Paulis lógicos que anticomutam devolve
    (Λ_bb(Petz∘N), F_a), com F_a = F(σ_+, σ_-) = ‖√σ_+ √σ_-‖₁ e σ_± o estado do ambiente
    quando a entrada é o autoestado ±1 de P_a. H18: Λ_bb ≤ F_a (coerência vs. fidelidade
    dos estados do ambiente)."""
    labs, ptm = petz_ptm(V, r, e, 1)
    diag = np.real(np.diag(ptm))
    Vt = V.reshape(r, e, 2)
    paulis = [logical_pauli(*lab) for lab in labs]
    herm = [P if np.allclose(P, P.conj().T) else 1j * P for P in paulis]   # XZ é anti-hermitiano
    F = {}
    for a, Pa in enumerate(herm):
        if a == 0:
            continue                                   # identidade
        _, vec = np.linalg.eigh(Pa)
        sig = []
        for j in (0, 1):
            psi = Vt @ vec[:, j]
            sig.append(psi.T @ psi.conj())             # Tr_R
        F[a] = float(np.linalg.svd(_psd_sqrt(sig[0]) @ _psd_sqrt(sig[1]), compute_uv=False).sum())
    out = []
    for b in range(1, len(paulis)):
        for a in F:
            if np.allclose(paulis[a] @ paulis[b], -paulis[b] @ paulis[a]):
                out.append((float(diag[b]), F[a]))
    return out



def direct_term_any_recovery(V: np.ndarray, r: int, e: int, Ms: list[np.ndarray]):
    """H20 (k=1): para uma recuperação arbitrária (Kraus Ms: r -> 2) devolve, para cada par (b,a)
    de Paulis lógicos anticomutantes, (Λ_bb, ‖Λ(|+⟩⟨−|)‖₁, F_a) e F_a como em
    `env_fidelity_bound_pairs`. Dedução no papel (§7.30): ‖Λ(|+⟩⟨−|)‖₁ ≤ F_a, logo Λ_bb ≤ F_a, para
    TODA recuperação."""
    labs, _ = petz_ptm(V, r, e, 1)
    Ps = [logical_pauli(*lab) for lab in labs]
    Ks = kraus_ops(V, r, e)
    T = [M @ K for M in Ms for K in Ks]
    pairs = iter(env_fidelity_bound_pairs(V, r, e))
    out = []
    for b in range(1, 4):
        for a in range(1, 4):
            if not np.allclose(Ps[a] @ Ps[b], -Ps[b] @ Ps[a]):
                continue
            F = next(pairs)[1]
            Ha = Ps[a] if np.allclose(Ps[a], Ps[a].conj().T) else 1j * Ps[a]
            _, vec = np.linalg.eigh(Ha)
            m, p_ = vec[:, 0], vec[:, 1]
            LE = sum(Tm @ np.outer(p_, m.conj()) @ Tm.conj().T for Tm in T)
            D = float(np.linalg.svd(LE, compute_uv=False).sum())      # norma de traço
            lam = float(np.real(sum(np.trace(Ps[b].conj().T @ (Tm @ Ps[b] @ Tm.conj().T)) for Tm in T))) / 2
            out.append((lam, D, F))
    return out


def fe_bound_three_paulis(V: np.ndarray, r: int, e: int) -> float:
    """H21 (k=1): B = (1 + Σ_b min_{a anticomuta com b} F_a)/4, cota (de H20) para F_e de qualquer
    recuperação, com F_a = F(σ_+, σ_-) do Pauli lógico a (`env_fidelity_bound_pairs`)."""
    labs, _ = petz_ptm(V, r, e, 1)
    Ps = [logical_pauli(*lab) for lab in labs]
    it = iter(env_fidelity_bound_pairs(V, r, e))
    tot = 0.0
    for b in range(1, 4):
        tot += min(next(it)[1] for a in range(1, 4) if np.allclose(Ps[a] @ Ps[b], -Ps[b] @ Ps[a]))
    return (1.0 + tot) / 4.0


def fe_gap_nb_table(d: int, n_bs, N: int, seed: int):
    """H22 (Haar, k=1): {n_b: (F_e média, B média, folga B−F_e média, dp (ddof=1), mín folga)},
    com B = `fe_bound_three_paulis` e F_e de Petz. d fixo; um default_rng(seed) na ordem dos laços."""
    rng = np.random.default_rng(seed)
    out = {}
    for nb in n_bs:
        fes, bs = [], []
        for _ in range(N):
            V, r, e = hp_code_isometry(1, nb, d, rng, "haar")
            fes.append(entanglement_fidelity(V, r, e, petz_kraus(V, r, e)))
            bs.append(fe_bound_three_paulis(V, r, e))
        g = np.array(bs) - np.array(fes)
        out[nb] = (float(np.mean(fes)), float(np.mean(bs)), float(g.mean()), float(g.std(ddof=1)), float(g.min()))
    return out


def fe_gap_d_table(n_b: int, ds, N: int, seed: int):
    """H23 (Haar, k=1): {d: (F_e média, B média, folga média, dp (ddof=1), mín folga, |R|, |E|)}.
    n_b fixo; um default_rng(seed) na ordem dos laços."""
    rng = np.random.default_rng(seed)
    out = {}
    for d in ds:
        fes, bs = [], []
        for _ in range(N):
            V, r, e = hp_code_isometry(1, n_b, d, rng, "haar")
            fes.append(entanglement_fidelity(V, r, e, petz_kraus(V, r, e)))
            bs.append(fe_bound_three_paulis(V, r, e))
        g = np.array(bs) - np.array(fes)
        out[d] = (float(np.mean(fes)), float(np.mean(bs)), float(g.mean()), float(g.std(ddof=1)), float(g.min()), r, e)
    return out


def optimal_recovery_fe(V: np.ndarray, r: int, e: int, restarts: int = 4, iters: int = 400,
                        seed: int = 0, m: int | None = None, petz_start: bool = True) -> float:
    """LIMITE INFERIOR da F_e ótima sobre recuperações CPTP, por iteração de Reimpell–Werner:
    F_e = (1/l²) Σ_ij |Tr(R_i K_j)|²; A_i = Σ_j Tr(R_i K_j) K_j† (= M R_i, gradiente); R_i ← A_i (Σ_k A_k†A_k)^{-1/2}.
    Cada iterada é CPTP (no suporte de 𝒩), logo o valor devolvido é factível, mas pode ser máximo
    local. O 1º início é Petz (+ ruído 1e-3), os demais são aleatórios (m = l·r Kraus); devolve o melhor."""
    l = V.shape[1]
    Ks = kraus_ops(V, r, e)
    m = l * r if m is None else m
    rng = np.random.default_rng(seed)
    best = 0.0
    for t in range(restarts):
        if t == 0 and petz_start:                     # início em Petz (+ ruído pequeno nos Kraus extras)
            R = [Mi.copy() for Mi in petz_kraus(V, r, e)]
            R += [1e-3 * (rng.normal(size=(l, r)) + 1j * rng.normal(size=(l, r))) for _ in range(m - len(R))]
        else:
            R = [rng.normal(size=(l, r)) + 1j * rng.normal(size=(l, r)) for _ in range(m)]
        Q = sum(Ri.conj().T @ Ri for Ri in R)
        S = _pinv_sqrt(Q)
        R = [Ri @ S for Ri in R]
        for _ in range(iters):
            A = [sum(np.trace(Ri @ K) * K.conj().T for K in Ks) for Ri in R]
            Q = sum(Ai.conj().T @ Ai for Ai in A)
            S = _pinv_sqrt(Q)
            R = [Ai @ S for Ai in A]
        fe = sum(abs(np.trace(Ri @ K)) ** 2 for Ri in R for K in Ks) / l**2
        best = max(best, float(fe))
    return best


def env_states_pm(V: np.ndarray, r: int, e: int, a: int = 1):
    """Estados do ambiente σ_± = 𝒩^c(|±⟩⟨±|) para os autoestados do Pauli lógico a ∈ {1,2,3}
    (ordem de `petz_ptm` com k=1; XZ é tornado hermitiano por i·P). Devolve (σ_+, σ_-)."""
    labs, _ = petz_ptm(V, r, e, 1)
    P = logical_pauli(*labs[a])
    P = P if np.allclose(P, P.conj().T) else 1j * P
    _, vec = np.linalg.eigh(P)
    Vt = V.reshape(r, e, 2)
    out = []
    for j in (1, 0):
        psi = Vt @ vec[:, j]
        out.append(psi.T @ psi.conj())
    return out[0], out[1]


def env_fidelity_spectral(sig_plus: np.ndarray, e: int) -> float:
    """F(σ_+,σ_-) = Σ_i √(λ_i(2/e − λ_i)), λ_i = autovalores de σ_+, VÁLIDO quando σ_+ + σ_- = (2/e)·1
    (código de Hayden–Preskill: marginal do ambiente com entrada maximamente mista é 1/e)."""
    lam = np.clip(np.linalg.eigvalsh((sig_plus + sig_plus.conj().T) / 2), 0.0, 2.0 / e)
    return float(np.sum(np.sqrt(lam * (2.0 / e - lam))))


def env_spectral_dispersion(V: np.ndarray, r: int, e: int) -> float:
    """q = média sobre os 3 Paulis de (1/|E|) Σ_i u_i(1−u_i), u_i = λ_i |E|/2 (λ_i = autovalores de σ_+).
    q = 0 se os λ_i ∈ {0, 2/|E|} (Clifford: σ_± iguais ou ortogonais) e q = 1/4 se σ_+ = σ_- = 1/|E|
    (cego para esse Pauli). Usada em H27 (refutada)."""
    qs = []
    for a in (1, 2, 3):
        sp, _ = env_states_pm(V, r, e, a)
        u = np.clip(np.linalg.eigvalsh((sp + sp.conj().T) / 2) * e / 2, 0.0, 1.0)
        qs.append(np.sum(u * (1 - u)) / e)
    return float(np.mean(qs))


def pauli_complement_code(p) -> tuple[np.ndarray, int, int]:
    """Código k=1, |E|=2 cujo canal complementar é o canal de Pauli (p_I,p_X,p_Y,p_Z): Stinespring
    V|ψ⟩ = Σ_j (√p_j σ_j|ψ⟩)_E ⊗ |j⟩_R (r=4). Devolve (V, r=4, e=2) com V de forma (r·e, 2) (R maior)."""
    I = np.eye(2, dtype=complex); X = np.array([[0, 1], [1, 0]], complex)
    Y = np.array([[0, -1j], [1j, 0]]); Z = np.diag([1.0, -1.0]).astype(complex)
    G = [np.sqrt(p[j]) * P for j, P in enumerate((I, X, Y, Z))]
    V = np.zeros((8, 2), dtype=complex)
    for j in range(4):
        V[2 * j:2 * j + 2, :] = G[j]
    return V, 4, 2


def env2_pauli_probs(V: np.ndarray, r: int, e: int):
    """Para k=1, |E|=2 (canal complementar unital): M_{ia} = Tr(σ_i (σ_+^a − σ_-^a))/2 (matriz 3×3 real,
    N^c(σ_a)=Σ_i M_ia σ_i); valores singulares COM SINAL s (M = U diag(s) W^T, U,W ∈ SO(3)) e as
    probabilidades (p_I,p_X,p_Y,p_Z) do canal de Pauli equivalente. Devolve (s, p, M)."""
    sig = [np.array([[0, 1], [1, 0]]), np.array([[0, -1j], [1j, 0]]), np.diag([1.0, -1.0])]
    # ordem de labs de petz_ptm (k=1): a=1: Z, a=2: X, a=3: Y(=i·XZ)  → reordena para (X,Y,Z)
    D = {}
    for a in (1, 2, 3):
        sp, sm = env_states_pm(V, r, e, a)
        D[a] = sp - sm
    M = np.zeros((3, 3))
    names = {1: 2, 2: 0, 3: 1}                          # a (rótulo) -> índice em (X,Y,Z)
    for a in (1, 2, 3):
        for i in range(3):
            M[i, names[a]] = np.real(np.trace(sig[i] @ D[a])) / 2.0
    U, sv, Wt = np.linalg.svd(M)
    if np.linalg.det(U) < 0:
        U[:, 2] *= -1; sv = sv.copy(); sv[2] *= -1
    if np.linalg.det(Wt) < 0:
        Wt[2, :] *= -1; sv = sv.copy(); sv[2] *= -1
    # sinal: U diag(|sv|) Wt com U,Wt ∈ SO(3) tem det(M)>0 se produto dos sinais positivo
    s1, s2, s3 = sv
    prob = np.array([1 + s1 + s2 + s3, 1 + s1 - s2 - s3, 1 - s1 + s2 - s3, 1 - s1 - s2 + s3]) / 4.0
    return sv, prob, M


def choi_complementary(V: np.ndarray, r: int, e: int) -> np.ndarray:
    """Choi normalizada do canal complementar, J_c = (id_L ⊗ 𝒩^c)(|Φ⟩⟨Φ|), em L⊗E (L maior), forma
    (l·e)×(l·e): J[(i,a),(j,b)] = (1/l) Σ_r V[r,a,i] conj(V[r,b,j])."""
    l = V.shape[1]
    W = np.transpose(V.reshape(r, e, l), (2, 1, 0)).reshape(l * e, r)
    return W @ W.conj().T / l


def fe_opt_by_fidelity(V: np.ndarray, r: int, e: int, starts: int = 3, seed: int = 0) -> float:
    """max_ω F(J_c, 1_L/l ⊗ ω)² (identidade por entrada de Bény–Oreshkov, citada de memória e NÃO conferida
    na fonte; H34: verificada NUMERICAMENTE, e com prova por Uhlmann em docs/MATEMATICA.md §7.40): deve igualar a F_e ótima. Maximização por L-BFGS-B com
    ω = AA†/Tr(AA†); devolve o melhor de `starts` inícios (limite inferior do máximo)."""
    import scipy.optimize as so
    l = V.shape[1]
    J = choi_complementary(V, r, e)
    sJ = _psd_sqrt(J)
    rng = np.random.default_rng(seed)

    def f(x):
        A = (x[: e * e] + 1j * x[e * e:]).reshape(e, e)
        w = A @ A.conj().T
        w = w / np.trace(w).real
        return -np.linalg.svd(sJ @ _psd_sqrt(np.kron(np.eye(l) / l, w)), compute_uv=False).sum() ** 2

    best = 0.0
    for _ in range(starts):
        res = so.minimize(f, rng.normal(size=2 * e * e), method="L-BFGS-B", options={"maxiter": 400})
        best = max(best, -res.fun)
    return float(best)


def optimal_omega(V: np.ndarray, r: int, e: int, seed: int = 0):
    """ω* que maximiza F(J_c, 1_L/l ⊗ ω)² (H34) e os valores (F²(ω*), F²(σ_E)), com σ_E = 𝒩^c(1/l).
    Início perturbado em √σ_E mais dois aleatórios; devolve (ω*, F²(ω*), F²(σ_E))."""
    import scipy.optimize as so
    l = V.shape[1]
    sJ = _psd_sqrt(choi_complementary(V, r, e))
    Vt = V.reshape(r, e, l)
    sE = np.einsum("rei,rfi->ef", Vt, Vt.conj()) / l
    rng = np.random.default_rng(seed)

    def F2(w):
        return np.linalg.svd(sJ @ _psd_sqrt(np.kron(np.eye(l) / l, w)), compute_uv=False).sum() ** 2

    def to_w(x):
        A = (x[: e * e] + 1j * x[e * e:]).reshape(e, e)
        w = A @ A.conj().T
        return w / np.trace(w).real

    s0 = _psd_sqrt(sE)
    starts = [np.concatenate([s0.real.ravel(), s0.imag.ravel()]) + 1e-3 * rng.normal(size=2 * e * e)]
    starts += [rng.normal(size=2 * e * e) for _ in range(2)]
    best = None
    for x0 in starts:
        res = so.minimize(lambda x: -F2(to_w(x)), x0, method="L-BFGS-B",
                          options={"maxiter": 3000, "ftol": 1e-16, "gtol": 1e-13})
        if best is None or res.fun < best.fun:
            best = res
    return to_w(best.x), float(-best.fun), float(F2(sE))


def fe_lower_closed(V: np.ndarray, r: int, e: int) -> float:
    """Cota inferior fechada da F_e ótima: F(J_c, 1/(l e))² = (Σ_i √λ_i)² / (l·e), λ_i = autovalores de
    J_c (Choi do complementar). É F²(ω=1/e) em (B) e, no modelo HP, coincide com F²(σ_E) (σ_E=1/e,
    §7.35). Não requer recuperação nem otimização (H40)."""
    l = V.shape[1]
    lam = np.clip(np.linalg.eigvalsh(choi_complementary(V, r, e)), 0.0, None)
    return float(np.sqrt(lam).sum() ** 2 / (l * e))


def grad_f2_uniform_norm(V: np.ndarray, r: int, e: int) -> tuple[float, float]:
    """‖P∇F²(ω)‖_F em ω = 1/e (P = projeção nas direções hermitianas de traço nulo, base ortonormal
    de Frobenius, derivadas centrais) e F²(1/e). Devolve (‖G‖_F, F²(1/e)). Custo O(e²) avaliações."""
    l = V.shape[1]
    sJ = _psd_sqrt(choi_complementary(V, r, e))

    def F2(w):
        ev, U = np.linalg.eigh(w)
        sw = (U * np.sqrt(np.clip(ev, 0.0, None))) @ U.conj().T
        return np.linalg.svd(sJ @ np.kron(np.eye(l) / np.sqrt(l), sw), compute_uv=False).sum() ** 2

    basis = []
    for i in range(e):
        for j in range(i + 1, e):
            m = np.zeros((e, e), complex); m[i, j] = m[j, i] = 1 / np.sqrt(2); basis.append(m)
            m = np.zeros((e, e), complex); m[i, j] = -1j / np.sqrt(2); m[j, i] = 1j / np.sqrt(2); basis.append(m)
    for i in range(e - 1):
        m = np.zeros((e, e), complex); m[: i + 1, : i + 1] = np.eye(i + 1); m[i + 1, i + 1] = -(i + 1)
        basis.append(m / np.linalg.norm(m))
    w0 = np.eye(e) / e
    h = 1e-5 / e
    g = np.array([(F2(w0 + h * B) - F2(w0 - h * B)) / (2 * h) for B in basis])
    return float(np.linalg.norm(g)), float(F2(w0))


def pauli_family_cauchy_schwarz(p) -> tuple[float, float, float]:
    """H43: família V_p (u_j=√p_j; índices I,X,Y,Z=0..3).

    Λ_b = 2⟨v,w⟩ e F_a = 2|v||w| com (v,w) as duas metades de u complementares a a, logo Λ_b = F_a·cosα (Cauchy–Schwarz).
    Devolve (máx|Λ_b − F_a cosα| nos 6 pares b≠a, B − F_e(Petz) = ¼Σ_b(min_{a≠b}F_a − Λ_b), mín_b(min_{a≠b}F_a − Λ_b))."""
    u = np.sqrt(np.asarray(p, float)); u0, u1, u2, u3 = u
    lam = {"X": 2 * (u0 * u1 + u2 * u3), "Y": 2 * (u0 * u2 + u1 * u3), "Z": 2 * (u0 * u3 + u1 * u2)}
    s = {"X": u0**2 + u1**2 - u2**2 - u3**2, "Y": u0**2 - u1**2 + u2**2 - u3**2, "Z": u0**2 - u1**2 - u2**2 + u3**2}
    f = {a: float(np.sqrt(max(1 - s[a] ** 2, 0.0))) for a in s}
    pairs = {("X", "Z"): ((u0, u3), (u1, u2)), ("Y", "Z"): ((u0, u3), (u2, u1)),
             ("Z", "X"): ((u0, u1), (u3, u2)), ("Y", "X"): ((u0, u1), (u2, u3)),
             ("X", "Y"): ((u0, u2), (u1, u3)), ("Z", "Y"): ((u0, u2), (u3, u1))}
    err = 0.0
    for (b, a), (v, w) in pairs.items():
        den = np.hypot(*v) * np.hypot(*w)
        cos = np.dot(v, w) / den if den > 0 else 0.0
        err = max(err, abs(lam[b] - f[a] * cos) if den > 0 else 0.0)
    slack = [min(f[a] for a in "XYZ" if a != b) - lam[b] for b in "XYZ"]
    return err, 0.25 * sum(slack), min(slack)
