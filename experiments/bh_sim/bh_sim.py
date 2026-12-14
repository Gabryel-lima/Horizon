"""Simulador leve de evaporação/HP com scrambler local (fase 1, §7.57).

Circuito brickwork local (H/S aleatórios + CNOT) com `n_t` portas T inseridas ao longo do circuito,
ou brickwork de portas de 2 qubits Haar. Qubit 0 = bit mais significativo.
Reaproveita o código de HP e de Petz de `experiments/petz_numerics`.
"""
from __future__ import annotations

import sys
from pathlib import Path

import numpy as np
from scipy.stats import unitary_group

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "petz_numerics"))
import h44_h45 as h  # noqa: E402
import recovery as rc  # noqa: E402

H1 = np.array([[1, 1], [1, -1]], dtype=complex) / np.sqrt(2)
S1 = np.diag([1, 1j])
T1 = np.diag([1, np.exp(1j * np.pi / 4)])


def apply_1q(U: np.ndarray, g: np.ndarray, q: int, n: int) -> np.ndarray:
    """Aplica g ao qubit q de U (n qubits, matriz 2^n × 2^n, à esquerda)."""
    T = U.reshape((2,) * n + (-1,))
    T = np.moveaxis(np.tensordot(g, T, axes=([1], [q])), 0, q)
    return T.reshape(U.shape)


def apply_2q(U: np.ndarray, g: np.ndarray, a: int, b: int, n: int) -> np.ndarray:
    """Aplica g (4×4, ordem (a,b)) aos qubits a,b."""
    T = U.reshape((2,) * n + (-1,))
    g4 = g.reshape(2, 2, 2, 2)
    T = np.tensordot(g4, T, axes=([2, 3], [a, b]))
    T = np.moveaxis(T, [0, 1], [a, b])
    return T.reshape(U.shape)


CNOT = np.array([[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 0, 1], [0, 0, 1, 0]], dtype=complex)


def local_circuit(n: int, layers: int, n_t: int, rng: np.random.Generator) -> np.ndarray:
    """Brickwork local: por camada, H/S/𝟙 aleatório em cada qubit e CNOT em pares alternados;
    `n_t` portas T em posições (camada, qubit) uniformes (com reposição)."""
    spots = [(int(rng.integers(layers)), int(rng.integers(n))) for _ in range(n_t)]
    U = np.eye(2**n, dtype=complex)
    for L in range(layers):
        for q in range(n):
            c = int(rng.integers(3))
            if c == 1:
                U = apply_1q(U, H1, q, n)
            elif c == 2:
                U = apply_1q(U, S1, q, n)
        for q in range(L % 2, n - 1, 2):
            U = apply_2q(U, CNOT, q, q + 1, n)
        for (l, q) in spots:
            if l == L:
                U = apply_1q(U, T1, q, n)
    return U


def haar_brickwork(n: int, layers: int, rng: np.random.Generator) -> np.ndarray:
    U = np.eye(2**n, dtype=complex)
    for L in range(layers):
        for q in range(L % 2, n - 1, 2):
            g = unitary_group.rvs(4, random_state=rng)
            U = apply_2q(U, g, q, q + 1, n)
    return U


def entropy_first_t(psi: np.ndarray, n: int, t: int) -> float:
    """Entropia (bits) dos t primeiros qubits de |ψ⟩."""
    s = np.linalg.svd(psi.reshape(2**t, 2 ** (n - t)), compute_uv=False) ** 2
    s = s[s > 1e-14]
    return float(-(s * np.log2(s)).sum())


def page_entropy_bits(n: int, t: int) -> float:
    """Valor de Page (bits) para t qubits de n (estado Haar puro)."""
    t = min(t, n - t)
    m, big = 2**t, 2 ** (n - t)
    nats = sum(1.0 / j for j in range(big + 1, m * big + 1)) - (m - 1) / (2.0 * big)
    return nats / np.log(2)


def h54(seed0: int = 5401, n: int = 8, N: int = 20):
    """H54: brickwork Haar de profundidade 2n: entropia média vs Page. Linhas: (t, média, Page, |Δ|)."""
    rng = np.random.default_rng(seed0)
    ents = {t: [] for t in range(1, n)}
    for _ in range(N):
        U = haar_brickwork(n, 2 * n, rng)
        psi = U[:, 0]
        for t in ents:
            ents[t].append(entropy_first_t(psi, n, t))
    return [(t, float(np.mean(v)), page_entropy_bits(n, t), abs(float(np.mean(v)) - page_entropy_bits(n, t)))
            for t, v in ents.items()]


def h52_h53(seed0: int = 5201, n_seeds: int = 10, layers: int = 8,
            cases=((1, 4, 2), (2, 3, 2)), ts=(0, 1, 2, 4, 8, 16)):
    """H52/H53: linhas (k, nb, d, n_t, fe, B)."""
    rng = np.random.default_rng(seed0)
    rows = []
    for k, nb, d in cases:
        n = k + nb
        for n_t in ts:
            for _ in range(n_seeds):
                U = local_circuit(n, layers, n_t, np.random.default_rng(int(rng.integers(1 << 30))))
                V, r, e = rc.hp_code_from_unitary(U, k, nb, d)
                fe = rc.entanglement_fidelity(V, r, e, rc.petz_kraus(V, r, e))
                rows.append((k, nb, d, n_t, float(fe), float(h.bound_B(V, r, e, k))))
    return rows


# ---------------- Fase 2: SYK_4 pequeno (§7.58) ----------------
def majoranas(n: int) -> list[np.ndarray]:
    """2n Majoranas (Jordan–Wigner), {χ_i, χ_j} = δ_ij  (χ = (X ou Y)/√2 com cadeia de Z)."""
    X = np.array([[0, 1], [1, 0]], dtype=complex)
    Y = np.array([[0, -1j], [1j, 0]])
    Z = np.diag([1.0, -1.0]).astype(complex)
    I2 = np.eye(2, dtype=complex)
    out = []
    for j in range(n):
        for P in (X, Y):
            ops = [Z] * j + [P] + [I2] * (n - j - 1)
            m = np.eye(1, dtype=complex)
            for o in ops:
                m = np.kron(m, o)
            out.append(m / np.sqrt(2))
    return out


def syk_hamiltonian(n: int, rng: np.random.Generator, xp=np, _cache_max_bytes: float | None = None):
    """H = Σ_{i<j<k<l} J_ijkl χiχjχkχl com J ~ N(0, 6/N³), N = 2n. Os J saem do `rng` na mesma ordem
    em qualquer backend (`xp` = NumPy ou CuPy), então a instância é a mesma na CPU e na GPU.
    Devolve a matriz em `xp`. Usa χiχj e χkχl pré-multiplicados (1 produto por termo em vez de 3)."""
    import itertools
    N = 2 * n
    chi = [xp.asarray(c) for c in majoranas(n)]
    sig = np.sqrt(6.0 / N**3)
    dim = 2**n
    pares = list(itertools.combinations(range(N), 2))
    if _cache_max_bytes is None:      # CPU: 500 MB; GPU: 75% da memória livre da placa
        _cache_max_bytes = 5e8 if xp is np else 0.75 * xp.cuda.runtime.memGetInfo()[0]
    cache = {}
    if len(pares) * dim * dim * 16 <= _cache_max_bytes:
        cache = {p: chi[p[0]] @ chi[p[1]] for p in pares}
    P = (lambda p: cache[p]) if cache else (lambda p: chi[p[0]] @ chi[p[1]])
    H = xp.zeros((dim, dim), dtype=complex)
    for (i, j) in pares:
        acc = None
        for (k, l) in pares:
            if k <= j:
                continue
            term = float(rng.normal(0, sig)) * P((k, l))
            acc = term if acc is None else acc + term
        if acc is not None:
            H += P((i, j)) @ acc
    return (H + H.conj().T) / 2


def syk_unitaries(n: int, ts, rng: np.random.Generator, xp=np) -> dict:
    """{t: e^{-iHt}} (arrays NumPy no host). Diagonaliza em `xp` (GPU se for CuPy)."""
    from bh_backend import to_host
    H = syk_hamiltonian(n, rng, xp)
    E, W = xp.linalg.eigh(H)
    return {t: to_host((W * xp.exp(-1j * E * t)) @ W.conj().T) for t in ts}


SYK_TS = (0.0, 0.5, 1.0, 2.0, 5.0, 10.0, 20.0, 50.0)


def h55_h56(seed_syk: int = 5801, seed_haar: int = 5802, N: int = 20, cases=((1, 4, 2), (2, 3, 2)), ts=SYK_TS):
    """Linhas (família, k, nb, d, t, fe, B); família 'syk' (t em ts) e 'haar' (t = nan)."""
    rs, rh = np.random.default_rng(seed_syk), np.random.default_rng(seed_haar)
    rows = []
    for k, nb, d in cases:
        n = k + nb
        for _ in range(N):
            for t, U in syk_unitaries(n, ts, np.random.default_rng(int(rs.integers(1 << 30)))).items():
                V, r, e = rc.hp_code_from_unitary(U, k, nb, d)
                rows.append(("syk", k, nb, d, t, float(rc.entanglement_fidelity(V, r, e, rc.petz_kraus(V, r, e))),
                             float(h.bound_B(V, r, e, k))))
            U = unitary_group.rvs(2**n, random_state=np.random.default_rng(int(rh.integers(1 << 30))))
            V, r, e = rc.hp_code_from_unitary(U, k, nb, d)
            rows.append(("haar", k, nb, d, float("nan"), float(rc.entanglement_fidelity(V, r, e, rc.petz_kraus(V, r, e))),
                         float(h.bound_B(V, r, e, k))))
    return rows


def fe_petz(V: np.ndarray, r: int, e: int, xp=np) -> float:
    """F_e(ℛ_Petz∘𝒩), mesmo valor de `rc.entanglement_fidelity(V, r, e, rc.petz_kraus(V, r, e))`, sem
    diagonalizar a matriz r×r. Com A = [K_1 … K_e] (r × e·l, K_a = V[:, a, :]) temos 𝒩(𝟙/l) = A A†/l, de posto
    ≤ e·l. Seja G = A†A = Vg Λ Vg† (e·l × e·l). Para cada autovalor λ_i/l > tol de 𝒩(𝟙/l):
    Tr(M_a' K_a) = Σ_i √λ_i Σ_m v_i[a'm]·conj(v_i[am]), e F_e = Σ_{a'a} |Tr(M_a' K_a)|²/l²
    (M_a = l^{-1/2} K_a† S, S = 𝒩(𝟙/l)^{-1/2} no suporte). Custo: eigh de (e·l)², não de r²."""
    l = V.shape[1]
    A = xp.asarray(V).reshape(r, e * l)                  # coluna (a, m) = (K_a)[:, m]
    G = A.conj().T @ A
    lam, Vg = xp.linalg.eigh((G + G.conj().T) / 2)
    keep = lam / l > 1e-10
    X = (Vg[:, keep] * xp.sqrt(xp.sqrt(lam[keep]))).reshape(e, l, -1)   # √λ^{1/2} v_i[(a, m)]
    X = X.reshape(e, -1)
    T = X @ X.conj().T                                   # T[a', a] = Σ_{i,m} √λ_i v_i[a'm] conj(v_i[am])
    return float((xp.abs(T) ** 2).sum()) / l**2


# ---------------- Fase 3: evaporação passo a passo (§7.59) ----------------
def stepwise_unitaries(n: int, d_max: int, tau: float, rng: np.random.Generator, xp=np) -> dict:
    """U_d = Π_{s<d} (𝟙_{2^s} ⊗ W_s), W_s = SYK_4(τ) nos n−s qubits restantes (instância nova por etapa).
    Devolve {d: U_d} para d = 1..d_max."""
    out, U = {}, np.eye(2**n, dtype=complex)
    for s in range(d_max):
        m = n - s
        W = syk_unitaries(m, (tau,), rng, xp)[tau]
        U = np.kron(np.eye(2**s), W) @ U
        out[s + 1] = U.copy()
    return out


def h57_h58(seed_step: int = 5901, seed_haar: int = 5902, N: int = 20, nbs=(3, 4, 5, 6), taus=(2.0, 0.5), k: int = 1):
    """Linhas (família, nb, tau, d, fe, B); família 'passo' e 'haar' (tau = nan)."""
    rs, rh = np.random.default_rng(seed_step), np.random.default_rng(seed_haar)
    rows = []
    for nb in nbs:
        n = k + nb
        dmax = min(5, n - 1)
        for tau in taus:
            for _ in range(N):
                for d, U in stepwise_unitaries(n, dmax, tau, np.random.default_rng(int(rs.integers(1 << 30)))).items():
                    V, r, e = rc.hp_code_from_unitary(U, k, nb, d)
                    rows.append(("passo", nb, tau, d, float(rc.entanglement_fidelity(V, r, e, rc.petz_kraus(V, r, e))),
                                 float(h.bound_B(V, r, e, k))))
        for _ in range(N):
            U = unitary_group.rvs(2**n, random_state=np.random.default_rng(int(rh.integers(1 << 30))))
            for d in range(1, dmax + 1):
                V, r, e = rc.hp_code_from_unitary(U, k, nb, d)
                rows.append(("haar", nb, float("nan"), d, float(rc.entanglement_fidelity(V, r, e, rc.petz_kraus(V, r, e))),
                             float(h.bound_B(V, r, e, k))))
    return rows


def _mean(rows, fam, nb, tau, d):
    sel = [r[4] for r in rows if r[0] == fam and r[1] == nb and r[3] == d and (fam == "haar" or r[2] == tau)]
    return float(np.mean(sel)), (float(np.std(sel, ddof=1)) if len(sel) > 1 else 0.0)


# ---------------- Fase 4: emaranhamento parcial com a radiação antiga (§7.60) ----------------
def hp_partial(U: np.ndarray, k: int, nb: int, d: int, theta: float, with_re: bool):
    """V|m> = (U ⊗ 1_{R_e})(|m> ⊗ |ψ>_{B R_e}), ψ = ⊗_j (cosθ|00> + sinθ|11>) em (B_j, R_e,j).
    Saída: D = d primeiros qubits de U, Z = restantes. with_re: R = (D,R_e), E = Z; senão R = D, E = (Z,R_e).
    Devolve (V, r, e) no formato de `recovery` (linhas (r,e), r major)."""
    n = k + nb
    psi = np.zeros((2**nb, 2**nb), dtype=complex)           # ψ[b, c]
    for j in range(2**nb):
        bits = [(j >> (nb - 1 - q)) & 1 for q in range(nb)]
        psi[j, j] = np.prod([np.cos(theta) if x == 0 else np.sin(theta) for x in bits])
    # Ū[o, m, b] = U[o, (m,b)] ;  out[o, c, m] = Σ_b U[o,(m,b)] ψ[b,c]
    Ut = U.reshape(2**n, 2**k, 2**nb)
    out = np.einsum("omb,bc->ocm", Ut, psi)                  # (o, R_e, m)
    out = out.reshape(2**d, 2 ** (n - d), 2**nb, 2**k)       # (D, Z, R_e, m)
    if with_re:
        T = np.transpose(out, (0, 2, 1, 3))                   # (D, R_e, Z, m)
        r, e = 2**d * 2**nb, 2 ** (n - d)
    else:
        T = out                                               # (D, Z, R_e, m)
        r, e = 2**d, 2 ** (n - d) * 2**nb
    return T.reshape(r * e, 2**k), r, e


def h60(seed: int = 6001, N: int = 20, k: int = 1, nb: int = 4, tau: float = 10.0,
        thetas=(0.0, np.pi / 8, np.pi / 4)):
    """Linhas (theta, d, com_Re, fe)."""
    rng = np.random.default_rng(seed)
    n = k + nb
    rows = []
    for _ in range(N):
        U = syk_unitaries(n, (tau,), np.random.default_rng(int(rng.integers(1 << 30))))[tau]
        for th in thetas:
            for d in range(1, n + 1):
                for with_re in (True, False):
                    V, r, e = hp_partial(U, k, nb, d, th, with_re)
                    rows.append((float(th), d, with_re, float(rc.entanglement_fidelity(V, r, e, rc.petz_kraus(V, r, e)))))
    return rows


# ---------------- H62: Λ_bb vs produto/mínimo das fidelidades do ambiente (§7.62), k = 1 ----------------
def lam_and_F(U, k, nb, d):
    V,r,e=rc.hp_code_from_unitary(U,k,nb,d)
    labs,ptm=rc.petz_ptm(V,r,e,k)
    l=V.shape[1]
    F={}
    for a in labs:
        if not any(a[0]) and not any(a[1]): continue
        H=h._herm_pauli(a); Pp,Pm=(np.eye(l)+H)/2,(np.eye(l)-H)/2
        F[a]=h._fid(rc.complementary(V,r,e,Pp)/np.trace(Pp).real, rc.complementary(V,r,e,Pm)/np.trace(Pm).real)
    out=[]
    for i,bb in enumerate(labs):
        if not any(bb[0]) and not any(bb[1]): continue
        others=[F[a] for a in F if a!=bb]            # k=1: os outros dois Paulis anticomutam com b
        out.append((float(ptm[i,i].real), float(np.prod(others)), float(min(others))))
    return out


def h62(cases=((1, 4, 2), (1, 4, 3), (1, 5, 2)), N: int = 20):
    """Linhas (família, nb, d, max|Λ-produto|, max|Λ-min|) com sementes 6201 (Haar) e 6202 (SYK τ=10)."""
    out = []
    for (k, nb, d) in cases:
        n = k + nb
        for fam, seed in (("haar", 6201), ("syk", 6202)):
            rng = np.random.default_rng(seed + nb * 10 + d)
            dp = dm = 0.0
            for _ in range(N):
                sd = int(rng.integers(1 << 30))
                U = (unitary_group.rvs(2**n, random_state=np.random.default_rng(sd)) if fam == "haar"
                     else syk_unitaries(n, (10.0,), np.random.default_rng(sd))[10.0])
                for lam, prod, mn in lam_and_F(U, k, nb, d):
                    dp, dm = max(dp, abs(lam - prod)), max(dm, abs(lam - mn))
            out.append((fam, nb, d, dp, dm))
    return out


def lam_and_F_k(U, k, nb, d):
    """Para cada b != 0: (Λ_bb do Petz, produto dos F_a anticomutantes, mínimo, média geométrica)."""
    V, r, e = rc.hp_code_from_unitary(U, k, nb, d)
    labs, ptm = rc.petz_ptm(V, r, e, k)
    l = V.shape[1]
    F = {}
    for a in labs:
        if not any(a[0]) and not any(a[1]):
            continue
        H = h._herm_pauli(a)
        Pp, Pm = (np.eye(l) + H) / 2, (np.eye(l) - H) / 2
        F[a] = h._fid(rc.complementary(V, r, e, Pp) / np.trace(Pp).real,
                      rc.complementary(V, r, e, Pm) / np.trace(Pm).real)
    out = []
    for i, bb in enumerate(labs):
        if not any(bb[0]) and not any(bb[1]):
            continue
        fa = np.array([F[a] for a in F if h.sh.symplectic(a, bb) == 1])
        out.append((float(ptm[i, i].real), float(np.prod(fa)), float(fa.min()), float(np.exp(np.mean(np.log(fa))))))
    return out


def h63(cases=((2, 4, 3), (2, 4, 4), (2, 5, 3)), N: int = 20):
    """Linhas (família, nb, d, max|Λ-prod|, max|Λ-min|, max|Λ-geo|, frac(prod>Λ))."""
    out = []
    for (k, nb, d) in cases:
        n = k + nb
        for fam, seed in (("haar", 6301), ("syk", 6302)):
            rng = np.random.default_rng(seed + nb * 10 + d)
            dp = dm = dg = 0.0
            above = tot = 0
            for _ in range(N):
                sd = int(rng.integers(1 << 30))
                U = (unitary_group.rvs(2**n, random_state=np.random.default_rng(sd)) if fam == "haar"
                     else syk_unitaries(n, (10.0,), np.random.default_rng(sd))[10.0])
                for lam, prod, mn, geo in lam_and_F_k(U, k, nb, d):
                    dp, dm, dg = max(dp, abs(lam - prod)), max(dm, abs(lam - mn)), max(dg, abs(lam - geo))
                    above += prod > lam
                    tot += 1
            out.append((fam, nb, d, dp, dm, dg, above / tot))
    return out


if __name__ == "__main__":
    which = sys.argv[1] if len(sys.argv) > 1 else "h52"
    if which == "evap":
        rows = h57_h58()
        print("casos:", len(rows), "max(fe-B):", max(r[4] - r[5] for r in rows))
        for nb in (3, 4, 5, 6):
            for fam, tau in (("passo", 2.0), ("passo", 0.5), ("haar", None)):
                ds = sorted({r[3] for r in rows if r[1] == nb})
                print(nb, fam, tau, [(d, round(_mean(rows, fam, nb, tau, d)[0], 4), round(_mean(rows, fam, nb, tau, d)[1], 4)) for d in ds])
    elif which == "h60":
        rows = h60()
        for th in (0.0, np.pi / 8, np.pi / 4):
            for wr in (True, False):
                print("theta", round(th, 3), "com Re" if wr else "sem Re", [
                    (d, round(float(np.mean([r[3] for r in rows if r[0] == th and r[1] == d and r[2] == wr])), 3),
                     round(float(np.std([r[3] for r in rows if r[0] == th and r[1] == d and r[2] == wr], ddof=1)), 3))
                    for d in range(1, 6)])
    elif which == "syk":
        rows = h55_h56()
        print("casos:", len(rows), "max(fe-B):", max(r[5] - r[6] for r in rows))
        for (k, nb, d) in sorted({r[1:4] for r in rows}):
            for t in SYK_TS:
                sel = [r for r in rows if r[0] == "syk" and r[1:4] == (k, nb, d) and r[4] == t]
                print((k, nb, d), "t", t, "fe média", round(float(np.mean([r[5] for r in sel])), 4), "dp",
                      round(float(np.std([r[5] for r in sel], ddof=1)), 4), "gap média", round(float(np.mean([r[6] - r[5] for r in sel])), 4))
            sel = [r for r in rows if r[0] == "haar" and r[1:4] == (k, nb, d)]
            print((k, nb, d), "Haar fe média", round(float(np.mean([r[5] for r in sel])), 4), "dp",
                  round(float(np.std([r[5] for r in sel], ddof=1)), 4), "N", len(sel))
    elif which == "h54":
        for r in h54():
            print(r)
    else:
        rows = h52_h53()
        print("casos:", len(rows), "max(fe-B):", max(r[4] - r[5] for r in rows))
        for (k, nb, d) in sorted({r[:3] for r in rows}):
            for n_t in sorted({r[3] for r in rows}):
                sel = [r for r in rows if r[:3] == (k, nb, d) and r[3] == n_t]
                g = [r[5] - r[4] for r in sel]
                print((k, nb, d), "n_t", n_t, "gap mediana", round(float(np.median(g)), 4), "fe mediana",
                      round(float(np.median([r[4] for r in sel])), 4))
