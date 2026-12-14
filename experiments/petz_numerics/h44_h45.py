"""H44/H45 (docs/MATEMATICA.md §7.49): twirl de Petz em k=3 e cota de otimalidade vs. recuperações aleatórias.
Critérios declarados no pré-registro (commit anterior a este arquivo)."""
from __future__ import annotations

import sys
from pathlib import Path

import numpy as np
import scipy.linalg as sl

sys.path.insert(0, str(Path(__file__).resolve().parent))
import recovery as rc
import stabilizer_hp as sh

SEED = 4401
TOL = 1e-8


def clifford_case(k: int, nb: int, d: int, seed: int):
    x, z = sh.clifford_images(k + nb, k, np.random.default_rng(seed), 150)
    V, r, e = rc.hp_code_isometry(k, nb, d, np.random.default_rng(seed), "clifford", 150)
    S = sh.leaked_logical_paulis(x, z, d, k)
    return V, r, e, S


def ptm_error_and_fe(V, r, e, k, S):
    labs, ptm = rc.petz_ptm(V, r, e, k)
    perp = set(sh.commutant_paulis(S, k))
    pred = np.diag([1.0 if lab in perp else 0.0 for lab in labs])
    fe = rc.entanglement_fidelity(V, r, e, rc.petz_kraus(V, r, e))
    return float(np.abs(ptm - pred).max()), abs(fe - 1 / len(S))


def h44(n_per: int = 6):
    rng = np.random.default_rng(SEED)
    rows = []
    for k, nb, d in ((3, 3, 2), (3, 3, 4), (2, 4, 2), (2, 4, 4)):
        for _ in range(n_per):
            seed = int(rng.integers(1 << 30))
            V, r, e, S = clifford_case(k, nb, d, seed)
            ep, ef = ptm_error_and_fe(V, r, e, k, S)
            rows.append((k, nb, d, len(S), ep, ef))
    return rows


def h44c(n_cases: int = 12):
    rng = np.random.default_rng(SEED + 1)
    out = []
    from hayden_preskill import clifford_unitary  # noqa: F401 (path set below)
    for i in range(n_cases):
        k, nb, d = (2, 3, 2) if i % 2 == 0 else (2, 3, 3)
        seed = int(rng.integers(1 << 30))
        x, z = sh.clifford_images(k + nb, k, np.random.default_rng(seed), 150)
        S = sh.leaked_logical_paulis(x, z, d, k)
        import hayden_preskill as hp
        U0 = hp.clifford_unitary(k + nb, np.random.default_rng(seed), 150)
        G = rng.normal(size=(2 ** (k + nb),) * 2) + 1j * rng.normal(size=(2 ** (k + nb),) * 2)
        G = (G + G.conj().T) / 2
        th = float(rng.uniform(0.2, 0.6))
        W = sl.expm(-1j * th * G / np.linalg.norm(G, 2))
        V, r, e = rc.hp_code_from_unitary(W @ U0, k, nb, d)
        ep, _ = ptm_error_and_fe(V, r, e, k, S)
        out.append(ep)
    return out


def h45(n_per: int = 4):
    rng = np.random.default_rng(SEED + 2)
    rows = []
    for k, nb, d in ((1, 3, 1), (1, 3, 2), (2, 3, 2), (2, 3, 3)):
        for _ in range(n_per):
            seed = int(rng.integers(1 << 30))
            V, r, e, S = clifford_case(k, nb, d, seed)
            opt = rc.optimal_recovery_fe(V, r, e, restarts=4, iters=400, seed=seed)
            rows.append((k, nb, d, len(S), opt, opt - 1 / len(S)))
    return rows


if __name__ == "__main__":
    sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "hayden_preskill"))
    which = sys.argv[1] if len(sys.argv) > 1 else "all"
    if which in ("h44", "all"):
        rows = h44()
        print("H44 (k,nb,d,|S|,erro PTM,|Fe-1/|S||):")
        for r_ in rows:
            print("  ", r_[:4], f"{r_[4]:.2e} {r_[5]:.2e}")
        print("  máx erro PTM", max(r_[4] for r_ in rows), "máx erro Fe", max(r_[5] for r_ in rows),
              "| |S|>1 em", sum(r_[3] > 1 for r_ in rows), "/", len(rows))
    if which in ("h44c", "all"):
        c = h44c()
        print("H44c erros:", [f"{v:.1e}" for v in c], "frac>1e-3:", np.mean(np.array(c) > 1e-3))
    if which in ("h45", "all"):
        rows = h45()
        print("H45 (k,nb,d,|S|,opt,opt-1/|S|):")
        for r_ in rows:
            print("  ", r_[:4], f"{r_[4]:.8f} {r_[5]:+.2e}")


def h46(per: int = 4, seed0: int = 4601):
    """H46 (§7.51): otimização só com inícios aleatórios; códigos com |S|>1 por varredura de sementes."""
    rows = []
    for k, nb, d in ((1, 3, 1), (2, 3, 2)):
        found, sd = 0, seed0
        while found < per:
            sd += 1
            V, r, e, S = clifford_case(k, nb, d, sd)
            if len(S) == 1:
                continue
            found += 1
            opt = rc.optimal_recovery_fe(V, r, e, restarts=6, iters=400, seed=sd, petz_start=False)
            rows.append((k, nb, d, sd, len(S), opt, opt - 1 / len(S)))
    return rows


def leaked_from_environment(V, r, e, k, tol=1e-9):
    """S pelo critério intrínseco (§7.50 F3): P ∈ S sse ∃ O em E com V P = (1⊗O) V (mínimos quadrados)."""
    import itertools
    l = V.shape[1]
    A = V.reshape(r, e, l).transpose(1, 0, 2).reshape(e, r * l)
    out = []
    for xs in itertools.product((0, 1), repeat=2 * k):
        P = rc.logical_pauli(xs[:k], xs[k:])
        B = (V @ P).reshape(r, e, l).transpose(1, 0, 2).reshape(e, r * l)
        O = B @ np.linalg.pinv(A, rcond=1e-10)
        if np.abs(O @ A - B).max() < tol:
            out.append(P)
    return out


def choi_diff_twirl(V, r, e, k):
    l = V.shape[1]
    Ms, Ks = rc.petz_kraus(V, r, e), rc.kraus_ops(V, r, e)
    Ts = [M @ K for M in Ms for K in Ks]
    Ss = leaked_from_environment(V, r, e, k)
    tw = [s / np.sqrt(len(Ss)) for s in Ss]
    def choi(kr):
        J = np.zeros((l * l, l * l), dtype=complex)
        for T in kr:
            v = T.reshape(-1)
            J += np.outer(v, v.conj())
        return J
    return float(np.abs(choi(Ts) - choi(tw)).max()), len(Ss)


def h47(per: int = 3, seed0: int = 4701):
    rng = np.random.default_rng(seed0)
    rows = []
    for k, nb, d in ((1, 3, 1), (2, 3, 2), (2, 3, 3), (3, 3, 2)):
        for _ in range(per):
            V, r, e, S = clifford_case(k, nb, d, int(rng.integers(1 << 30)))
            diff, nS = choi_diff_twirl(V, r, e, k)
            rows.append((k, nb, d, nS, len(S), diff))
    return rows


def petz_kraus_sigma(V, r, e, sigma):
    """Kraus do Petz com σ genérico: M_a = σ^{1/2} K_a† 𝒩(σ)^{-1/2}."""
    w, U = np.linalg.eigh(sigma)
    sq = (U * np.sqrt(np.clip(w, 0, None))) @ U.conj().T
    S = rc._pinv_sqrt(rc.channel(V, r, e, sigma))
    return [sq @ K.conj().T @ S for K in rc.kraus_ops(V, r, e)]


def fe_sigma(V, r, e, sigma):
    Ms = petz_kraus_sigma(V, r, e, sigma)
    Ks = rc.kraus_ops(V, r, e)
    return float(sum(abs(np.trace(sigma @ M @ K)) ** 2 for M in Ms for K in Ks))


def h48(seed0: int = 4801):
    """H48: F_e(σ) = (1/|S|) Σ_{s∈S} |Tr(σ P_s)|² para σ de posto cheio (pré-registrado, §7.53)."""
    rng = np.random.default_rng(seed0)
    rows = []
    for k, nb, d in ((2, 3, 2), (2, 3, 3), (3, 3, 2), (2, 4, 2)):
        for _ in range(2):
            seed = int(rng.integers(1 << 30))
            V, r, e, S = clifford_case(k, nb, d, seed)
            l = V.shape[1]
            G = rng.normal(size=(l, l)) + 1j * rng.normal(size=(l, l))
            sigma = G @ G.conj().T
            sigma /= np.trace(sigma).real
            fe = fe_sigma(V, r, e, sigma)
            pred = sum(abs(np.trace(sigma @ rc.logical_pauli(*s))) ** 2 for s in S) / len(S)
            rows.append((k, nb, d, len(S), fe, pred, abs(fe - pred)))
    return rows


def _sigmas(l, rng):
    """Cinco σ de posto cheio (pré-registro H49, §7.54)."""
    out = []
    G = rng.normal(size=(l, l)) + 1j * rng.normal(size=(l, l))
    out.append(G @ G.conj().T)
    G = rng.normal(size=(l, 2 * l)) + 1j * rng.normal(size=(l, 2 * l))
    out.append(G @ G.conj().T)
    out.append(np.diag(rng.uniform(0.1, 1.0, size=l)).astype(complex))
    for eps in (1e-1, 1e-2):
        H = rng.normal(size=(l, l)) + 1j * rng.normal(size=(l, l))
        H = (H + H.conj().T) / 2
        H /= np.linalg.norm(H, 2)
        out.append(np.eye(l) + eps * H)
    return [s / np.trace(s).real for s in out]


H49_CASES = ((1, 3, 2), (2, 3, 2), (2, 3, 3), (3, 3, 2), (2, 4, 2), (2, 4, 3), (3, 4, 2), (3, 5, 2))


def h49(seed0: int = 4901, n_seeds: int = 5, cases=H49_CASES):
    """H49: F_e(σ) >= (1/|S|) Σ_s |Tr σ P_s|² (pré-registrado, §7.54). Linhas: (k,nb,d,|S|,fe,pred)."""
    rng = np.random.default_rng(seed0)
    rows = []
    for k, nb, d in cases:
        for _ in range(n_seeds):
            seed = int(rng.integers(1 << 30))
            V, r, e, S = clifford_case(k, nb, d, seed)
            for sigma in _sigmas(V.shape[1], rng):
                fe = fe_sigma(V, r, e, sigma)
                pred = sum(abs(np.trace(sigma @ rc.logical_pauli(*s))) ** 2 for s in S) / len(S)
                rows.append((k, nb, d, len(S), fe, float(pred)))
    return rows


def h50(seed0: int = 4901, n_seeds: int = 5, cases=H49_CASES):
    """H50: F_e(σ) = F_e(PσP†) para todo Pauli lógico P (pré-registrado, §7.55).
    Linhas: (k,nb,d,|S|,P∈S∪S⊥?,|ΔF|). Mesmas sementes de código de h49; σ Wishart quadrada."""
    import itertools
    rng = np.random.default_rng(seed0)
    rows = []
    for k, nb, d in cases:
        for _ in range(n_seeds):
            seed = int(rng.integers(1 << 30))
            V, r, e, S = clifford_case(k, nb, d, seed)
            l = V.shape[1]
            sigma = _sigmas(l, rng)[0]
            perp = set(sh.commutant_paulis(S, k))
            f0 = fe_sigma(V, r, e, sigma)
            for v in itertools.product((0, 1), repeat=2 * k):
                lab = (tuple(v[:k]), tuple(v[k:]))
                P = rc.logical_pauli(*lab)
                f1 = fe_sigma(V, r, e, P @ sigma @ P.conj().T)
                rows.append((k, nb, d, len(S), lab in perp or lab in set(S), abs(f1 - f0)))
    return rows


def _herm_pauli(lab):
    P = rc.logical_pauli(*lab)
    return P if np.allclose(P, P.conj().T) else 1j * P


def _fid(r1, r2):
    w, U = np.linalg.eigh(r1)
    sq = (U * np.sqrt(np.clip(w, 0, None))) @ U.conj().T
    w, U = np.linalg.eigh(r2)
    sq2 = (U * np.sqrt(np.clip(w, 0, None))) @ U.conj().T
    return float(np.linalg.svd(sq @ sq2, compute_uv=False).sum())


def bound_B(V, r, e, k):
    """B(V) = 4^{-k} (1 + Σ_{b≠0} min_{a: ⟨a,b⟩=1} F_a)  (§7.56)."""
    import itertools
    l = V.shape[1]
    labs = [(tuple(v[:k]), tuple(v[k:])) for v in itertools.product((0, 1), repeat=2 * k)]
    Fa = {}
    for a in labs:
        if not any(a[0]) and not any(a[1]):
            continue
        H = _herm_pauli(a)
        Pp, Pm = (np.eye(l) + H) / 2, (np.eye(l) - H) / 2
        rp = rc.complementary(V, r, e, Pp) / np.trace(Pp).real
        rm = rc.complementary(V, r, e, Pm) / np.trace(Pm).real
        Fa[a] = _fid(rp, rm)
    tot = 1.0
    for b in labs:
        if not any(b[0]) and not any(b[1]):
            continue
        tot += min(Fa[a] for a in Fa if sh.symplectic(a, b) == 1)
    return tot / 4**k


def h51(seed0: int = 5101, n_seeds: int = 8, cases=((1, 3, 2), (2, 3, 2), (2, 4, 2))):
    """H51 (§7.56): F_e(Petz) <= B(V). Linhas: (família, k, nb, d, fe, B)."""
    import sys
    from pathlib import Path
    sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "hayden_preskill"))
    from hayden_preskill import clifford_unitary
    from scipy.stats import unitary_group
    rng = np.random.default_rng(seed0)
    rows = []
    for k, nb, d in cases:
        n = k + nb
        for _ in range(n_seeds):
            fams = {}
            Uc = clifford_unitary(n, np.random.default_rng(int(rng.integers(1 << 30))), 150)
            fams["clifford"] = Uc
            for th in (0.2, 0.5):
                a, b = rng.choice(n, size=2, replace=False)
                fams[f"dopado{th}"] = rc.zz_gate(n, int(a), int(b), th) @ Uc
            fams["haar"] = unitary_group.rvs(2**n, random_state=np.random.default_rng(int(rng.integers(1 << 30))))
            for name, U in fams.items():
                V, r, e = rc.hp_code_from_unitary(U, k, nb, d)
                fe = rc.entanglement_fidelity(V, r, e, rc.petz_kraus(V, r, e))
                rows.append((name, k, nb, d, float(fe), float(bound_B(V, r, e, k))))
    return rows


def _psd_pow(A, p, tol=1e-12):
    w, U = np.linalg.eigh((A + A.conj().T) / 2)
    wp = np.where(w > tol, np.clip(w, 0, None) ** p, 0.0)
    return (U * wp) @ U.conj().T


def sector_projectors(S, k, rng):
    """Projetores conjuntos Π_χ dos H_s (s ∈ S abeliano), por decomposição espectral de Σ r_s H_s."""
    l = 2**k
    M = sum(rng.normal() * _herm_pauli(s) for s in S)
    w, U = np.linalg.eigh(M)
    groups, cur = [], [0]
    for i in range(1, len(w)):
        if abs(w[i] - w[i - 1]) < 1e-8:
            cur.append(i)
        else:
            groups.append(cur); cur = [i]
    groups.append(cur)
    return [U[:, g] @ U[:, g].conj().T for g in groups]


def fe_formula_abelian(sigma, Pis):
    """F_e(σ) = Σ_χ (Tr[σ_χ^{-1/2} Π_χ σ^{3/2} Π_χ])²  (§7.64)."""
    s32 = _psd_pow(sigma, 1.5)
    tot = 0.0
    for P in Pis:
        sc = P @ sigma @ P
        tot += float(np.real(np.trace(_psd_pow(sc, -0.5) @ P @ s32 @ P))) ** 2
    return tot


def h64(seed0: int = 4901, n_seeds: int = 5, cases=H49_CASES):
    """H64 (§7.64). Mesmas sementes de código de h49; σ = primeira de `_sigmas`.
    Linhas: (k,nb,d,|S|,abeliano,n_setores,erro) para |S|>1."""
    rng = np.random.default_rng(seed0)
    rows = []
    for k, nb, d in cases:
        for _ in range(n_seeds):
            seed = int(rng.integers(1 << 30))
            V, r, e, S = clifford_case(k, nb, d, seed)
            sigmas = _sigmas(V.shape[1], rng)
            if len(S) == 1:
                continue
            abel = all(sh.symplectic(a, b) == 0 for a in S for b in S)
            if not abel:
                rows.append((k, nb, d, len(S), False, 0, float("nan")))
                continue
            Pis = sector_projectors(S, k, np.random.default_rng(seed))
            sigma = sigmas[0]
            rows.append((k, nb, d, len(S), True, len(Pis), abs(fe_sigma(V, r, e, sigma) - fe_formula_abelian(sigma, Pis))))
    return rows


if __name__ == "__main__" and len(sys.argv) > 1 and sys.argv[1] == "h48":
    for row in h48():
        print(row)

if __name__ == "__main__" and len(sys.argv) > 1 and sys.argv[1] == "h49":
    import time
    t = time.time()
    rows = h49()
    big = [r for r in rows if r[3] > 1]
    print("pares:", len(rows), "com |S|>1:", len(big), "tempo", round(time.time() - t))
    print("min(fe-pred) |S|>1:", min(r[4] - r[5] for r in big))
    print("min(fe-pred) todos:", min(r[4] - r[5] for r in rows))
    print("razão fe/pred (|S|>1) min/mediana/max:", min(r[4] / r[5] for r in big if r[5] > 1e-12), float(np.median([r[4] / r[5] for r in big if r[5] > 1e-12])), max(r[4] / r[5] for r in big if r[5] > 1e-12))

if __name__ == "__main__" and len(sys.argv) > 1 and sys.argv[1] == "h50":
    rows = h50()
    for name, sel in (("S∪S⊥", [r for r in rows if r[4]]), ("demais", [r for r in rows if not r[4]])):
        print(name, "casos:", len(sel), "max|ΔF|:", max((r[5] for r in sel), default=None), "n(|ΔF|>1e-9):", sum(r[5] > 1e-9 for r in sel))

if __name__ == "__main__" and len(sys.argv) > 1 and sys.argv[1] == "h51":
    rows = h51()
    print("casos:", len(rows), "max(fe-B):", max(r[4] - r[5] for r in rows))
    for fam in sorted({r[0] for r in rows}):
        sel = [r for r in rows if r[0] == fam]
        g = [r[5] - r[4] for r in sel]
        print(fam, len(sel), "folga B-fe min/mediana/max:", min(g), float(np.median(g)), max(g), "fe mediana", float(np.median([r[4] for r in sel])))

if __name__ == "__main__" and len(sys.argv) > 1 and sys.argv[1] == "h64":
    rows = h64()
    ab = [r for r in rows if r[4]]
    print("casos |S|>1:", len(rows), "abelianos:", len(ab), "n_setores==|S|:", sum(r[5] == r[3] for r in ab))
    print("erro máx (abelianos):", max((r[6] for r in ab), default=None))
    for r in ab:
        print(r)
