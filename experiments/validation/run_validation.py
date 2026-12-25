"""Roteiro de validação (Horizon): confere numericamente (i) as COTAS PROVADAS em Lean e
(ii) as HIPÓTESES ainda não provadas, com sementes fixas e N declarado.

Saída: tabela em Markdown (stdout) e `docs/validacao_resultados.md` com `--write`.
Convenção: tipo T = teorema formalizado (um FAIL indica BUG de enunciado/implementação, não de física);
tipo H = hipótese/observação (um FAIL indica hipótese refutada ou N pequeno demais).
Figura/tabela não é prova; ver docs/VALIDACAO.md.
"""
from __future__ import annotations

import argparse
import sys
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "experiments" / "petz_numerics"))
import recovery as rc  # noqa: E402
import stabilizer_hp as sh  # noqa: E402

SEED = 2026


def t_dual_hs(N: int) -> tuple[bool, str]:
    rng = np.random.default_rng(SEED)
    worst = 0.0
    for e, r in [(2, 16), (3, 32), (4, 32)]:
        for _ in range(N):
            V = rc.haar_isometry(2, r, e, rng)
            err, bound, _, _ = rc.dual_recovery_check(V, r, e)
            worst = max(worst, err / bound)
    return worst <= 1 + 1e-9, f"max(erro/cota)={worst:.3f}"


def t_dual_trace(N: int) -> tuple[bool, str]:
    rng = np.random.default_rng(SEED)
    worst = 0.0
    for e, r in [(2, 32), (3, 32), (4, 64)]:
        for _ in range(N):
            V = rc.haar_isometry(2, r, e, rng)
            err, bound, _, _ = rc.dual_trace_check(V, r, e, 20, 1)
            worst = max(worst, err / bound)
    return worst <= 1 + 1e-9, f"max(erro/cota)={worst:.3f}"


def t_cptp(N: int) -> tuple[bool, str]:
    rng = np.random.default_rng(SEED)
    worst = 0.0
    for e, r in [(2, 32), (3, 64), (4, 64)]:
        for _ in range(N):
            V = rc.haar_isometry(2, r, e, rng)
            d = rc.cptp_completion_check(V, r, e, 20, 1)
            assert d["ok"]
            worst = max(worst, d["erro"] / d["cota"])
    return worst <= 1 + 1e-9, f"max(erro/cota)={worst:.3f}"


def h_cptp_hyp(N: int) -> tuple[bool, str]:
    rng = np.random.default_rng(SEED)
    vals = []
    for _ in range(N):
        V = rc.haar_isometry(2, 64, 2, rng)
        vals.append(rc.cptp_completion_check(V, 64, 2, 1, 1)["lam_over_tau"])
    m = float(np.mean(vals))
    return m > 1.0, f"λ_max(Q)/τ médio={m:.3f} (>1: c=τ⁻¹ NÃO é admissível em Haar)"


def t_step(N: int) -> tuple[bool, str]:
    rng = np.random.default_rng(SEED)
    worst = 0.0
    for e, rp, ep in [(4, 2, 2), (4, 4, 1), (6, 2, 3), (8, 4, 2)]:
        for _ in range(N):
            V = rc.haar_isometry(2, 8, e, rng)
            U = rc.haar_isometry(e, rp, ep, rng)
            eps = rc.hs_defect_norms(V, 8, e)[1]
            eps2 = rc.hs_defect_norms(rc.evaporation_step_V(V, U, 8, rp, ep), 8 * rp, ep)[1]
            worst = max(worst, eps2 / (min(e, np.sqrt(rp)) * eps))
    return worst <= 1 + 1e-9, f"max(ε'/(min(|E|,√|R'|)ε))={worst:.3f}"


def t_tn4(N: int) -> tuple[bool, str]:
    rng = np.random.default_rng(SEED)
    worst = 0.0
    for n in (2, 4, 8):
        for _ in range(N):
            A = rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n))
            worst = max(worst, rc.trace_norm(A) / (np.sqrt(n) * np.linalg.norm(A)))
    return worst <= 1 + 1e-9, f"max(‖A‖₁/(√n‖A‖_F))={worst:.3f}"


def h_scaling(N: int) -> tuple[bool, str]:
    rs = (4, 8, 16, 32, 64)
    d = rc.haar_hs_scaling(2, (4,), rs, N, SEED)
    sl = rc.loglog_slope(rs, [d[(4, r)][0] for r in rs])
    return abs(sl + 0.5) < 0.1, f"inclinação log–log de ε_HS vs |R| = {sl:.3f} (esperado ≈ −0,5)"


def h_delta(N: int) -> tuple[bool, str]:
    t = rc.delta_over_eps2_table((2, 3), 2, (32, 64), N, SEED)
    t.update({(k[0] + 100, k[1]): v for k, v in rc.delta_over_eps2_table((2, 4), 4, (32,), N, SEED).items()})
    m = max(v[0] for v in t.values())
    return m < 0.5, f"max média δ/ε² = {m:.3f} (esperado < 0,5)"


def h_trace_scaling(N: int) -> tuple[bool, str]:
    rs = (16, 64, 256)
    t = rc.trace_scaling_table(2, (4,), rs, max(N, 3), 40, SEED)
    sl = rc.loglog_slope(rs, [t[(4, r)][2] for r in rs])
    return -0.65 <= sl <= -0.35, f"inclinação de ε₁ (traço, cota inf.) vs |R|, |E|=4: {sl:.3f} (critério [−0,65, −0,35])"


def h_clifford_bimodal(N: int) -> tuple[bool, str]:
    t = rc.hp_clifford_vs_haar_table(1, 3, (2,), max(N, 20), 20, SEED + 1)
    h, c = t[("haar", 2)], t[("clifford", 2)]
    ok = h[3] < 0.1 and h[4] == 0.0 and 0.0 < c[4] < 1.0 and c[3] > 0.2
    return ok, f"d=2: Haar ε₁={h[2]:.2f}±{h[3]:.2f}; Clifford ε₁={c[2]:.2f}±{c[3]:.2f}, frac(ε₁<0,05)={c[4]:.2f}"


def h_depth_plateau(N: int) -> tuple[bool, str]:
    t = rc.hp_depth_table(1, 3, 2, (0, 8, 64), max(N, 30) * 2, 10, SEED + 2)
    ok = all(v[4] == 1.0 for v in t.values()) and t[8][2] >= 0.9 and 0.7 <= t[64][2] <= 0.9
    return ok, "; ".join(f"depth={k}: f0={v[2]:.2f}, em {{0,1}}={v[4]:.2f}" for k, v in t.items())


def t_stabilizer_tableau(N: int) -> tuple[bool, str]:
    ok, tot = 0, 0
    for seed in range(10):
        for d, dep in ((1, 30), (2, 120)):
            r1, r2 = np.random.default_rng(seed), np.random.default_rng(seed)
            x, z = sh.clifford_images(4, 1, r1, dep)
            V, r, e = rc.hp_code_isometry(1, 3, d, r2, "clifford", dep)
            eps = rc.hp_trace_blindness(V, r, e, 15, 1)
            tot += 1
            ok += int(((eps < 0.05) or (eps > 0.95)) and sh.leaks(x, z, d) == (eps > 0.5))
    return ok == tot, f"tableau F₂ = unitária (ε₁∈{{0,1}}): {ok}/{tot} circuitos"


def h_stab_independence(N: int) -> tuple[bool, str]:
    ex = sh.uniform_leak_prob_exact(4, 2)
    out, ok = [], True
    for n_b in (3, 12, 48):
        n = 1 + n_b; T = int(40 * n * np.log(n))
        p, se, _ = sh.leak_curve(n_b, 1, 2, (T,), 3000, 100 + n_b)[T]
        ok &= abs(p - 0.18) < 0.02
        if n_b == 3:
            ok &= abs(p - ex) < 3 * se
        out.append(f"n_B={n_b}: {p:.3f}")
    return ok, f"H9 (exato n=4: {ex:.4f}) " + "; ".join(out)


def h_scrambling_slope(N: int) -> tuple[bool, str]:
    ts, ns = [], []
    for n_b in (4, 8, 16, 32):
        n = 1 + n_b; T = int(30 * n * np.log(n))
        cps = sorted(set(int(v) for v in np.geomspace(1, T, 40)))
        c = sh.leak_curve(n_b, 1, 2, cps, 1000, 200 + n_b)
        plat = np.mean([c[x][0] for x in cps[-8:]])
        ts.append(next(x for x in cps if c[x][0] >= 0.5 * plat)); ns.append(n)
    sl = rc.loglog_slope(ns, ts)
    return 0.8 <= sl <= 1.5, f"H10: inclinação de t*(n): {sl:.2f} (critério [0,8; 1,5]); t*={ts}"


def h_union_bound(N: int) -> tuple[bool, str]:
    out, ok = [], True
    for k, d in ((1, 3), (2, 4)):
        n = k + 12; T = int(30 * n * np.log(n))
        p, se, _ = sh.leak_curve(12, k, d, (T,), 3000, 300 + 10 * k + d)[T]
        ub = sh.union_bound(k, n, d)
        ok &= p <= ub + 3 * se
        out.append(f"k={k},d={d}: {p:.3f} ≤ {ub:.3f}")
    return ok, "H11: " + "; ".join(out)


def t_petz_clifford_classification(N: int) -> tuple[bool, str]:
    rng = np.random.default_rng(SEED + 5)
    ok = tot = 0
    for d in (1, 2, 3):
        for _ in range(15):
            seed = int(rng.integers(1 << 30))
            x, z = sh.clifford_images(4, 1, np.random.default_rng(seed), 200)
            V, r, e = rc.hp_code_isometry(1, 3, d, np.random.default_rng(seed), "clifford", 200)
            m = sh.leak_dim(x, z, d)
            tot += 1
            ok += int(abs(rc.hp_petz_infidelity(V, r, e) - (1 - 2.0 ** (-m))) < 1e-8)
    return ok == tot, f"1−F_e(Petz) = 1−2^(−m) em Clifford: {ok}/{tot}"


def h_haar_nb(N: int) -> tuple[bool, str]:
    out, ok = [], True
    for d in (1, 2):
        t = rc.hp_haar_nb_table(1, (3, 4), d, 12, SEED + 7 + d)
        re, ri = t[4][0] / t[3][0], t[4][2] / t[3][2]
        ok &= 0.55 <= re <= 0.9 and abs(ri - 1) < 0.25
        out.append(f"d={d}: ε_HS(4)/ε_HS(3)={re:.2f}, (1−F_e)(4)/(3)={ri:.2f}")
    return ok, "H12/H14: " + "; ".join(out)


def t_petz_subgroup_k2(N: int) -> tuple[bool, str]:
    rng = np.random.default_rng(SEED + 9)
    ok = tot = 0
    for d in (1, 2, 3):
        for _ in range(10):
            seed = int(rng.integers(1 << 30))
            x, z = sh.clifford_images(5, 2, np.random.default_rng(seed), 150)
            V, r, e = rc.hp_code_isometry(2, 3, d, np.random.default_rng(seed), "clifford", 150)
            S = sh.leak_group_size(x, z, d)
            tot += 1
            ok += int(abs(rc.hp_petz_infidelity(V, r, e) - (1 - 1 / S)) < 1e-8)
    return ok == tot, f"H15: 1−F_e = 1−1/|S| (k=2): {ok}/{tot}"


def h_haar_nb_k2(N: int) -> tuple[bool, str]:
    t = rc.hp_haar_nb_table(2, (3, 4), 2, 8, SEED + 11)
    re, ri = t[4][0] / t[3][0], t[4][2] / t[3][2]
    return 0.55 <= re <= 0.9 and abs(ri - 1) < 0.25, f"H16 (k=2,d=2): ε_HS razão={re:.2f}, (1−F_e) razão={ri:.2f}"


def t_ptm_commutant(N: int) -> tuple[bool, str]:
    rng = np.random.default_rng(SEED + 13)
    ok = tot = 0
    worst = 0.0
    for k, nb in ((1, 3), (2, 3)):
        for d in range(1, k + nb):
            for _ in range(4):
                seed = int(rng.integers(1 << 30))
                x, z = sh.clifford_images(k + nb, k, np.random.default_rng(seed), 150)
                V, r, e = rc.hp_code_isometry(k, nb, d, np.random.default_rng(seed), "clifford", 150)
                labs, ptm = rc.petz_ptm(V, r, e, k)
                perp = set(sh.commutant_paulis(sh.leaked_logical_paulis(x, z, d, k), k))
                pred = np.diag([1.0 if lab in perp else 0.0 for lab in labs])
                err = float(np.abs(ptm - pred).max())
                worst = max(worst, err)
                tot += 1
                ok += int(err < 1e-8)
    return ok == tot, f"H17: PTM(Petz∘N) = projeção em S⊥: {ok}/{tot}, erro máx {worst:.1e}"


def h_traceless(N: int) -> tuple[bool, str]:
    out = []
    ok = True
    for e in (2, 3, 7):
        m, _ = rc.max_traceless_norm(e, e, e, 2 if e == 7 else 4, SEED)
        pred = (np.floor(e * e / 2) / e) ** 0.5
        ok &= abs(m - pred) < 1e-4  # e=7: fora da faixa do ajuste (§7.21)
        out.append(f"|E|={e}: {m:.4f} vs {pred:.4f}")
    return ok, "; ".join(out)


def h_trace_vs_hs(N: int) -> tuple[bool, str]:
    n = 8
    V = rc.saturating_code(n)
    eps = rc.hs_defect_norms(V, n, 2 * n)[1]
    e1 = rc.trace_blindness_lower(V, n, 2 * n, 60, 1)
    return (eps < 0.4 and e1 > 0.99), f"ε_HS={eps:.3f}, ε₁≥{e1:.3f} (HS engana)"


def h_env_fidelity_bound(N: int) -> tuple[bool, str]:
    """H18 (todos os pares, k=1): Λ_bb(Petz∘N) ≤ F(σ₊,σ₋) do Pauli anticomutante, Clifford + perturbado."""
    import scipy.linalg as sl
    sys.path.insert(0, str(ROOT / "experiments" / "hayden_preskill"))
    from hayden_preskill import clifford_unitary
    rng = np.random.default_rng(909)
    worst, tot = -1.0, 0
    for i in range(24):
        seed = int(rng.integers(1 << 30))
        U0 = clifford_unitary(4, np.random.default_rng(seed), 100)
        G = rng.normal(size=(16, 16)) + 1j * rng.normal(size=(16, 16))
        G = (G + G.conj().T) / 2
        th = 0.0 if i < 8 else float(rng.uniform(0.02, 0.4))
        W = sl.expm(-1j * th * G / np.linalg.norm(G, 2))
        V, r, e = rc.hp_code_from_unitary(W @ U0, 1, 3, 2)
        for lam, f in rc.env_fidelity_bound_pairs(V, r, e):
            worst = max(worst, lam - f)
            tot += 1
    return worst < 1e-9, f"H18: máx(Λ_bb−F_a)={worst:.1e} em {tot} pares (≤0: cota vale)"


def h_direct_term_any_recovery(N: int) -> tuple[bool, str]:
    """H20 (k=1): ‖Λ(|+⟩⟨−|)‖₁ ≤ F_a e Λ_bb ≤ F_a para recuperações arbitrárias (Petz e isometrias aleatórias)."""
    import scipy.linalg as sl
    from scipy.stats import unitary_group
    sys.path.insert(0, str(ROOT / "experiments" / "hayden_preskill"))
    from hayden_preskill import clifford_unitary
    rng = np.random.default_rng(1618)
    wd, wl, cnt = -9.0, -9.0, 0
    for _ in range(40):
        seed = int(rng.integers(1 << 30))
        U0 = clifford_unitary(4, np.random.default_rng(seed), 100)
        G = rng.normal(size=(16, 16)) + 1j * rng.normal(size=(16, 16))
        G = (G + G.conj().T) / 2
        U = sl.expm(-1j * rng.uniform(0, 0.8) * G / np.linalg.norm(G, 2)) @ U0
        V, r, e = rc.hp_code_from_unitary(U, 1, 3, 2)
        recs = [rc.petz_kraus(V, r, e)]
        for _ in range(3):
            W = unitary_group.rvs(r, random_state=rng)
            recs.append([W.reshape(2, r // 2, r)[:, j, :] for j in range(r // 2)])
        for Ms in recs:
            for lam, D, F in rc.direct_term_any_recovery(V, r, e, Ms):
                wd = max(wd, D - F); wl = max(wl, lam - F); cnt += 1
    return wd < 1e-9 and wl < 1e-9, f"H20: máx(‖Λ(|+⟩⟨−|)‖₁−F)={wd:.1e}, máx(Λ_bb−F)={wl:.1e} em {cnt} pares×recuperações"


def h_fe_bound(N: int) -> tuple[bool, str]:
    """H21 (k=1): F_e(Petz) ≤ (1+Σ_b min_{a⊥b} F_a)/4; saturada em Clifford exato."""
    import scipy.linalg as sl
    from scipy.stats import unitary_group
    sys.path.insert(0, str(ROOT / "experiments" / "hayden_preskill"))
    from hayden_preskill import clifford_unitary
    rng = np.random.default_rng(99)
    worst, gap = -9.0, {"cliff": 0.0, "near": 0.0, "haar": 0.0}
    for kind in gap:
        for _ in range(30):
            if kind == "haar":
                U = unitary_group.rvs(16, random_state=rng)
            else:
                U0 = clifford_unitary(4, np.random.default_rng(int(rng.integers(1 << 30))), 100)
                G = rng.normal(size=(16, 16)) + 1j * rng.normal(size=(16, 16))
                G = (G + G.conj().T) / 2
                U = (sl.expm(-1j * rng.uniform(0.02, 1) * G / np.linalg.norm(G, 2)) if kind == "near" else np.eye(16)) @ U0
            V, r, e = rc.hp_code_from_unitary(U, 1, 3, 2)
            fe = rc.entanglement_fidelity(V, r, e, rc.petz_kraus(V, r, e))
            B = rc.fe_bound_three_paulis(V, r, e)
            worst = max(worst, fe - B); gap[kind] = max(gap[kind], B - fe)
    ok = worst < 1e-9 and gap["cliff"] < 1e-8
    return ok, f"H21: máx(F_e−B)={worst:.1e}; folga máx B−F_e: Clifford {gap['cliff']:.1e}, perturbado {gap['near']:.3f}, Haar {gap['haar']:.3f}"


def h_fe_gap_nb(N: int) -> tuple[bool, str]:
    """H22 (Haar, k=1): folga B−F_e(Petz) estabiliza em n_B (|folga(5)−folga(3)|<0,02), d=1,2."""
    out, ok = [], True
    for d in (1, 2):
        t = rc.fe_gap_nb_table(d, (3, 5), 20, 2222)
        ok &= abs(t[5][2] - t[3][2]) < 0.02 and t[3][4] > -1e-9 and t[5][4] > -1e-9
        out.append(f"d={d}: folga(3)={t[3][2]:.3f}, folga(5)={t[5][2]:.3f}")
    return ok, "H22: " + "; ".join(out)


def h_fe_gap_d(N: int) -> tuple[bool, str]:
    """H23 (Haar, k=1, n_B=3): folga B−F_e(Petz) tem pico em d=1; d=0 e d=3 com folga < 0,05."""
    t = rc.fe_gap_d_table(3, (0, 1, 2, 3), 20, 3333)
    g = {d: v[2] for d, v in t.items()}
    ok = g[0] < 0.05 and g[3] < 0.05 and g[1] == max(g.values()) and all(v[4] > -1e-9 for v in t.values())
    return ok, "H23: folga por d: " + ", ".join(f"d={d}: {g[d]:.4f}" for d in sorted(g))


def h_optimal_recovery(N: int) -> tuple[bool, str]:
    """H24 (Haar, k=1, n_B=3, d=1): F_e(ótimo, limite inferior por Reimpell–Werner) − F_e(Petz) < 0,03."""
    rng = np.random.default_rng(8080)
    dp, db, ok = [], [], True
    for _ in range(6):
        V, r, e = rc.hp_code_isometry(1, 3, 1, rng, "haar")
        pe = rc.entanglement_fidelity(V, r, e, rc.petz_kraus(V, r, e))
        B = rc.fe_bound_three_paulis(V, r, e)
        o = rc.optimal_recovery_fe(V, r, e, restarts=2, iters=400, seed=1)
        ok &= (pe - 1e-9 <= o <= B + 1e-9)
        dp.append(o - pe); db.append(B - o)
    ok &= max(dp) < 0.03
    return ok, f"H24: ótimo(LB)−Petz = {np.mean(dp):.4f} (máx {max(dp):.4f}); B−ótimo = {np.mean(db):.3f} (6 códigos, d=1)"


def h_petz_optimal_env2(N: int) -> tuple[bool, str]:
    """H29 (Haar, k=1): |E|=2 ⇒ Petz exatamente ótimo (ótimo−Petz<1e-12); controle |E|=4 ⇒ gap>1e-8."""
    rng = np.random.default_rng(1212)
    worst = 0.0
    for nb in (2, 3):
        for _ in range(4):
            V, r, e = rc.hp_code_isometry(1, nb, nb, rng, "haar")
            pe = rc.entanglement_fidelity(V, r, e, rc.petz_kraus(V, r, e))
            worst = max(worst, abs(rc.optimal_recovery_fe(V, r, e, restarts=1, iters=300, seed=3, m=8) - pe))
    V, r, e = rc.hp_code_isometry(1, 3, 2, rng, "haar")
    pe = rc.entanglement_fidelity(V, r, e, rc.petz_kraus(V, r, e))
    ctrl = rc.optimal_recovery_fe(V, r, e, restarts=1, iters=300, seed=3, m=16) - pe
    return worst < 1e-12 and ctrl > 1e-8, f"H29: |E|=2: máx|ótimo−Petz|={worst:.1e} (8 códigos); controle |E|=4: {ctrl:.1e}"


def h_pauli_family(N: int) -> tuple[bool, str]:
    """H31/H32 (k=1, |E|=2): Petz ótimo na família de Pauli (3 parâmetros) e HP Haar |E|=2 ≡ Pauli."""
    rng = np.random.default_rng(6161)
    w1 = 0.0
    for p in [rng.dirichlet(np.ones(4)) for _ in range(20)] + [np.array([1.0, 0, 0, 0]), np.array([0.25] * 4)]:
        V, r, e = rc.pauli_complement_code(p)
        pe = rc.entanglement_fidelity(V, r, e, rc.petz_kraus(V, r, e))
        w1 = max(w1, abs(rc.optimal_recovery_fe(V, r, e, restarts=1, iters=300, seed=1, m=16) - pe))
    rng = np.random.default_rng(6262)
    w2, pmin = 0.0, 9.0
    for i in range(6):
        nb = (2, 3, 4)[i % 3]
        V, r, e = rc.hp_code_isometry(1, nb, nb, rng, "haar")
        pe = rc.entanglement_fidelity(V, r, e, rc.petz_kraus(V, r, e))
        _, pr, _ = rc.env2_pauli_probs(V, r, e); pmin = min(pmin, pr.min())
        q = np.clip(pr, 0, None) / np.clip(pr, 0, None).sum()
        V2, r2, e2 = rc.pauli_complement_code(q)
        w2 = max(w2, abs(pe - rc.entanglement_fidelity(V2, r2, e2, rc.petz_kraus(V2, r2, e2))))
    return w1 < 1e-10 and w2 < 1e-8 and pmin > -1e-10, f"H31: máx|ótimo−Petz|={w1:.1e} (22 p); H32: máx|F_e(Haar)−F_e(V_p)|={w2:.1e}, min p={pmin:.2f}"


def h_pauli_cauchy_schwarz(N: int) -> tuple[bool, str]:
    """H43: em V_p, Λ_b = F_a·cosα (Cauchy–Schwarz); B−F_e = ¼Σ(min F − Λ_b) ≥ 0, zero nos casos especiais."""
    rng = np.random.default_rng(1919)
    err, gaps = 0.0, []
    for _ in range(300):
        e1, g, _m = rc.pauli_family_cauchy_schwarz(rng.dirichlet(np.ones(4)))
        err = max(err, e1); gaps.append(g)
    z = max(abs(rc.pauli_family_cauchy_schwarz(p)[1]) for p in ([.25] * 4, [1, 0, 0, 0], [.5, .5, 0, 0], [0, 0, .5, .5]))
    return err < 1e-12 and z < 1e-12 and min(gaps) > 0, f"H43: máx|Λ_b−F_a cosα|={err:.1e} (300 p); B−F_e: mín {min(gaps):.1e}, média {np.mean(gaps):.3f}, máx {max(gaps):.3f}; casos especiais {z:.0e}"


def h_opt_fidelity_identity(N: int) -> tuple[bool, str]:
    """H34 (identidade tipo Bény–Oreshkov): F_e ótima (Reimpell–Werner) = max_ω F(J_c, 1/l⊗ω)²; k=1,2, Haar/Clifford."""
    rng = np.random.default_rng(7373)
    w = 0.0
    for k, nb, d, kind in ((1, 2, 1, "haar"), (1, 3, 2, "haar"), (2, 2, 2, "haar"), (1, 3, 1, "clifford"), (2, 2, 1, "clifford")):
        for _ in range(2):
            V, r, e = rc.hp_code_isometry(k, nb, d, rng, kind, 100)
            o = rc.optimal_recovery_fe(V, r, e, restarts=1, iters=300, seed=1, m=min(4 * e, 2 * (2 ** k) * r))
            w = max(w, abs(o - rc.fe_opt_by_fidelity(V, r, e)))
    return w < 1e-6, f"H34: máx|F_e ótima − max_ω F²|={w:.1e} (10 códigos, k=1,2)"


CHECKS = [
    ("T", "dual_recovery_approx (HS)", t_dual_hs),
    ("T", "dual_recovery_trace (traço)", t_dual_trace),
    ("T", "approxBlind_step (min(|E|,√|R'|))", t_step),
    ("T", "approx_recovery_cptp_trace (canal CPTP, c=1/λmax)", t_cptp),
    ("T", "traceNorm ≤ √n·‖·‖_F (TN4)", t_tn4),
    ("T", "Petz em Clifford: 1−F_e = 1−2^(−m)", t_petz_clifford_classification),
    ("T", "H15: Petz k=2: 1−F_e = 1−1/|S|", t_petz_subgroup_k2),
    ("T", "H17: PTM(Petz∘N) = projeção no comutante de S", t_ptm_commutant),
    ("T", "tableau simplético = unitária (HP Clifford)", t_stabilizer_tableau),
    ("H", "H18: Λ_bb ≤ F(σ₊,σ₋) (códigos aproximados, k=1)", h_env_fidelity_bound),
    ("H", "H20: ‖Λ(|+⟩⟨−|)‖₁ ≤ F(σ₊,σ₋) para toda recuperação (k=1)", h_direct_term_any_recovery),
    ("H", "H21: F_e ≤ (1+Σ_b min_{a⊥b} F_a)/4 (k=1)", h_fe_bound),
    ("H", "H22: folga B−F_e(Petz) estabiliza em n_B (Haar, k=1)", h_fe_gap_nb),
    ("H", "H23: folga B−F_e(Petz) tem pico em d=1 (Haar, k=1)", h_fe_gap_d),
    ("H", "H24: Petz quase ótimo (ótimo−Petz<0,03), B frouxa (Haar, d=1)", h_optimal_recovery),
    ("H", "H29: Petz exatamente ótimo se |E|=2 (Haar, k=1)", h_petz_optimal_env2),
    ("H", "H31/H32: |E|=2, k=1 ≡ canal de Pauli; Petz ótimo (3 parâmetros)", h_pauli_family),
    ("H", "H34: F_e ótima = max_ω F(J_c, 1/l⊗ω)² (tipo Bény–Oreshkov)", h_opt_fidelity_identity),
    ("H", "H43: V_p: Λ_b = F_a cosα (Cauchy–Schwarz); folga de B", h_pauli_cauchy_schwarz),
    ("H", "ε_HS(Haar) ~ |R|^{-1/2}", h_scaling),
    ("H", "δ/ε² < 0,5 (termo linear de DR6)", h_delta),
    ("H", "H6: ε₁ (traço) ~ |R|^{-1/2}", h_trace_scaling),
    ("H", "H7: Clifford bimodal vs Haar concentrado (HP)", h_clifford_bimodal),
    ("H", "H8: Clifford HP, patamar em profundidade", h_depth_plateau),
    ("H", "H9: vazamento Clifford independe de n_B; = contagem exata", h_stab_independence),
    ("H", "H10: tempo de scrambling t*(n)", h_scrambling_slope),
    ("H", "H11: patamar ≤ cota da união", h_union_bound),
    ("H", "H12/H14: ε_HS ~ 2^(−n_B/2) mas 1−F_e independe de n_B (Haar HP)", h_haar_nb),
    ("H", "H16: HP Haar k=2, independência de n_B", h_haar_nb_k2),
    ("H", "norma em traço nulo = √(⌊e²/2⌋/e)", h_traceless),
    ("H", "HS engana: ε_HS→0 mas ε₁≥1", h_trace_vs_hs),
    ("H", "c=τ⁻¹ inadmissível em Haar (λmax(Q)>τ)", h_cptp_hyp),
]


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--N", type=int, default=4, help="realizações por configuração")
    ap.add_argument("--write", action="store_true", help="grava docs/validacao_resultados.md")
    a = ap.parse_args()
    lines = ["| tipo | verificação | resultado | detalhe |", "|---|---|---|---|"]
    fail_t = 0
    fail_h = 0
    for kind, name, fn in CHECKS:
        ok, det = fn(a.N)
        cells = [c.replace("|", "\\|") for c in (kind, name, "PASS" if ok else "FAIL", det)]  # `|` cru quebra a tabela
        lines.append("| " + " | ".join(cells) + " |")
        if not ok:
            fail_t += kind == "T"
            fail_h += kind == "H"
    hdr = f"Semente {SEED}, N={a.N}. FAIL tipo T = bug; FAIL tipo H = hipótese refutada/N insuficiente.\n\n"
    text = hdr + "\n".join(lines) + "\n"
    print(text)
    if a.write:
        (ROOT / "docs" / "validacao_resultados.md").write_text("# Resultados da validação\n\n" + text)
    return 1 if fail_t else 0


if __name__ == "__main__":
    raise SystemExit(main())
