"""Figuras do relatório (docs/MATEMATICA.md, seção 7). Sementes fixas; saída em docs/figuras/.

Convenções: eixos rotulados com símbolo e unidade; barras de erro = desvio-padrão amostral
(ddof=1) sobre N realizações; guias visuais são marcadas como tal (não são ajustes).
"""
from __future__ import annotations

import sys
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "experiments" / "petz_numerics"))
import recovery as rc  # noqa: E402
sys.path.insert(0, str(ROOT / "experiments" / "figures"))
from figcheck import save_fig as _save  # noqa: E402

OUT = ROOT / "docs" / "figuras"
OUT.mkdir(parents=True, exist_ok=True)
plt.rcParams.update({"mathtext.fontset": "cm", "font.family": "serif", "font.size": 10, "axes.grid": True,
                     "grid.alpha": 0.3, "figure.dpi": 150, "savefig.bbox": "tight"})
C = ["#0072B2", "#D55E00", "#009E73", "#CC79A7"]   # paleta Okabe–Ito (daltônicos)
N = 20


def save_fig(fig, name: str) -> None:
    _save(fig, OUT / name)


def fig_petz() -> None:
    rng = np.random.default_rng(2026)
    l, rs = 2, [1, 2, 4, 8, 16, 32, 64]
    fig, ax = plt.subplots(1, 2, figsize=(10.5, 3.8))
    for c, e in zip(C, (2, 4, 8)):
        inf_m, inf_s, kl_m, kl_s = [], [], [], []
        for r in rs:
            inf, kl = [], []
            for _ in range(N):
                V = rc.haar_isometry(l, r, e, rng)
                inf.append(1 - rc.entanglement_fidelity(V, r, e, rc.petz_kraus(V, r, e)))
                kl.append(rc.knill_laflamme_defect(V, r, e))
            inf_m.append(np.mean(inf)); inf_s.append(np.std(inf, ddof=1))
            kl_m.append(np.mean(kl)); kl_s.append(np.std(kl, ddof=1))
        ax[0].errorbar(rs, inf_m, inf_s, fmt="o-", color=c, capsize=2, label=f"$|E|={e}$")
        ax[1].errorbar(rs, kl_m, kl_s, fmt="s-", color=c, capsize=2, label=f"$|E|={e}$")
    g = np.array(rs, float)
    ax[0].plot(g, 1.5 / g, "k:", label=r"guia $\propto 1/|R|$")
    for a, yl in zip(ax, (r"$1-F_e(R_{\rm Petz}\circ N)$",
                          "defeito de Knill–Laflamme (norma op.)")):
        a.set_xscale("log", base=2); a.set_yscale("log")
        a.set_xlabel(r"dimensão da radiação acessível $|R|$"); a.set_ylabel(yl); a.legend()
    ax[0].set_title("(a) Infidelidade de Petz")
    ax[1].set_title(f"(b) Distância do complemento a cego  [$|L|=2$, N={N}]")
    save_fig(fig, "fig1_petz_vs_R.png")


def fig_five_qubit() -> None:
    V = rc.five_qubit_code()
    import itertools
    ks, mn, mx, fe = [], [], [], []
    for k in range(0, 5):
        vals, fids = [], []
        for env in itertools.combinations(range(5), k):
            if k == 0:
                Vr, r, e = V, 32, 1
            else:
                Vr, r, e = rc.split_qubits(V, 5, env)
            vals.append(rc.knill_laflamme_defect(Vr, r, e))
            fids.append(rc.entanglement_fidelity(Vr, r, e, rc.petz_kraus(Vr, r, e)))
        ks.append(k); mn.append(min(vals)); mx.append(max(vals)); fe.append((min(fids), max(fids)))
    fig, ax = plt.subplots(1, 2, figsize=(9, 3.4))
    ax[0].bar(ks, np.maximum(mx, 1e-17), color=C[0])
    ax[0].set_yscale("log"); ax[0].set_ylim(1e-17, 1)
    ax[0].set_xlabel(r"qubits no ambiente $|E|$ (de 5)"); ax[0].set_ylabel("defeito de KL (máx. sobre subconjuntos)")
    ax[0].set_title(r"(a) Código $[[5,1,3]]$: cego se $|E|\leq 2$")
    ax[0].text(1, 1e-15, "defeito $<10^{-15}$\n(zero numérico)", ha="center", fontsize=8)
    ax[1].bar(ks, [f[0] for f in fe], color=C[2], label=r"mín.")
    ax[1].plot(ks, [f[1] for f in fe], "ko", label=r"máx.")
    ax[1].set_xlabel(r"qubits no ambiente $|E|$"); ax[1].set_ylabel(r"$F_e(R_{\rm Petz}\circ N)$")
    ax[1].set_title("(b) Fidelidade de emaranhamento (Petz)"); ax[1].legend()
    save_fig(fig, "fig2_five_qubit.png")


def fig_page_time() -> None:
    eta = np.linspace(0.2, 4, 300)
    q = eta / (1 + eta)
    fig, ax = plt.subplots(figsize=(5.2, 3.6))
    ax.plot(eta, np.sqrt(q), color=C[0], label=r"$M_P/M_0=\sqrt{\eta/(1+\eta)}$")
    ax.plot(eta, 1 - q**1.5, color=C[1], label=r"$t_P/t_{\rm evap}=1-(\eta/(1+\eta))^{3/2}$")
    e0 = 4 / 3
    ax.axvline(e0, color="k", ls=":"); ax.annotate(r"$\eta=4/3$ (corpo negro 3D)", (e0 + 0.05, 0.12))
    ax.plot([e0], [1 - (e0 / (1 + e0)) ** 1.5], "o", color=C[1])
    ax.set_xlabel(r"entropia emitida por entropia perdida, $\eta$ (parâmetro do MODELO)")
    ax.set_ylabel("fração (adimensional)"); ax.set_title("Tempo de Page sob H1–H3 (independe de $M_0$)")
    ax.legend(); save_fig(fig, "fig3_page_time.png")


def fig_evaporation() -> None:
    rows = rc.five_qubit_timeline()
    t = [r["t"] for r in rows]
    fig, ax = plt.subplots(1, 2, figsize=(9, 3.4))
    ax[0].plot(t, [r["S_R"] for r in rows], "o-", color=C[0], label=r"$S(R_t)$")
    ax[0].plot(t, [r["S_LR"] for r in rows], "s-", color=C[1], label=r"$S(L'R_t)$")
    ax[0].set_xlabel(r"qubits emitidos $t$"); ax[0].set_ylabel("entropia (bits)")
    ax[0].set_title(r"(a) Curva de Page em degrau, $[[5,1,3]]$"); ax[0].legend()
    ax[1].bar(t, [r["I"] for r in rows], color=C[2])
    ax[1].axvline(2.5, color="gray", ls="--", lw=1, label="guia visual: $t=3$")
    ax[1].set_xlabel(r"qubits emitidos $t$"); ax[1].set_ylabel(r"$I(L':R_t)$ (bits)")
    ax[1].set_title(r"(b) Informação mútua: salto em $t=3$ (exato, $N=1$)"); ax[1].legend()
    save_fig(fig, "fig4_evaporation_timeline.png")


def fig_haar_scaling() -> None:
    l, es, rs, Nn = 2, (2, 4, 8), (2, 4, 8, 16, 32, 64), 20
    d = rc.haar_hs_scaling(l, es, rs, Nn, 2026)
    fig, ax = plt.subplots(figsize=(4.8, 3.6))
    for c, e in zip(C, es):
        m = np.array([d[(e, r)][0] for r in rs]); sd = np.array([d[(e, r)][1] for r in rs])
        ax.errorbar(rs, m, yerr=sd, fmt="o-", color=c, capsize=2,
                    label=rf"$|E|={e}$, ajuste $|R|^{{{rc.loglog_slope(rs, m):.2f}}}$")
    rr = np.array(rs, float)
    ax.plot(rr, 1.2 * rr ** -0.5, "k:", label=r"guia visual $\propto|R|^{-1/2}$")
    ax.set_xscale("log"); ax.set_yscale("log")
    ax.set_xticks(rs); ax.set_xticklabels([str(r) for r in rs]); ax.minorticks_off()
    ax.set_xlabel(r"$|R|$"); ax.set_ylabel(r"$\varepsilon_{\rm HS}$ (norma HS$\to$HS)")
    ax.set_title(rf"Haar, $|L|={l}$, $N={Nn}$ (média $\pm$ desvio-padrão)"); ax.legend(fontsize=7)
    save_fig(fig, "fig5_haar_hs_scaling.png")


def fig_haar_l_e() -> None:
    Nn = 8
    fig, ax = plt.subplots(1, 2, figsize=(9, 3.5))
    es = (2, 4, 8, 16, 32)
    for c, r in zip(C, (2, 4)):
        d = rc.haar_hs_scaling(2, es, (r,), Nn, 7)
        m = np.array([d[(e, r)][0] for e in es]); sd = np.array([d[(e, r)][1] for e in es])
        ax[0].errorbar(es, m, yerr=sd, fmt="o-", color=c, capsize=2, label=rf"$|R|={r}$")
        ax[0].axhline(r ** -0.5, color=c, ls=":", lw=1)
    ax[0].set_xscale("log"); ax[0].set_xticks(es); ax[0].set_xticklabels([str(e) for e in es]); ax[0].minorticks_off()
    ax[0].set_ylim(0, 1)
    ax[0].set_xlabel(r"$|E|$"); ax[0].set_ylabel(r"$\varepsilon_{\rm HS}$")
    ax[0].set_title(rf"(a) $|L|=2$; pontilhado = guia visual $|R|^{{-1/2}}$ ($N={Nn}$)", fontsize=9); ax[0].legend()
    ls, r0, e0 = (2, 4, 8), 16, 4
    m, sd = [], []
    for l in ls:
        v = rc.haar_hs_scaling(l, (e0,), (r0,), Nn, 7)[(e0, r0)]
        m.append(v[0]); sd.append(v[1])
    ax[1].errorbar(ls, m, yerr=sd, fmt="o-", color=C[2], capsize=2, label=r"$\varepsilon_{\rm HS}$")
    ax[1].plot(ls, np.sqrt(np.array(ls) / r0), "k:", label=r"guia visual $\sqrt{|L|/|R|}$")
    ax[1].set_xscale("log"); ax[1].set_xticks(ls); ax[1].set_xticklabels([str(x) for x in ls]); ax[1].minorticks_off()
    ax[1].set_xlabel(r"$|L|$"); ax[1].set_ylabel(r"$\varepsilon_{\rm HS}$")
    ax[1].set_title(rf"(b) $|R|={r0}$, $|E|={e0}$ ($N={Nn}$)", fontsize=9); ax[1].legend()
    save_fig(fig, "fig6_haar_l_e.png")


def fig_emission_step() -> None:
    Nn = 10
    fig, ax = plt.subplots(1, 2, figsize=(9, 3.5))
    es = (4, 8, 16, 32)
    m, sd = [], []
    for e in es:
        v = rc.step_blind_ratio_table(2, e, 2, e // 2, (16,), Nn, 11)[16]
        m.append(v[0]); sd.append(v[1])
    ax[0].errorbar(es, m, yerr=sd, fmt="o-", color=C[0], capsize=2, label=r"medido $\varepsilon'/\varepsilon$ (Haar)")
    ax[0].plot(es, es, "k--", lw=1, label=r"cota provada $|E|$")
    ax[0].set_xscale("log"); ax[0].set_yscale("log"); ax[0].set_ylim(0.3, 60); ax[0].set_xticks(es)
    ax[0].set_xticklabels([str(e) for e in es]); ax[0].minorticks_off()
    ax[0].set_xlabel(r"$|E|$"); ax[0].set_ylabel(r"$\varepsilon'/\varepsilon$")
    ax[0].set_title(rf"(a) $|R|=16$, $|L|=2$, $|R'|=2$ ($N={Nn}$)", fontsize=9); ax[0].legend(fontsize=8)
    es2 = (2, 3, 4, 5)
    mx = [rc.max_traceless_norm(e, e, e, 4, 2026)[0] for e in es2]
    ax[1].plot(es2, mx, "o-", color=C[1], label=r"máx. numérico $\sup_U\|\Phi_U|_{\rm tl}\|$")
    ax[1].plot(es2, np.sqrt(np.floor(np.array(es2) ** 2 / 2) / np.array(es2)), "k:", label=r"guia visual $\sqrt{\lfloor|E|^2/2\rfloor/|E|}$")
    ax[1].plot(es2, es2, "k--", lw=1, label=r"cota provada $|E|$")
    ax[1].set_xlabel(r"$|E|$"); ax[1].set_ylabel(r"norma HS$\to$HS em traço nulo")
    ax[1].set_xticks(es2)
    ax[1].set_title("(b) otimização local, 4 sementes (desvio $<10^{-6}$)", fontsize=9); ax[1].legend(fontsize=8)
    save_fig(fig, "fig7_emission_step.png")


def fig_stabilizer_hp() -> None:
    import stabilizer_hp as sh
    fig, ax = plt.subplots(1, 3, figsize=(13, 3.8), gridspec_kw={"wspace": 0.38})
    S = 1500
    for i, n_b in enumerate((4, 8, 16, 32, 64)):
        n = 1 + n_b; T = int(30 * n * np.log(n))
        cps = sorted(set(int(v) for v in np.geomspace(1, T, 40)))
        c = sh.leak_curve(n_b, 1, 2, cps, S, 200 + n_b)
        ax[0].errorbar(cps, [c[x][0] for x in cps], yerr=[c[x][1] for x in cps], fmt="-", lw=1, capsize=0,
                       color=plt.cm.viridis(i / 4), label=rf"$n_B={n_b}$")
    ax[0].set_xscale("log"); ax[0].set_xlabel("profundidade (nº de portas)")
    ax[0].set_ylabel(r"$P(\varepsilon_1=1)$"); ax[0].legend(fontsize=7)
    ax[0].set_title(rf"(a) $k=1,d=2$; barras: erro-padrão binomial ($S={S}$)", fontsize=9)
    ds = np.arange(1, 7)
    for k, col in zip((1, 2), C):
        pe = []
        for d in ds:
            nb = 12; n = k + nb; T = int(30 * n * np.log(n))
            pe.append(sh.leak_curve(nb, k, int(d), (T,), 3000, 300 + 10 * k + int(d))[T][:2])
        ax[1].errorbar(ds, [v[0] for v in pe], yerr=[v[1] for v in pe], fmt="o", color=col, capsize=2,
                       label=rf"circuito, $k={k}$ ($n_B=12$)")
        ax[1].plot(ds, [(4**k - 1) * 4.0 ** (-int(d)) for d in ds], "--", color=col, lw=1, label=rf"cota da união $k={k}$")
    ax[1].set_yscale("log"); ax[1].set_xlabel(r"$d$ (qubits de radiação coletados)"); ax[1].set_ylabel(r"$P(\varepsilon_1=1)$")
    ax[1].set_ylim(3e-4, 2); ax[1].set_title("(b) patamar vs cota da união (guia, não ajuste)", fontsize=9); ax[1].legend(fontsize=7)
    ts, ns = [], []
    for n_b in (4, 8, 16, 32, 64):
        n = 1 + n_b; T = int(30 * n * np.log(n))
        cps = sorted(set(int(v) for v in np.geomspace(1, T, 45)))
        c = sh.leak_curve(n_b, 1, 2, cps, S, 200 + n_b)
        plat = np.mean([c[x][0] for x in cps[-8:]])
        ts.append(next(x for x in cps if c[x][0] >= 0.5 * plat)); ns.append(n)
    ax[2].loglog(ns, ts, "o-", color=C[2], label=r"$t^*$ (metade do patamar)")
    ax[2].loglog(ns, np.array(ns) * np.log(ns), "k:", label=r"guia visual $n\ln n$ (escala livre)")
    ax[2].loglog(ns, np.array(ns) * 2.0, "k--", lw=1, label=r"guia visual $\propto n$")
    ax[2].set_xticks(ns); ax[2].set_xticklabels([str(v) for v in ns]); ax[2].minorticks_off(); ax[2].set_xlabel(r"$n=k+n_B$"); ax[2].set_ylabel(r"$t^*$ (portas)"); ax[2].legend(fontsize=7)
    ax[2].set_title(f"(c) tempo de scrambling; $S={S}$ por ponto", fontsize=9)
    save_fig(fig, "fig8_stabilizer_hp.png")


def fig_teorema_cego() -> None:
    """Teorema 1 em dados: quão cego é E (defeito de KL) × quão bem R recupera/reconstrói (Petz).

    Cada ponto é um código V (l=2). Haar: sementes fixas, N=12 por configuração (r,e). Código de 5 qubits:
    todos os subconjuntos E de 1 a 3 qubits. No defeito exato 0 (zero numérico, < 1e-15) a fidelidade é 1
    e o resíduo de reconstrução é 0 (THEOREM em Lean); fora disso a relação contínua é só evidência (MODEL).
    """
    import itertools
    FLOOR = 1e-16                                  # zero numérico: desenhado nesta linha, em escala log
    X_ = np.array([[0, 1], [1, 0]], dtype=complex)
    Z_ = np.array([[1, 0], [0, -1]], dtype=complex)

    def medida(V, r, e):
        eps = rc.knill_laflamme_defect(V, r, e)
        Ms = rc.petz_kraus(V, r, e)
        inf = 1.0 - rc.entanglement_fidelity(V, r, e, Ms)
        res = max(max(rc.reconstruction_residuals(V, r, e, Ms, O)) for O in (X_, Z_))
        return max(eps, FLOOR), max(inf, FLOOR), max(res, FLOOR)

    rng = np.random.default_rng(1101)
    haar = [medida(rc.haar_isometry(2, r, e, rng), r, e)
            for (r, e) in [(4, 2), (4, 4), (8, 2), (8, 4), (8, 8), (16, 4)] for _ in range(12)]
    V5 = rc.five_qubit_code()
    cinco = {k: [] for k in (1, 2, 3)}
    for k in (1, 2, 3):
        for env in itertools.combinations(range(5), k):
            Vr, r, e = rc.split_qubits(V5, 5, env)
            cinco[k].append(medida(Vr, r, e))
    # códigos aproximadamente cegos: 5 qubits (|E|=2, cego exato) + perturbação gaussiana t, reortogonalizado
    pert = []
    for env in [(3, 4), (0, 1), (1, 3)]:
        for t in np.logspace(-8, 0, 17):
            G = rng.normal(size=V5.shape) + 1j * rng.normal(size=V5.shape)
            Q, _ = np.linalg.qr(V5 + t * G / np.linalg.norm(G, 2))
            Vr, r, e = rc.split_qubits(Q[:, :2], 5, env)
            pert.append(medida(Vr, r, e))
    P = np.array(pert)
    H = np.array(haar)
    fig, ax = plt.subplots(1, 2, figsize=(10, 4.2), constrained_layout=True)
    for j, (idx, yl, tit) in enumerate([(1, r"$1-F_e(\mathcal{R}_{\mathrm{Petz}}\circ\mathcal{N})$", "(a) erro de recuperação"),
                                       (2, r"$\max_{O\in\{X,Z\}}\Vert(O_R\otimes 1)V-VO\Vert$", "(b) erro de reconstrução de $O$")]):
        ax[j].scatter(H[:, 0], H[:, idx], s=14, color=C[0], alpha=0.7, label=r"códigos de Haar ($N=72$)")
        ax[j].scatter(P[:, 0], P[:, idx], s=16, color=C[3], marker="o", edgecolor="black", lw=0.4, alpha=0.85,
                      label=r"5 qubits $|E|=2$ + perturbação ($N=51$)")
        for k, cor, mk in [(1, C[2], "s"), (2, C[2], "D"), (3, C[1], "^")]:
            A = np.array(cinco[k])
            ax[j].scatter(A[:, 0], A[:, idx], s=34, color=cor, marker=mk, edgecolor="black", lw=0.6,
                          label=rf"5 qubits, $|E|={k}$")
        ax[j].set_xscale("log"); ax[j].set_yscale("log")
        ax[j].set_xlim(5e-17, 2); ax[j].set_ylim(5e-17, 2)
        ax[j].set_xlabel(r"defeito de cegueira $\varepsilon$ (KL)"); ax[j].set_ylabel(yl); ax[j].set_title(tit, fontsize=10)
        ax[j].set_xticks([1e-16, 1e-12, 1e-8, 1e-4, 1]); ax[j].set_yticks([1e-16, 1e-12, 1e-8, 1e-4, 1])
        ax[j].set_xticklabels([r"$\leq10^{-16}$", r"$10^{-12}$", r"$10^{-8}$", r"$10^{-4}$", r"$1$"])
        ax[j].set_yticklabels([r"$\leq10^{-16}$", r"$10^{-12}$", r"$10^{-8}$", r"$10^{-4}$", r"$1$"])
    ax[1].legend(fontsize=7, loc="upper left", bbox_to_anchor=(1.02, 1.0), borderaxespad=0)
    save_fig(fig, "fig11_teorema_cego.png")


if __name__ == "__main__":
    fig_petz(); fig_five_qubit(); fig_page_time(); fig_evaporation(); fig_haar_scaling(); fig_haar_l_e(); fig_emission_step(); fig_stabilizer_hp(); fig_teorema_cego()
    print("figuras em", OUT)
