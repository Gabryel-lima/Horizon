"""Gráficos dos experimentos de evaporação a partir dos JSON de `bh_run.py` e `bh_scale.py`.

Convenções do projeto: eixos com símbolo, barras de erro = desvio-padrão amostral (ddof=1) com N declarado,
guias visuais marcados como tal, paleta Okabe–Ito, e `save_fig` (recusa figuras com texto sobreposto).
Uso:  python bh_plot.py run|scale arquivo.json | scale-parcial arquivo.json.parcial.jsonl   (o PNG sai ao lado do JSON)
"""
from __future__ import annotations

import json
import sys
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from matplotlib.ticker import MaxNLocator

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "figures"))
from figcheck import save_fig  # noqa: E402

plt.rcParams.update({"mathtext.fontset": "cm", "font.family": "serif", "font.size": 10, "axes.grid": True,
                     "grid.alpha": 0.3, "figure.dpi": 150, "savefig.bbox": "tight"})
C = ["#0072B2", "#D55E00", "#009E73", "#CC79A7", "#E69F00", "#56B4E9"]   # Okabe–Ito


def _ms(v):
    v = np.asarray(v, float)
    return float(v.mean()), (float(v.std(ddof=1)) if len(v) > 1 else 0.0)


def plot_run(json_path: str, png_path: str | None = None) -> str:
    """F_e médio (± dp) vs d para cada nb: evaporação passo a passo (por τ) contra Haar."""
    data = json.load(open(json_path))
    rows = data["rows"]
    nbs = sorted({r[1] for r in rows})
    fig, axs = plt.subplots(1, len(nbs), figsize=(3.6 * len(nbs) + 0.8, 3.9), sharey=True, constrained_layout=True)
    axs = np.atleast_1d(axs)
    series = sorted({(r[0], r[2]) for r in rows}, key=lambda x: (x[0] != "passo", x[1] or 0))
    cores = {s: C[i % len(C)] for i, s in enumerate(series)}
    for ax, nb in zip(axs, nbs):
        for fam, tau in series:
            ds = sorted({r[3] for r in rows if r[1] == nb and r[0] == fam and r[2] == tau})
            if not ds:
                continue
            ms = [_ms([r[4] for r in rows if r[1] == nb and r[0] == fam and r[2] == tau and r[3] == d]) for d in ds]
            lab = rf"SYK passo a passo, $\tau={tau:g}$" if fam == "passo" else "Haar"
            ax.errorbar(ds, [m for m, _ in ms], yerr=[s for _, s in ms], marker="o" if fam == "passo" else "s",
                        ms=4, lw=1.4, capsize=2.5, color=cores[(fam, tau)], label=lab,
                        ls="-" if fam == "passo" else "--")
        d0 = min(r[3] for r in rows if r[1] == nb)
        n_inst = sum(1 for r in rows if r[1] == nb and r[0] == "haar" and r[3] == d0)   # instâncias por série
        ax.set_title(rf"$n_B={nb}$ ($N={n_inst}$)")
        ax.set_xlabel(r"$d$ (qubits coletados)")
        ax.xaxis.set_major_locator(MaxNLocator(integer=True))
        ax.set_ylim(0, 1.05)
    axs[0].set_ylabel(r"$F_e$")
    h, l = axs[0].get_legend_handles_labels()
    fig.legend(h, l, loc="outside lower center", ncol=min(len(l), 3), fontsize=8, frameon=False)
    png = png_path or str(Path(json_path).with_suffix(".png"))
    save_fig(fig, png)
    plt.close(fig)
    return png


NOTA_PARCIAL = ("EXECUÇÃO INCOMPLETA\n"
                "Rodada reduzida: sem computador\n"
                "quântico, o custo clássico ($\\sim4^n$)\n"
                "impede a execução completa.\n"
                "Estimativa pequena (só $(k,n_B)=(1,9)$,\n"
                "$N$ instâncias prontas ao parar).")


def plot_scale(json_path: str, png_path: str | None = None) -> str:
    """1 − F_e vs d (escala log) por (k, n_B), com o ajuste exponencial (guia visual)."""
    return _plot_scale_data(json.load(open(json_path)), png_path or str(Path(json_path).with_suffix(".png")))


def plot_scale_parcial(jsonl_path: str, png_path: str | None = None) -> str:
    """Igual a `plot_scale`, mas a partir do checkpoint `.parcial.jsonl` de `bh_scale.py` (execução
    interrompida), com aviso de execução incompleta no próprio gráfico."""
    import bh_scale                                                   # só aqui (precisa de scipy)
    rows = [json.loads(ln) for ln in Path(jsonl_path).read_text().splitlines() if ln.strip()]
    cfgs = sorted({(r[0], r[1]) for r in rows})
    fits = [f for (k, nb) in cfgs if (f := bh_scale.fit(rows, k, nb))]
    png = png_path or jsonl_path.replace(".json.parcial.jsonl", "_parcial.png")
    return _plot_scale_data({"rows": rows, "fits": fits}, png, nota=NOTA_PARCIAL)


def _plot_scale_data(data: dict, png: str, nota: str | None = None) -> str:
    rows, fits = data["rows"], {(f["k"], f["nb"]): f for f in data["fits"]}
    cfgs = sorted({(r[0], r[1]) for r in rows})
    fig, ax = plt.subplots(figsize=(6.2, 4.2), constrained_layout=True)
    for c, (k, nb) in zip(C, cfgs):
        sel = [r[3] for r in rows if r[0] == k and r[1] == nb]
        D = len(sel[0])
        m = np.array([np.mean([s[i] for s in sel]) for i in range(D)])
        sd = np.array([np.std([s[i] for s in sel], ddof=1) if len(sel) > 1 else 0.0 for i in range(D)])
        d = np.arange(1, D + 1)
        err = np.clip(1 - m, 1e-6, None)
        ax.errorbar(d, err, yerr=sd, marker="o", ms=4, capsize=2.5, lw=1.2, color=c,
                    label=rf"$k={k},\ n_B={nb}$ ($N={len(sel)}$)")
        f = fits.get((k, nb))
        if f:
            x = np.array(f["ds"], float)
            y0 = np.log(1 - np.array(f["mean_fe"])[np.array(f["ds"]) - 1])
            ic = np.mean(y0 + f["b"] * x)
            ax.plot(x, np.exp(ic - f["b"] * x), ls=":", color=c, lw=1.2)
    ax.plot([], [], ls=":", color="gray", label="ajuste exponencial (guia visual)")
    ax.set_yscale("log")
    ax.xaxis.set_major_locator(MaxNLocator(integer=True))
    ax.set_xlabel(r"$d$ (qubits coletados)")
    ax.set_ylabel(r"$1-F_e$")
    ax.legend(loc="center left", bbox_to_anchor=(1.02, 0.5), fontsize=8, frameon=False)
    if nota:
        ax.set_title("parcial (incompleto)", fontsize=10, color="#D55E00")
        ax.text(1.02, 0.30, nota, transform=ax.transAxes, fontsize=8, va="top", ha="left", color="#D55E00")
    save_fig(fig, png)
    plt.close(fig)
    return png


if __name__ == "__main__":
    kind, path = sys.argv[1], sys.argv[2]
    print({"run": plot_run, "scale": plot_scale, "scale-parcial": plot_scale_parcial}[kind](path))
