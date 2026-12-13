"""Figuras explicativas (sem dados) para docs/NARRATIVA.md. Saída em docs/figuras/.

São **desenhos conceituais**, não resultados numéricos: não há sementes nem barras de erro. Paleta
Okabe–Ito. Todas passam por `save_fig` (checagem de sobreposição de textos).
"""
from __future__ import annotations

import sys
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Circle, FancyArrowPatch, FancyBboxPatch

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "experiments" / "figures"))
from figcheck import save_fig as _save  # noqa: E402

OUT = ROOT / "docs" / "figuras"
OUT.mkdir(parents=True, exist_ok=True)
plt.rcParams.update({"mathtext.fontset": "cm", "font.family": "serif", "font.size": 11,
                     "figure.dpi": 150, "savefig.bbox": "tight"})
AZUL, LARANJA, VERDE, ROSA, CINZA = "#0072B2", "#D55E00", "#009E73", "#CC79A7", "#999999"


def save_fig(fig, name: str) -> None:
    _save(fig, OUT / name)


def _caixa(ax, x, y, w, h, texto, cor, fs=10):
    ax.add_patch(FancyBboxPatch((x, y), w, h, boxstyle="round,pad=0.02,rounding_size=0.15",
                                fc=cor, ec="black", alpha=0.25, lw=1.2))
    ax.text(x + w / 2, y + h / 2, texto, ha="center", va="center", fontsize=fs)


def _seta(ax, p, q, cor="black"):
    ax.add_patch(FancyArrowPatch(p, q, arrowstyle="-|>", mutation_scale=16, lw=1.6, color=cor))


def fig_ideia_codigo() -> None:
    """Interior L é codificado em radiação R + resto E. Dois casos: E cego / E enxerga."""
    fig, axs = plt.subplots(1, 2, figsize=(11, 3.9))
    casos = [("(a) $E$ cego: reconstrução possível", VERDE, "$E$ vê sempre\no mesmo, seja\nqual for o interior",
              "$R$ recupera\no interior"),
             ("(b) $E$ enxerga algo: reconstrução impossível", LARANJA, "$E$ vê algo que\ndepende do\ninterior",
              "$R$ não\nrecupera tudo")]
    for ax, (tit, cor, txt_e, txt_r) in zip(axs, casos):
        ax.set_xlim(0, 13); ax.set_ylim(0, 6); ax.axis("off"); ax.set_title(tit, fontsize=11)
        _caixa(ax, 0.2, 2.3, 2.2, 1.4, "interior\n$L$", AZUL)
        _caixa(ax, 4.9, 4.0, 3.0, 1.2, "radiação $R$\n(acessível)", ROSA)
        _caixa(ax, 4.9, 0.8, 3.0, 1.2, "resto $E$\n(inacessível)", cor)
        _seta(ax, (2.5, 3.2), (4.8, 4.5)); _seta(ax, (2.5, 2.8), (4.8, 1.5))
        ax.text(3.2, 5.3, "codificação $V$", ha="center", fontsize=10, color=CINZA)
        ax.text(10.6, 4.6, txt_r, ha="center", va="center", fontsize=9)
        ax.text(10.6, 1.4, txt_e, ha="center", va="center", fontsize=9)
    fig.subplots_adjust(wspace=0.12)
    save_fig(fig, "fig9_ideia_codigo.png")


def fig_cinco_qubits() -> None:
    """Código de 5 qubits: quem fica em E decide se E é cego."""
    fig, axs = plt.subplots(3, 1, figsize=(8.5, 5.2))
    casos = [(1, "$E$ = 1 qubit: cego, os outros 4 recuperam"), (2, "$E$ = 2 qubits: cego, os outros 3 recuperam"),
             (3, "$E$ = 3 qubits: já enxerga algo, não recupera")]
    for ax, (ne, tit) in zip(axs, casos):
        ax.set_xlim(0, 10); ax.set_ylim(0, 2); ax.set_aspect("equal"); ax.axis("off"); ax.set_title(tit, fontsize=11)
        for i in range(5):
            em_e = i >= 5 - ne
            cor = (VERDE if ne <= 2 else LARANJA) if em_e else ROSA
            ax.add_patch(Circle((1.2 + 1.9 * i, 0.9), 0.55, fc=cor, ec="black", alpha=0.55, lw=1.2))
            ax.text(1.2 + 1.9 * i, 0.9, f"q{i + 1}", ha="center", va="center", fontsize=11)
    fig.subplots_adjust(hspace=0.5)
    fig.text(0.5, 0.005, "rosa = radiação $R$ (acessível); verde = $E$ cego; laranja = $E$ que enxerga",
             ha="center", fontsize=10)
    save_fig(fig, "fig10_cinco_qubits_leigos.png")


if __name__ == "__main__":
    fig_ideia_codigo()
    fig_cinco_qubits()
    print("figuras salvas em", OUT)
