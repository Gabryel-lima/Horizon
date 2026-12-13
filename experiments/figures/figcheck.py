"""Checagem automática de sobreposição de textos em figuras (regra de CLAUDE.md, "Figuras").

Uso: em vez de `fig.savefig(caminho)`, chame `save_fig(fig, caminho)`. Levanta `RuntimeError` listando
os conflitos se (1) dois textos (ticks, rótulos de eixo, títulos, legendas, anotações) se cruzam;
(2) uma legenda cobre ticks; (3) uma legenda/anotação cobre dados (linhas, pontos, barras, barras de
erro); (4) títulos de painéis vizinhos ficam a menos de 6 px. Corrija com `wspace`/`hspace`,
`constrained_layout=True`, `loc`, `fontsize`, `ncol`, `bbox_to_anchor` (legenda fora do eixo) e rode de novo.
"""
from __future__ import annotations

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt  # noqa: E402
import numpy as np  # noqa: E402


def _text_artists(fig):
    """Todos os textos visíveis da figura: ticks, rótulos de eixo, títulos, legendas, anotações."""
    out = []
    for ax in fig.axes:
        x0, x1 = sorted(ax.get_xlim()); y0, y1 = sorted(ax.get_ylim())
        eps = 1e-9
        out += [(t, f"tick x {t.get_text()!r} de {ax.get_title()[:18]!r}") for t in ax.get_xticklabels()
                if t.get_visible() and t.get_text() and x0 - eps <= t.get_position()[0] <= x1 + eps]
        out += [(t, f"tick y {t.get_text()!r} de {ax.get_title()[:18]!r}") for t in ax.get_yticklabels()
                if t.get_visible() and t.get_text() and y0 - eps <= t.get_position()[1] <= y1 + eps]
        for lab in (ax.xaxis.label, ax.yaxis.label, ax.title):
            if lab.get_visible() and lab.get_text():
                out.append((lab, f"rótulo/título {lab.get_text()[:24]!r}"))
        leg = ax.get_legend()
        if leg is not None:
            out += [(t, f"legenda {t.get_text()[:24]!r}") for t in leg.get_texts()]
        out += [(t, f"texto {t.get_text()[:24]!r}") for t in ax.texts if t.get_visible() and t.get_text()]
    return out


def save_fig(fig, path) -> None:
    """Salva a figura **depois** de checar sobreposição de textos (regra em CLAUDE.md): nenhum par
    de textos (ticks, rótulos, títulos, legendas, anotações) pode ter caixas que se cruzam, e nenhuma
    legenda pode cobrir tick ou rótulo. Se houver, levanta erro com a lista: ajuste `wspace`/`hspace`,
    `loc`, `fontsize`, `ncol` ou `bbox_to_anchor` e rode de novo."""
    fig.canvas.draw()
    rend = fig.canvas.get_renderer()
    items = [(t, d, t.get_window_extent(rend)) for t, d in _text_artists(fig)]
    bad = []
    for i in range(len(items)):
        for j in range(i + 1, len(items)):
            a, b = items[i][2], items[j][2]
            if a.width > 0 and b.width > 0 and a.overlaps(b):
                ov = min(a.x1, b.x1) - max(a.x0, b.x0), min(a.y1, b.y1) - max(a.y0, b.y0)
                if ov[0] > 1.0 and ov[1] > 1.0:          # > 1 px nos dois eixos
                    bad.append(f"{items[i][1]}  x  {items[j][1]}")
    for ax in fig.axes:
        leg = ax.get_legend()
        if leg is None:
            continue
        lb = leg.get_window_extent(rend)
        for t in ax.get_xticklabels() + ax.get_yticklabels():
            if not t.get_visible() or not t.get_text():
                continue
            px, py = t.get_position()
            if t in ax.get_xticklabels() and not (min(ax.get_xlim()) <= px <= max(ax.get_xlim())):
                continue
            if t in ax.get_yticklabels() and not (min(ax.get_ylim()) <= py <= max(ax.get_ylim())):
                continue
            tb = t.get_window_extent(rend)
            if t.get_visible() and t.get_text() and lb.overlaps(tb) and min(lb.x1, tb.x1) - max(lb.x0, tb.x0) > 1 and min(lb.y1, tb.y1) - max(lb.y0, tb.y0) > 1:
                bad.append(f"legenda  x  tick {t.get_text()!r}")
    # 3) legenda e anotações não podem cobrir dados (linhas, pontos, barras, barras de erro)
    for ax in fig.axes:
        boxes = []
        leg = ax.get_legend()
        if leg is not None:
            boxes.append(("legenda", leg.get_window_extent(rend)))
        boxes += [(f"texto {t.get_text()[:20]!r}", t.get_window_extent(rend)) for t in ax.texts if t.get_text()]
        if not boxes:
            continue
        pts = []
        for ln in ax.get_lines():
            xy = ln.get_xydata()
            if len(xy) == 0 or not ln.get_visible() or ln.get_label().startswith("_nolegend_") and len(xy) < 2:
                continue
            if len(xy) > 1:   # interpola ao longo dos segmentos (em pixels)
                px = ax.transData.transform(xy[np.isfinite(xy).all(axis=1)])
                for a_, b_ in zip(px[:-1], px[1:]):
                    pts += [a_ + (b_ - a_) * f for f in np.linspace(0, 1, 40)]
            else:
                pts += list(ax.transData.transform(xy))
        for coll in ax.collections:
            try:
                for seg in coll.get_segments():           # barras de erro
                    pts += list(ax.transData.transform(seg))
            except AttributeError:
                pass
        for r in ax.patches:                               # barras
            e = r.get_window_extent(rend)
            pts += [(e.x0, e.y0), (e.x1, e.y1), (e.x0, e.y1), (e.x1, e.y0), ((e.x0 + e.x1) / 2, e.y1)]
        for nm, bb in boxes:
            hits = sum(1 for (x_, y_) in pts if bb.x0 < x_ < bb.x1 and bb.y0 < y_ < bb.y1)
            if hits > 2:
                bad.append(f"{nm} cobre dados em {ax.get_title()[:24]!r} ({hits} pontos)")
    # 4) folga mínima (6 px) entre títulos/rótulos de painéis vizinhos
    titles = [(ax.title, ax.title.get_window_extent(rend)) for ax in fig.axes if ax.title.get_text()]
    for i in range(len(titles)):
        for j in range(i + 1, len(titles)):
            a, b = titles[i][1], titles[j][1]
            if abs(a.y0 - b.y0) < a.height and (b.x0 - a.x1 < 6 and a.x0 < b.x0 or a.x0 - b.x1 < 6 and b.x0 < a.x0):
                bad.append(f"títulos coladas: {titles[i][0].get_text()[:20]!r} e {titles[j][0].get_text()[:20]!r}")
    if bad:
        raise RuntimeError(f"{path}: textos sobrepostos:\n  " + "\n  ".join(sorted(set(bad))))
    fig.savefig(path)
    plt.close(fig)
