"""Curva de Page: estados puros aleatórios (Haar) vs. fórmula de Page.

Camada: MODELO numérico (PLANO_DE_PESQUISA.md, seção 8, marco M6).

Modelo de evaporação (Page 1993):
  - O sistema total (buraco negro + radiação) tem n qubits e está num estado
    puro |ψ⟩ escolhido ao acaso segundo a medida de Haar ("embaralhamento
    máximo" a cada instante).
  - Após t passos, t qubits foram emitidos: R = primeiros t qubits,
    B = os n - t restantes.
  - S(R≤t) é a entropia de emaranhamento entre R e B.

Fórmula de Page (FACT; Page 1993, provada por Foong–Kanno, Sánchez-Ruiz, Sen),
para d_A ≤ d_B:
    ⟨S_A⟩ = Σ_{k=d_B+1}^{d_A d_B} 1/k  −  (d_A − 1)/(2 d_B)      [nats]
e, pela pureza do estado global, S(A) = S(B), logo o caso d_A > d_B é simétrico.

O que este script NÃO mostra: que buracos negros reais evoluem assim.
A unitariedade e o embaralhamento são hipóteses do modelo.
"""
from __future__ import annotations

import argparse
from pathlib import Path

import numpy as np
from scipy.special import digamma

LN2 = np.log(2.0)


def haar_state(n_qubits: int, rng: np.random.Generator) -> np.ndarray:
    """Vetor de estado Haar-aleatório em (C^2)^{⊗n}: gaussiana complexa normalizada."""
    dim = 2**n_qubits
    v = rng.normal(size=dim) + 1j * rng.normal(size=dim)
    return v / np.linalg.norm(v)


def entanglement_entropy_bits(psi: np.ndarray, n_qubits: int, m: int) -> float:
    """S dos primeiros m qubits, em bits, via decomposição de Schmidt (SVD)."""
    if m == 0 or m == n_qubits:
        return 0.0
    s = np.linalg.svd(psi.reshape(2**m, 2 ** (n_qubits - m)), compute_uv=False)
    p = s**2
    p = p[p > 1e-15]
    return float(-(p * np.log2(p)).sum())


def page_entropy_nats(d_a: int, d_b: int) -> float:
    """Entropia média de Page do subsistema A, em nats (fórmula exata)."""
    if d_a > d_b:
        d_a, d_b = d_b, d_a
    # Σ_{k=d_b+1}^{d_a d_b} 1/k = H(d_a d_b) − H(d_b),  com H(N) = ψ(N+1) + γ
    harmonic_diff = digamma(d_a * d_b + 1) - digamma(d_b + 1)
    return float(harmonic_diff - (d_a - 1) / (2 * d_b))


def page_curve(n_qubits: int, samples: int, seed: int) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    """Retorna (t, média de S(R≤t), desvio-padrão) em bits."""
    rng = np.random.default_rng(seed)
    t = np.arange(n_qubits + 1)
    data = np.empty((samples, n_qubits + 1))
    for i in range(samples):
        psi = haar_state(n_qubits, rng)
        data[i] = [entanglement_entropy_bits(psi, n_qubits, m) for m in t]
    return t, data.mean(axis=0), data.std(axis=0, ddof=1)


def page_curve_theory_bits(n_qubits: int) -> np.ndarray:
    return np.array(
        [page_entropy_nats(2**m, 2 ** (n_qubits - m)) / LN2 for m in range(n_qubits + 1)]
    )


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--n", type=int, default=12, help="número total de qubits")
    ap.add_argument("--samples", type=int, default=50)
    ap.add_argument("--seed", type=int, default=20261130)
    ap.add_argument("--out", type=Path, default=Path(__file__).with_name("page_curve.png"))
    args = ap.parse_args()

    t, mean, std = page_curve(args.n, args.samples, args.seed)
    theory = page_curve_theory_bits(args.n)

    print(f"n = {args.n} qubits, {args.samples} amostras de Haar, semente {args.seed}")
    print(f"{'t':>3} {'Haar média':>11} {'± desvio':>9} {'Page':>8} {'min(t,n-t)':>11}")
    for k in t:
        print(f"{k:3d} {mean[k]:11.4f} {std[k]:9.4f} {theory[k]:8.4f} {min(k, args.n - k):11d}")

    # Concentração de medida: flutuação no meio da curva vs. n
    ns = list(range(4, 17, 2))
    mid_std = []
    for n in ns:
        _, _, s = page_curve(n, 40, args.seed + n)
        mid_std.append(s[n // 2])

    import matplotlib

    matplotlib.use("Agg")
    import matplotlib.pyplot as plt

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11, 5.4), constrained_layout=True)
    ax1.plot(t, t, ls=":", color="tab:red", label="Hawking semiclássico: S = t (a informação nunca volta)")
    ax1.plot(t, np.minimum(t, args.n - t), ls="--", color="gray", label="limite min(t, n−t)")
    ax1.plot(t, theory, color="black", lw=1.5, label="fórmula de Page (exata)")
    ax1.errorbar(t, mean, yerr=std, fmt="o", ms=4, color="tab:blue", capsize=2, label=f"Haar, {args.samples} amostras")
    ax1.axvline(args.n / 2, color="tab:green", ls="-.", lw=1, label="tempo de Page (t = n/2)")
    ax1.set_xlabel("t = qubits emitidos")
    ax1.set_ylabel("S(R≤t) [bits]")
    ax1.set_title(f"Curva de Page, n = {args.n} qubits")
    ax1.set_ylim(-0.3, args.n + 0.5)
    ax1.legend(fontsize=7, loc="upper center", bbox_to_anchor=(0.5, -0.14), ncol=1)  # fora do eixo: não cobre dados

    ax2.semilogy(ns, mid_std, "o-", color="tab:blue")
    ax2.set_xlabel("n (qubits totais)")
    ax2.set_ylabel("desvio-padrão de S no tempo de Page [bits]")
    ax2.set_title("Concentração: flutuações somem com n")
    import sys

    sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "figures"))
    from figcheck import save_fig

    fig.set_dpi(150)
    save_fig(fig, args.out)
    print(f"\nFigura salva em {args.out}")
    print("Desvio no tempo de Page vs n:", ", ".join(f"n={n}: {s:.2e}" for n, s in zip(ns, mid_std)))


if __name__ == "__main__":
    main()
