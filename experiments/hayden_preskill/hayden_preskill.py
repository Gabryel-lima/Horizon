"""Hayden–Preskill com unitária de Haar (estados e dimensões finitas).

Camada: MODELO numérico (PLANO_DE_PESQUISA.md, seções 3, 8 e 10; marco M6).

Protocolo (Hayden & Preskill 2007):
  - Buraco negro B (n_B qubits) maximamente emaranhado com radiação antiga R_e (n_B qubits).
  - Diário: k qubits, maximamente emaranhados com uma referência Ref (k qubits).
  - Uma unitária U de Haar age em Diário ⊗ B (dimensão 2^(k+n_B)).
  - Saída: D = d qubits de radiação nova; Z = os k+n_B-d restantes (buraco negro).

Critério de recuperação (informação mútua):
    I(Ref : D R_e) = k + S(D R_e) - S(Z)          [estado global puro: S(Ref D R_e) = S(Z)]
    I = 2k  ⇔  Ref é perfeitamente decodificável a partir de D ∪ R_e
(2k, e não k, porque Ref e o diário são emaranhados: é o máximo de I(Ref:X) = 2 S(Ref).)
Controle: I(Ref : D) sem a radiação antiga. Como B está emaranhado com R_e, o estado de
B é maximamente misto e Ref só aparece em D quando D contém quase toda a saída (d ≈ k+n_B).
Observação empírica (não derivada aqui): o déficit 2k - I(Ref:D R_e) cai por um fator
≈ 4 a cada qubit extra de radiação coletada além de k (ver tabela para k=1 e k=2).

O que isto NÃO mostra: que o decodificador é eficiente (Harlow–Hayden), nem que a
dinâmica de um buraco negro real é uma unitária de Haar (ela é um MODELO).
"""
from __future__ import annotations

import argparse

import numpy as np
from scipy.stats import unitary_group


def _entropy_bits(psi: np.ndarray, subset: list[int]) -> float:
    """Entropia (bits) dos eixos `subset` de um estado puro com um eixo (dim 2) por qubit."""
    n = psi.ndim
    rest = [i for i in range(n) if i not in subset]
    if not subset or not rest:
        return 0.0
    m = np.transpose(psi, subset + rest).reshape(2 ** len(subset), -1)
    p = np.linalg.svd(m, compute_uv=False) ** 2
    p = p[p > 1e-15]
    return float(-(p * np.log2(p)).sum())


def hayden_preskill_state(k: int, n_b: int, rng: np.random.Generator) -> np.ndarray:
    """Estado final como tensor de qubits, eixos: [Ref(k), R_e(n_B), saída(k+n_B)]."""
    d_k, d_b = 2**k, 2**n_b
    bell_k = np.eye(d_k) / np.sqrt(d_k)           # (Ref, Diário)
    bell_b = np.eye(d_b) / np.sqrt(d_b)           # (R_e, B)
    psi = np.einsum("ra,eb->reab", bell_k, bell_b)  # (Ref, R_e, Diário, B)
    psi = psi.reshape(d_k, d_b, d_k * d_b)
    u = unitary_group.rvs(d_k * d_b, random_state=rng)
    psi = np.einsum("reo,po->rep", psi, u)        # aplica U no índice (Diário,B)
    return psi.reshape((2,) * (k + n_b + k + n_b))


def mutual_infos(k: int, n_b: int, d: int, psi: np.ndarray) -> tuple[float, float]:
    """Retorna (I(Ref : D R_e), I(Ref : D)) em bits."""
    ref = list(range(k))
    re = list(range(k, k + n_b))
    out0 = k + n_b
    dd = list(range(out0, out0 + d))
    z = list(range(out0 + d, out0 + k + n_b))
    s_ref = float(k)  # Ref é maximamente misto
    i_with = s_ref + _entropy_bits(psi, dd + re) - _entropy_bits(psi, z)
    i_without = s_ref + _entropy_bits(psi, dd) - _entropy_bits(psi, ref + dd)
    return i_with, i_without


def sweep(k: int, n_b: int, samples: int, seed: int) -> dict[str, np.ndarray]:
    rng = np.random.default_rng(seed)
    ds = np.arange(0, k + n_b + 1)
    a = np.zeros((samples, len(ds)))
    b = np.zeros_like(a)
    for s in range(samples):
        psi = hayden_preskill_state(k, n_b, rng)
        for j, d in enumerate(ds):
            a[s, j], b[s, j] = mutual_infos(k, n_b, int(d), psi)
    return dict(d=ds, with_early=a.mean(0), with_std=a.std(0, ddof=1),
                without_early=b.mean(0), without_std=b.std(0, ddof=1))


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--k", type=int, default=1)
    ap.add_argument("--nb", type=int, default=5)
    ap.add_argument("--samples", type=int, default=20)
    ap.add_argument("--seed", type=int, default=20261210)
    args = ap.parse_args()
    r = sweep(args.k, args.nb, args.samples, args.seed)
    print(f"k = {args.k} (diário), n_B = {args.nb}, {args.samples} amostras. Máximo de I = 2k = {2 * args.k}")
    print(f"{'d':>3} {'I(Ref:D R_e)':>13} {'±':>7} {'I(Ref:D)':>10} {'±':>7}")
    for j, d in enumerate(r["d"]):
        print(f"{d:3d} {r['with_early'][j]:13.4f} {r['with_std'][j]:7.4f} "
              f"{r['without_early'][j]:10.4f} {r['without_std'][j]:7.4f}")


if __name__ == "__main__":
    main()
