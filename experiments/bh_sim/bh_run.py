"""Execução em lote da evaporação passo a passo (§7.59): paraleliza instâncias em CPUs e salva JSON.

Uso (ver `make bh-data`):  python experiments/bh_sim/bh_run.py --nbs 3 4 5 --taus 10 --n 20 --out data/bh_sim/x.json
Cada instância tem semente própria (seed + índice), logo o resultado não depende do número de processos.
IMPORTANTE: rode com OMP_NUM_THREADS=1 (o `make bh-data` já faz): com BLAS multi-thread por processo a execução ficou ~80× mais lenta (oversubscrição, medido: 18 s contra >25 min).
Não usa GPU: o custo é a construção do SYK e a diagonalização de matrizes ≤ 2^n × 2^n (n ≤ ~9),
que não é o gargalo certo para GPU sem reescrever em CuPy/torch (não implementado nem testado aqui).
"""
from __future__ import annotations

import argparse
import json
import time
from multiprocessing import Pool
from pathlib import Path

import numpy as np
from scipy.stats import unitary_group

import bh_sim as b
import recovery as rc


def _one(args):
    fam, nb, tau, k, seed, dmax = args
    n = k + nb
    rng = np.random.default_rng(seed)
    out = []
    if fam == "passo":
        for d, U in b.stepwise_unitaries(n, dmax, tau, rng).items():
            V, r, e = rc.hp_code_from_unitary(U, k, nb, d)
            out.append((fam, nb, tau, d, float(rc.entanglement_fidelity(V, r, e, rc.petz_kraus(V, r, e))),
                        float(b.h.bound_B(V, r, e, k))))
    else:
        U = unitary_group.rvs(2**n, random_state=rng)
        for d in range(1, dmax + 1):
            V, r, e = rc.hp_code_from_unitary(U, k, nb, d)
            out.append((fam, nb, None, d, float(rc.entanglement_fidelity(V, r, e, rc.petz_kraus(V, r, e))),
                        float(b.h.bound_B(V, r, e, k))))
    return out


def jobs(nbs, taus, n, k, seed, dmax_cap):
    js = []
    for nb in nbs:
        dmax = min(dmax_cap, k + nb - 1)
        for i in range(n):
            for tau in taus:
                js.append(("passo", nb, tau, k, seed + 1000 * nb + 10 * int(10 * tau) + i, dmax))
            js.append(("haar", nb, None, k, seed + 500000 + 1000 * nb + i, dmax))
    return js


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--nbs", type=int, nargs="+", default=[3, 4, 5])
    ap.add_argument("--taus", type=float, nargs="+", default=[10.0])
    ap.add_argument("--n", type=int, default=20, help="instâncias por (nb, tau)")
    ap.add_argument("--k", type=int, default=1)
    ap.add_argument("--seed", type=int, default=5911)
    ap.add_argument("--dmax", type=int, default=5)
    ap.add_argument("--workers", type=int, default=0, help="0 = todos os CPUs")
    ap.add_argument("--out", type=str, required=True)
    a = ap.parse_args()
    t0 = time.time()
    js = jobs(a.nbs, a.taus, a.n, a.k, a.seed, a.dmax)
    with Pool(a.workers or None) as p:
        res = [row for part in p.imap_unordered(_one, js, chunksize=1) for row in part]
    Path(a.out).parent.mkdir(parents=True, exist_ok=True)
    json.dump({"args": vars(a), "rows": res, "seconds": time.time() - t0}, open(a.out, "w"))
    print(f"{len(res)} linhas -> {a.out} em {time.time() - t0:.0f}s")


if __name__ == "__main__":
    main()
