"""Lei de escala de 1−F_e(d) (H61, §7.61): SYK_4 (τ=10), buraco velho (Bell), decodificador com R_e.
Paralelo em CPU; rode com OMP_NUM_THREADS=1 (`make bh-scale`). Salva JSON com F_e por instância."""
from __future__ import annotations

import argparse
import json
import time
from multiprocessing import Pool
from pathlib import Path

import numpy as np

import bh_sim as b
import recovery as rc

CONFIGS = ((1, 6), (1, 7), (2, 5), (2, 6))     # (k, nb)
RMAX_EXP = 11                                  # d + nb <= 11


def dmax_of(k, nb):
    return min(RMAX_EXP - nb, k + nb - 1)


def one(args):
    k, nb, seed, tau = args
    n = k + nb
    U = b.syk_unitaries(n, (tau,), np.random.default_rng(seed))[tau]
    fe = []
    for d in range(1, dmax_of(k, nb) + 1):
        V, r, e = rc.hp_code_from_unitary(U, k, nb, d)
        fe.append(float(rc.entanglement_fidelity(V, r, e, rc.petz_kraus(V, r, e))))
    return (k, nb, seed, fe)


def fit(rows, k, nb, floor=3e-4):
    sel = [r for r in rows if r[0] == k and r[1] == nb]
    D = len(sel[0][3])
    m = np.array([np.mean([r[3][i] for r in sel]) for i in range(D)])
    sd = np.array([np.std([r[3][i] for r in sel], ddof=1) for i in range(D)])
    err = 1 - m
    use = [i for i in range(D) if err[i] > floor]
    if len(use) < 3:
        return None
    x = np.array([i + 1 for i in use], float)
    y = np.log(err[use])
    slope, icpt = np.polyfit(x, y, 1)
    d001 = (np.log(0.01) - icpt) / slope
    return {"k": k, "nb": nb, "ds": [int(v) for v in x], "mean_fe": m.tolist(), "sd": sd.tolist(), "b": float(-slope), "d_cross_0.01": float(d001)}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--n", type=int, default=16)
    ap.add_argument("--seed", type=int, default=6101)
    ap.add_argument("--tau", type=float, default=10.0)
    ap.add_argument("--out", required=True)
    a = ap.parse_args()
    t0 = time.time()
    jobs = [(k, nb, a.seed + 1000 * k + 100 * nb + i, a.tau) for (k, nb) in CONFIGS for i in range(a.n)]
    with Pool() as p:
        rows = list(p.imap_unordered(one, jobs, chunksize=1))
    fits = [f for (k, nb) in CONFIGS if (f := fit(rows, k, nb))]
    Path(a.out).parent.mkdir(parents=True, exist_ok=True)
    json.dump({"args": vars(a), "rows": rows, "fits": fits, "seconds": time.time() - t0}, open(a.out, "w"))
    for f in fits:
        print(f"(k={f['k']}, nb={f['nb']}) b={f['b']:.3f}  d(1-Fe=0.01)={f['d_cross_0.01']:.2f}  Fe={[round(x, 4) for x in f['mean_fe']]}")
    print(f"{len(rows)} instâncias em {time.time() - t0:.0f}s -> {a.out}")


if __name__ == "__main__":
    main()
