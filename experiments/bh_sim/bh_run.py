"""Execução em lote da evaporação passo a passo (§7.59): paraleliza instâncias, mostra progresso/ETA,
salva JSON e gera o gráfico.

Uso (ver `make bh-data`):  python experiments/bh_sim/bh_run.py --nbs 3 4 5 --taus 10 --n 20 --out data/bh_sim/x.json
Cada instância tem semente própria (seed + índice), logo o resultado não depende do número de processos
nem do dispositivo (CPU/GPU, a menos de erro de arredondamento).

Dispositivo (`--device cpu|gpu|auto`):
* cpu  — Pool de processos (`--workers`, 0 = todos). Rode com OMP_NUM_THREADS=1 (o `make` já faz): com BLAS
  multi-thread por processo a execução ficou ~80× mais lenta (oversubscrição, medido: 18 s contra >25 min).
* gpu  — CuPy, num único processo (vários processos não compartilham bem a GPU); acelera a construção/
  diagonalização do SYK. As GPUs de consumo têm FP64 lento: só compensa para n grande (ver `make bh-bench`).
* auto — GPU se o CuPy e uma GPU CUDA estiverem disponíveis, senão CPU.
"""
from __future__ import annotations

import argparse
import json
import time
from multiprocessing import Pool
from pathlib import Path

import numpy as np
from scipy.stats import unitary_group

import bh_backend as bk
import bh_sim as b
import recovery as rc

_XP = np


def _init(device: str) -> None:
    global _XP
    _XP, _ = bk.get_xp(device)


def _one(args):
    fam, nb, tau, k, seed, dmax = args
    n = k + nb
    rng = np.random.default_rng(seed)
    out = []
    if fam == "passo":
        for d, U in b.stepwise_unitaries(n, dmax, tau, rng, _XP).items():
            V, r, e = rc.hp_code_from_unitary(U, k, nb, d)
            out.append((fam, nb, tau, d, b.fe_petz(V, r, e, _XP), float(b.h.bound_B(V, r, e, k))))
    else:
        U = unitary_group.rvs(2**n, random_state=rng)
        for d in range(1, dmax + 1):
            V, r, e = rc.hp_code_from_unitary(U, k, nb, d)
            out.append((fam, nb, None, d, b.fe_petz(V, r, e, _XP), float(b.h.bound_B(V, r, e, k))))
    return out


def _run(job):
    """Executa uma tarefa de `jobs()` (último campo = peso) e devolve (peso, linhas)."""
    return job[-1], _one(job[:-1])


def jobs(nbs, taus, n, k, seed, dmax_cap):
    """Tarefas (com peso = custo estimado) ordenadas da mais cara para a mais barata (melhor balanço)."""
    js = []
    for nb in nbs:
        dmax = min(dmax_cap, k + nb - 1)
        w_passo = sum(bk.syk_cost(k + nb - s) for s in range(dmax))        # SYK nos n−s qubits restantes
        w_haar = 8.0 ** (k + nb)
        for i in range(n):
            for tau in taus:
                js.append(("passo", nb, tau, k, seed + 1000 * nb + 10 * int(10 * tau) + i, dmax, w_passo))
            js.append(("haar", nb, None, k, seed + 500000 + 1000 * nb + i, dmax, w_haar))
    return sorted(js, key=lambda j: -j[-1])


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--nbs", type=int, nargs="+", default=[3, 4, 5])
    ap.add_argument("--taus", type=float, nargs="+", default=[10.0])
    ap.add_argument("--n", type=int, default=20, help="instâncias por (nb, tau)")
    ap.add_argument("--k", type=int, default=1)
    ap.add_argument("--seed", type=int, default=5911)
    ap.add_argument("--dmax", type=int, default=5)
    ap.add_argument("--workers", type=int, default=0, help="processos na CPU; 0 = todos os CPUs")
    ap.add_argument("--device", choices=bk.DEVICES, default="cpu")
    ap.add_argument("--out", type=str, required=True)
    ap.add_argument("--no-plot", action="store_true", help="não gera o gráfico")
    a = ap.parse_args()

    xp, dev_name = bk.get_xp(a.device)
    use_gpu = xp is not np
    js = jobs(a.nbs, a.taus, a.n, a.k, a.seed, a.dmax)
    workers = 1 if use_gpu else (a.workers or None)
    n_proc = 1 if use_gpu else (a.workers or __import__("os").cpu_count())
    print(f"dispositivo: {dev_name} · processos: {n_proc} · tarefas: {len(js)}", flush=True)

    t0 = time.time()
    prog = bk.Progress(sum(j[-1] for j in js), len(js), "bh-data")
    res = []
    if use_gpu:
        _init(a.device)
        for j in js:
            peso, part = _run(j)
            res += part
            prog.update(peso)
    else:
        with Pool(workers, initializer=_init, initargs=(a.device,)) as p:
            for peso, part in p.imap_unordered(_run, js, chunksize=1):
                res += part
                prog.update(peso)
    prog.fim()

    a.device_used = dev_name
    Path(a.out).parent.mkdir(parents=True, exist_ok=True)
    seconds = time.time() - t0
    json.dump({"args": vars(a), "rows": res, "seconds": seconds}, open(a.out, "w"))
    print(f"{len(res)} linhas -> {a.out} em {seconds:.0f}s")
    if not a.no_plot:
        import bh_plot
        print("figura ->", bh_plot.plot_run(a.out))


if __name__ == "__main__":
    main()
