"""Lei de escala de 1−F_e(d) (H61, §7.61): SYK_4 (τ=10), buraco velho (Bell), decodificador com R_e.
Paralelo em CPU (`--workers`) ou em GPU (`--device gpu`, processo único); rode com OMP_NUM_THREADS=1
(`make bh-scale`). Mostra progresso/ETA, salva JSON com F_e por instância e gera o gráfico."""
from __future__ import annotations

import argparse
import json
import os
import time
from multiprocessing import Pool
from pathlib import Path

import numpy as np

import bh_backend as bk
import bh_sim as b
import recovery as rc

_XP = np


def _init(device: str) -> None:
    global _XP
    _XP, _ = bk.get_xp(device)

CONFIGS = ((1, 6), (1, 7), (2, 5), (2, 6))     # (k, nb)
RMAX_EXP = 11                                  # d + nb <= 11


def dmax_of(k, nb, dmax=None):
    """d máximo: `dmax` fixo se dado; senão a regra antiga d + nb <= RMAX_EXP."""
    if dmax is not None:
        return min(dmax, k + nb - 1)
    return min(RMAX_EXP - nb, k + nb - 1)


def one(args):
    k, nb, seed, tau, *resto = args
    dmax = resto[0] if resto else None
    n = k + nb
    U = b.syk_unitaries(n, (tau,), np.random.default_rng(seed), _XP)[tau]
    fe = []
    for d in range(1, dmax_of(k, nb, dmax) + 1):
        V, r, e = rc.hp_code_from_unitary(U, k, nb, d)
        fe.append(b.fe_petz(V, r, e, _XP))
    return (k, nb, seed, fe)


def run_job(job):
    """Executa uma tarefa e devolve (peso, linha), onde peso = custo estimado do SYK (para a barra de progresso)."""
    return bk.syk_cost(job[0] + job[1]), one(job)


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
    ap.add_argument("--workers", type=int, default=0, help="processos na CPU; 0 = todos os CPUs")
    ap.add_argument("--device", choices=bk.DEVICES, default="cpu")
    ap.add_argument("--configs", nargs="+", default=None, metavar="K:NB",
                    help="pares k:nb (padrão: 1:6 1:7 2:5 2:6); ex.: --configs 1:9 2:8")
    ap.add_argument("--dmax", type=int, default=None, help="d máximo (padrão: d + nb <= 11)")
    ap.add_argument("--resume", action="store_true", help="retoma de <out>.parcial.jsonl (pula instâncias prontas)")
    ap.add_argument("--out", required=True)
    ap.add_argument("--no-plot", action="store_true", help="não gera o gráfico")
    a = ap.parse_args()
    global CONFIGS
    if a.configs:
        CONFIGS = tuple(tuple(int(x) for x in c.split(":")) for c in a.configs)
    xp, dev_name = bk.get_xp(a.device)
    use_gpu = xp is not np
    jobs = [(k, nb, a.seed + 1000 * k + 100 * nb + i, a.tau, a.dmax) for (k, nb) in CONFIGS for i in range(a.n)]
    parcial = Path(a.out + ".parcial.jsonl")
    feitas = {}
    if a.resume and parcial.exists():
        for ln in parcial.read_text().splitlines():
            r = json.loads(ln)
            feitas[(r[0], r[1], r[2])] = r
    elif parcial.exists():
        parcial.unlink()
    pend = [j for j in jobs if (j[0], j[1], j[2]) not in feitas]
    if feitas:
        print(f"retomando: {len(feitas)} instâncias já prontas, {len(pend)} restantes", flush=True)
    jobs = pend
    jobs.sort(key=lambda j: -bk.syk_cost(j[0] + j[1]))                 # mais caras primeiro
    n_proc = 1 if use_gpu else (a.workers or os.cpu_count())
    print(f"dispositivo: {dev_name} · processos: {n_proc} · tarefas: {len(jobs)}", flush=True)
    t0 = time.time()
    prog = bk.Progress(sum(bk.syk_cost(j[0] + j[1]) for j in jobs), len(jobs), "bh-scale")
    rows = list(feitas.values())
    Path(a.out).parent.mkdir(parents=True, exist_ok=True)
    fp = open(parcial, "a")

    def guarda(r):                                   # checkpoint: cada instância pronta vai para o disco
        fp.write(json.dumps(r) + "\n")
        fp.flush()
    if use_gpu:
        _init(a.device)
        for j in jobs:
            peso, r = run_job(j)
            rows.append(r)
            guarda(r)
            prog.update(peso)
    else:
        with Pool(a.workers or None, initializer=_init, initargs=(a.device,)) as p:
            for peso, r in p.imap_unordered(run_job, jobs, chunksize=1):
                rows.append(r)
                guarda(r)
                prog.update(peso)
    prog.fim()
    fp.close()
    a.device_used = dev_name
    fits = [f for (k, nb) in CONFIGS if (f := fit(rows, k, nb))]
    Path(a.out).parent.mkdir(parents=True, exist_ok=True)
    json.dump({"args": vars(a), "rows": rows, "fits": fits, "seconds": time.time() - t0}, open(a.out, "w"))
    for f in fits:
        print(f"(k={f['k']}, nb={f['nb']}) b={f['b']:.3f}  d(1-Fe=0.01)={f['d_cross_0.01']:.2f}  Fe={[round(x, 4) for x in f['mean_fe']]}")
    print(f"{len(rows)} instâncias em {time.time() - t0:.0f}s -> {a.out}")
    if not a.no_plot:
        import bh_plot
        print("figura ->", bh_plot.plot_scale(a.out))


if __name__ == "__main__":
    main()
