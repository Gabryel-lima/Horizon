"""Compara CPU x GPU na construção + diagonalização do SYK_4 (o gargalo da simulação).
Uso: make bh-bench NS="6 7 8"  — imprime tempo por instância e a diferença máxima entre as unitárias."""
from __future__ import annotations

import sys
import time

import numpy as np

import bh_backend as bk
import bh_sim as b


def main(ns):
    xg, nome = bk.get_xp("auto")
    gpu = xg is not np
    print(f"GPU: {nome if gpu else 'indisponível (make gpu-setup)'}")
    print(f"{'n':>3} {'CPU (s)':>10} {'GPU (s)':>10} {'CPU/GPU':>8} {'max|U_cpu-U_gpu|':>18}")
    if gpu:
        b.syk_unitaries(4, (1.0,), np.random.default_rng(0), xg)      # aquecimento (carrega bibliotecas)
    for n in ns:
        t = time.time(); Uc = b.syk_unitaries(n, (10.0,), np.random.default_rng(1))[10.0]; tc = time.time() - t
        if gpu:
            t = time.time(); Ug = b.syk_unitaries(n, (10.0,), np.random.default_rng(1), xg)[10.0]; tg = time.time() - t
            print(f"{n:>3} {tc:>10.2f} {tg:>10.2f} {tc / tg:>8.2f} {abs(Uc - Ug).max():>18.2e}", flush=True)
        else:
            print(f"{n:>3} {tc:>10.2f} {'—':>10}", flush=True)


if __name__ == "__main__":
    main([int(x) for x in sys.argv[1:]] or [6, 7, 8])
