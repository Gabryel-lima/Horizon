"""Infraestrutura comum dos scripts de simulação (`bh_run.py`, `bh_scale.py`).

* Escolha de dispositivo: CPU (NumPy) ou GPU (CuPy), com queda automática para CPU.
* Barra de progresso com ETA ponderada pelo custo estimado de cada tarefa (sem dependências externas).
"""
from __future__ import annotations

import math
import sys
import time

import numpy as np

DEVICES = ("cpu", "gpu", "auto")


def get_xp(device: str = "cpu"):
    """Devolve (xp, nome). `cpu` -> NumPy; `gpu` -> CuPy (erro se indisponível); `auto` -> GPU se houver, senão CPU."""
    if device not in DEVICES:
        raise ValueError(f"device deve ser um de {DEVICES}")
    if device == "cpu":
        return np, "cpu"
    try:
        import cupy as cp
        if cp.cuda.runtime.getDeviceCount() < 1:
            raise RuntimeError("nenhuma GPU CUDA visível")
        cp.linalg.eigh(cp.eye(2, dtype=cp.complex128) * 2)      # força carga das bibliotecas (NVRTC/cuSOLVER)
        name = cp.cuda.runtime.getDeviceProperties(0)["name"].decode()
        return cp, f"gpu ({name})"
    except Exception as exc:                                       # noqa: BLE001 - qualquer falha cai para CPU
        if device == "gpu":
            raise SystemExit(f"--device gpu pedido, mas a GPU não está utilizável: {exc}\n"
                             "Instale com: make gpu-setup  (ou use --device cpu/auto)") from exc
        return np, "cpu"


def to_host(a):
    """Array NumPy no host, venha de NumPy ou CuPy."""
    return a.get() if hasattr(a, "get") else np.asarray(a)


def syk_cost(n: int) -> float:
    """Custo relativo (unidades arbitrárias) de construir e diagonalizar um SYK_4 com n qubits:
    C(2n,4) produtos de matrizes 2^n × 2^n."""
    return math.comb(2 * n, 4) * 8.0**n


class Progress:
    """Barra de progresso em stderr com ETA ponderada por `peso` (custo estimado) de cada tarefa.

    Em terminal redesenha a mesma linha; fora de terminal (log/make em arquivo) imprime ~a cada 10 %.
    """

    def __init__(self, total_peso: float, total_tarefas: int, rotulo: str = "", largura: int = 28):
        self.total, self.n_total, self.rotulo, self.largura = float(total_peso), total_tarefas, rotulo, largura
        self.feito, self.n_feito, self.t0 = 0.0, 0, time.time()
        self.tty = sys.stderr.isatty()
        self._ultimo_pct = -1
        self.update(0.0, contar=False)

    @staticmethod
    def _fmt(seg: float) -> str:
        seg = int(max(seg, 0))
        h, r = divmod(seg, 3600)
        m, s = divmod(r, 60)
        return f"{h}h{m:02d}m" if h else (f"{m}m{s:02d}s" if m else f"{s}s")

    def update(self, peso: float, contar: bool = True) -> None:
        self.feito += peso
        self.n_feito += 1 if contar else 0
        frac = min(self.feito / self.total, 1.0) if self.total > 0 else 1.0
        dt = time.time() - self.t0
        eta = dt * (1 - frac) / frac if frac > 0.02 else None      # abaixo de 2 % a estimativa é ruído
        pct = int(frac * 100)
        if not self.tty and pct // 10 == self._ultimo_pct // 10 and frac < 1:
            return
        self._ultimo_pct = pct
        cheio = int(frac * self.largura)
        barra = "█" * cheio + "░" * (self.largura - cheio)
        eta_s = f"falta ~{self._fmt(eta)}" if eta is not None else "calculando ETA…"
        linha = (f"{self.rotulo} {barra} {pct:3d}%  {self.n_feito}/{self.n_total}  "
                 f"decorrido {self._fmt(dt)}  {eta_s}")
        sys.stderr.write(("\r" + linha + "\033[K") if self.tty else linha + "\n")
        sys.stderr.flush()

    def fim(self) -> None:
        if self.tty:
            sys.stderr.write("\n")
            sys.stderr.flush()
