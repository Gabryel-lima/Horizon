"""Testes do simulador de fase 1 (§7.57): H52 não refutada, H53 refutada, H54 (validação) não refutada."""
import sys
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "experiments" / "bh_sim"))
import bh_sim as b  # noqa: E402


def test_local_circuit_unitary():
    U = b.local_circuit(5, 8, 4, np.random.default_rng(0))
    assert np.allclose(U.conj().T @ U, np.eye(32), atol=1e-10)


def test_page_formula_t1():
    # 1 qubit de n=2: Page = 1/2 nat... valor exato de Page para m=2,n=2: (1/3+1/4) - 1/4 = 1/3 nat? checagem pela fórmula
    assert abs(b.page_entropy_bits(2, 1) - (1 / 3) / np.log(2)) < 1e-12


def test_h54_page_validation():
    rows = b.h54()
    assert max(r[3] for r in rows) < 0.1


def test_h52_bound_and_h53_refuted():
    rows = b.h52_h53()
    assert len(rows) == 120
    assert max(r[4] - r[5] for r in rows) < 1e-9          # H52 não refutada
    med = lambda t: float(np.median([r[5] - r[4] for r in rows if r[3] == t]))
    assert med(0) < 1e-9 and not med(16) > 0.05            # H53 refutada (mediana em τ=16 não passa de 0,05)
