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


def test_majorana_algebra_and_syk_hermitian():
    chi = b.majoranas(3)
    for i in range(6):
        for j in range(6):
            assert np.allclose(chi[i] @ chi[j] + chi[j] @ chi[i], (1.0 if i == j else 0.0) * np.eye(8))
    H = b.syk_hamiltonian(4, np.random.default_rng(1))
    assert np.allclose(H, H.conj().T)


def test_h55_h56_syk():
    rows = b.h55_h56()
    assert len(rows) == 360
    assert max(r[5] - r[6] for r in rows) < 1e-9                       # H55 não refutada
    for case in {r[1:4] for r in rows}:                                # H56 não refutada
        syk = np.mean([r[5] for r in rows if r[0] == "syk" and r[1:4] == case and r[4] == 50.0])
        haar = np.mean([r[5] for r in rows if r[0] == "haar" and r[1:4] == case])
        assert abs(syk - haar) < 0.1


def test_stepwise_unitary_and_batch_runner():
    U = b.stepwise_unitaries(4, 2, 2.0, np.random.default_rng(0))
    assert set(U) == {1, 2}
    for u in U.values():
        assert np.allclose(u.conj().T @ u, np.eye(16), atol=1e-9)
    import bh_run
    rows = bh_run._one(("passo", 3, 10.0, 1, 7, 2))
    assert len(rows) == 2 and all(r[4] - r[5] < 1e-9 for r in rows)      # B vale
    # reprodutibilidade: mesma semente, mesmo resultado
    assert bh_run._one(("passo", 3, 10.0, 1, 7, 2)) == rows


def test_hp_partial_matches_hp_code_and_isometry():
    import recovery as rc
    U = b.syk_unitaries(5, (10.0,), np.random.default_rng(0))[10.0]
    V1, r1, e1 = rc.hp_code_from_unitary(U, 1, 4, 2)
    V2, r2, e2 = b.hp_partial(U, 1, 4, 2, np.pi / 4, True)
    assert (r1, e1) == (r2, e2) and np.allclose(V1, V2)
    for th in (0.0, np.pi / 8):
        for wr in (True, False):
            V, r, e = b.hp_partial(U, 1, 4, 3, th, wr)
            assert np.allclose(V.conj().T @ V, np.eye(2), atol=1e-10)


def test_h60_order_and_value_of_old_radiation():
    rows = b.h60(N=6)
    m = lambda th, d, wr: np.mean([r[3] for r in rows if abs(r[0] - th) < 1e-12 and r[1] == d and r[2] == wr])
    for d in (2, 3):                                                   # (b)
        assert m(0.0, d, True) < m(np.pi / 8, d, True) < m(np.pi / 4, d, True)
    assert m(np.pi / 4, 2, False) <= 0.6                                # (a)
    assert m(np.pi / 4, 2, True) - m(np.pi / 4, 2, False) >= 0.3


def test_scale_fit_recovers_slope():
    import bh_scale
    d = np.arange(1, 6)
    fe = 1 - 0.9 * 4.0 ** (-(d - 1))
    rows = [(1, 6, 0, list(fe)), (1, 6, 1, list(fe + 1e-6))]
    f = bh_scale.fit(rows, 1, 6)
    assert abs(f["b"] - np.log(4)) < 1e-3


def test_scale_instance_small():
    import bh_scale
    k, nb, seed, fe = bh_scale.one((1, 3, 5, 10.0))
    assert len(fe) == 3 and all(0.0 <= x <= 1.0 + 1e-9 for x in fe) and fe[-1] > fe[0]


def test_h62_product_refuted_but_closer_than_min():
    rows = b.h62(cases=((1, 4, 2),), N=4)
    for fam, nb, d, dp, dm in rows:
        assert dp > 1e-6          # H62 refutada: não é identidade
        assert dp < dm            # mas o produto aproxima melhor que o mínimo


def test_h63_product_k2_not_refuted():
    rows = b.h63(cases=((2, 4, 4),), N=4)
    for fam, nb, d, dp, dm, dg, frac in rows:
        assert dp < 0.01          # H63 não refutada
        assert dp < dm            # produto aproxima melhor que o mínimo
