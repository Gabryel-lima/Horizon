"""Testes do experimento de Hayden–Preskill (experiments/hayden_preskill)."""
import sys
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "experiments" / "hayden_preskill"))
import hayden_preskill as hp  # noqa: E402

K, NB = 1, 3


def _run(samples=6, seed=7):
    return hp.sweep(K, NB, samples, seed)


def test_state_is_normalized():
    psi = hp.hayden_preskill_state(K, NB, np.random.default_rng(0))
    assert np.isclose(np.linalg.norm(psi), 1.0)


def test_endpoints():
    r = _run()
    assert abs(r["with_early"][0]) < 1e-9            # nenhuma radiação nova: nada
    assert abs(r["with_early"][-1] - 2 * K) < 1e-9   # toda a saída + R_e: tudo
    assert abs(r["without_early"][-1] - 2 * K) < 1e-9


def test_never_exceeds_maximum():
    r = _run()
    assert np.all(r["with_early"] <= 2 * K + 1e-9)
    assert np.all(r["without_early"] <= 2 * K + 1e-9)


def test_early_radiation_helps_a_lot():
    r = _run()
    d = K + 2  # k + 2 qubits coletados já dá quase tudo
    assert r["with_early"][d] > 0.9 * 2 * K
    assert r["without_early"][1] < 0.1               # sem R_e, 1 qubit não revela o diário


def test_with_early_beats_without_before_the_end():
    r = _run()
    assert np.all(r["with_early"][1:-1] > r["without_early"][1:-1])


def test_mean_nondecreasing_in_d():
    r = _run(samples=10)
    assert np.all(np.diff(r["with_early"]) > -0.05)


def test_clifford_unitary_is_unitary_and_stabilizer_like():
    rng = np.random.default_rng(3)
    for n in (2, 4):
        u = hp.clifford_unitary(n, rng)
        assert np.allclose(u.conj().T @ u, np.eye(2**n))
        # Clifford ⇒ |u_ij|² ∈ {0, 2^-m} (módulos "planos" nas linhas não nulas)
        sq = np.round(np.abs(u) ** 2, 9)
        for row in sq:
            nz = row[row > 0]
            assert np.allclose(nz, nz[0])


def test_clifford_hayden_preskill_recovers_with_enough_radiation():
    """Clifford: I(Ref:D R_e) = 0 em d=0 e = 2k exatamente em d = k+n_B (toda a saída); nunca excede 2k."""
    r = hp.sweep(1, 3, 6, 11, kind="clifford")
    assert abs(r["with_early"][0]) < 1e-9
    assert abs(r["with_early"][-1] - 2.0) < 1e-6
    assert np.all(r["with_early"] <= 2.0 + 1e-6)
