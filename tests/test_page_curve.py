"""Testes da numérica da curva de Page contra casos conhecidos."""
import math
import sys
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "experiments" / "page_curve"))
import page_curve as pc  # noqa: E402


def test_page_trivial_subsystem():
    assert pc.page_entropy_nats(1, 16) == 0.0


def test_page_two_qubits_is_one_third_nat():
    # Valor conhecido: entropia média de emaranhamento de 2 qubits Haar = 1/3 nat
    assert math.isclose(pc.page_entropy_nats(2, 2), 1 / 3, rel_tol=1e-12)


def test_page_symmetric():
    assert math.isclose(pc.page_entropy_nats(4, 32), pc.page_entropy_nats(32, 4), rel_tol=1e-12)


def test_page_below_maximal():
    for m in range(1, 6):
        d_a, d_b = 2**m, 2 ** (10 - m)
        assert pc.page_entropy_nats(d_a, d_b) < math.log(min(d_a, d_b))


def test_product_state_has_zero_entropy():
    psi = np.zeros(2**4, dtype=complex)
    psi[0] = 1.0
    assert pc.entanglement_entropy_bits(psi, 4, 2) == 0.0


def test_bell_pair_has_one_bit():
    psi = np.array([1, 0, 0, 1], dtype=complex) / math.sqrt(2)
    assert math.isclose(pc.entanglement_entropy_bits(psi, 2, 1), 1.0, rel_tol=1e-12)


def test_haar_mean_matches_page_formula():
    n, samples = 8, 200
    t, mean, std = pc.page_curve(n, samples, seed=1)
    theory = pc.page_curve_theory_bits(n)
    # Erro padrão da média; tolerância de 4 sigma (+ piso numérico)
    tol = 4 * std / math.sqrt(samples) + 1e-9
    assert np.all(np.abs(mean - theory) <= tol)


def test_purity_implies_equal_entropies():
    # Estado global puro => S(A) = S(B), com A = primeiros m qubits e B = o resto.
    # Calcula rho_A e rho_B separadamente (não pela mesma SVD) e compara espectros.
    rng = np.random.default_rng(2)
    n, m = 6, 2
    M = pc.haar_state(n, rng).reshape(2**m, 2 ** (n - m))
    rho_a = M @ M.conj().T
    rho_b = M.T @ M.conj()

    def s_bits(rho):
        w = np.linalg.eigvalsh(rho)
        w = w[w > 1e-15]
        return float(-(w * np.log2(w)).sum())

    assert math.isclose(s_bits(rho_a), s_bits(rho_b), rel_tol=1e-9)
    assert math.isclose(s_bits(rho_a), pc.entanglement_entropy_bits(M.reshape(-1), n, m), rel_tol=1e-9)
