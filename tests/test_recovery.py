"""Testes do espelho numérico da formalização (experiments/petz_numerics)."""
import sys
from pathlib import Path

import numpy as np
from scipy.stats import unitary_group

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "experiments" / "petz_numerics"))
import recovery as rc  # noqa: E402


def _blind_isometry(l, r1, r2, e, rng):
    """V = (U_R ⊗ 1_E)(1_l ⊗ |χ>_{R2 E}): complemento exatamente cego por construção."""
    chi = rng.normal(size=r2 * e) + 1j * rng.normal(size=r2 * e)
    chi /= np.linalg.norm(chi)
    V0 = np.kron(np.eye(l), chi.reshape(-1, 1))            # ℂ^l → ℂ^l ⊗ ℂ^{r2 e}
    r = l * r2
    T = V0.reshape(l, r2, e, l)                            # [R1, R2, E, in]
    T = T.reshape(r, e, l)
    U = unitary_group.rvs(r, random_state=rng)
    T = np.einsum("ij,jam->iam", U, T)
    return T.reshape(r * e, l), r, e


def test_five_qubit_code_is_isometry():
    V = rc.five_qubit_code()
    assert np.allclose(V.conj().T @ V, np.eye(2))


def test_five_qubit_blind_up_to_two_qubits():
    d = rc.five_qubit_blindness()
    assert max(v for env, v in d.items() if len(env) <= 2) < 1e-10
    assert min(v for env, v in d.items() if len(env) == 3) > 1e-3   # 3 qubits: não cego


def test_exact_recovery_construction_on_five_qubit_code():
    V = rc.five_qubit_code()
    Vr, r, e = rc.split_qubits(V, 5, (1, 3))
    Ms = rc.exact_recovery_kraus(Vr, r, e)
    tp, err = rc.recovery_residuals(Vr, r, e, Ms, np.random.default_rng(1))
    assert tp < 1e-9 and err < 1e-9


def test_exact_recovery_construction_on_random_blind_code():
    rng = np.random.default_rng(3)
    for l, r2, e in [(2, 2, 2), (3, 2, 3), (2, 3, 2)]:
        V, r, e_ = _blind_isometry(l, 0, r2, e, rng)
        assert rc.knill_laflamme_defect(V, r, e_) < 1e-10
        Ms = rc.exact_recovery_kraus(V, r, e_)
        tp, err = rc.recovery_residuals(V, r, e_, Ms, rng)
        assert tp < 1e-9 and err < 1e-9


def test_petz_is_exact_on_blind_code():
    V = rc.five_qubit_code()
    Vr, r, e = rc.split_qubits(V, 5, (0, 4))
    assert abs(rc.entanglement_fidelity(Vr, r, e, rc.petz_kraus(Vr, r, e)) - 1.0) < 1e-9


def test_petz_fidelity_grows_with_accessible_system():
    rng = np.random.default_rng(5)
    f = []
    for r in (1, 4, 16):
        f.append(np.mean([rc.entanglement_fidelity(V, r, 4, rc.petz_kraus(V, r, 4))
                          for V in (rc.haar_isometry(2, r, 4, rng) for _ in range(6))]))
    assert f[0] < f[1] < f[2]


def test_operator_reconstruction_on_five_qubit_code():
    """(2)⇒(3) numérico: O_R = ℛ†(O_L) reconstrói qualquer O_L (inclusive não hermitiano)."""
    rng = np.random.default_rng(11)
    V = rc.five_qubit_code()
    Vr, r, e = rc.split_qubits(V, 5, (0, 3))
    Ms = rc.exact_recovery_kraus(Vr, r, e)
    for _ in range(5):
        O = rng.normal(size=(2, 2)) + 1j * rng.normal(size=(2, 2))
        a, b = rc.reconstruction_residuals(Vr, r, e, Ms, O)
        assert a < 1e-9 and b < 1e-9


def test_operator_reconstruction_fails_when_not_blind():
    """Contraprova: com 3 qubits no ambiente o complemento não é cego e a reconstrução falha."""
    rng = np.random.default_rng(12)
    V = rc.five_qubit_code()
    Vr, r, e = rc.split_qubits(V, 5, (0, 1, 2))
    Ms = rc.petz_kraus(Vr, r, e)                    # melhor recuperador disponível
    O = np.array([[0, 1], [1, 0]], dtype=complex)
    a, b = rc.reconstruction_residuals(Vr, r, e, Ms, O)
    assert max(a, b) > 1e-3
