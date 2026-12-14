"""Testes do espelho numérico da formalização (experiments/petz_numerics)."""
import sys
from pathlib import Path

import numpy as np
import pytest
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


def _random_isometry(l, r, e, rng):
    A = rng.normal(size=(r * e, l)) + 1j * rng.normal(size=(r * e, l))
    Q, _ = np.linalg.qr(A)
    return Q, r, e


def test_petz_p1_fixes_reference_state_even_when_not_blind():
    """P1: R(N(sigma)) = sigma, mesmo num código NÃO cego (Haar, |R| pequeno)."""
    rng = np.random.default_rng(7)
    for _ in range(5):
        V, r, e = _random_isometry(3, 2, 3, rng)       # tau 2x2, genericamente posto cheio (o caso singular é coberto em P3)
        Ms = rc.petz_kraus(V, r, e)
        sig = np.eye(3) / 3
        out = sum(M @ rc.channel(V, r, e, sig) @ M.conj().T for M in Ms)
        assert np.linalg.norm(out - sig) < 1e-9


def test_petz_p3_trace_preserving_on_support():
    """P3: sum M†M = S tau S é um projetor hermitiano; = 1 se tau tem posto cheio."""
    rng = np.random.default_rng(11)
    V, r, e = _random_isometry(2, 6, 2, rng)
    Ms = rc.petz_kraus(V, r, e)
    P = sum(M.conj().T @ M for M in Ms)
    assert np.linalg.norm(P - P.conj().T) < 1e-9
    assert np.linalg.norm(P @ P - P) < 1e-9
    # tau tem posto min(r, l*e)=...; r=6 > l*e=4: P tem traço = posto de tau (4), não 6
    tau = rc.channel(V, r, e, np.eye(2) / 2)
    assert abs(np.trace(P).real - np.linalg.matrix_rank(tau, tol=1e-9)) < 1e-9


def test_harlow_form_agrees_with_recovery_on_range_only():
    """ℛ†(O) e U(O⊗1)U† coincidem sobre a imagem de 𝒩, mas NÃO como matrizes (Lean: unicidade módulo imagem)."""
    rng = np.random.default_rng(5)
    l, r2, e = 2, 3, 1
    r = l * r2
    chi = rng.normal(size=(r2, e)) + 1j * rng.normal(size=(r2, e))
    chi /= np.linalg.norm(chi)
    U = unitary_group.rvs(r, random_state=rng)
    B = np.zeros((r, e, l), dtype=complex)                 # (B_a)_{(j,k),m} = δ_{jm} χ[k,a]
    for j in range(l):
        for k in range(r2):
            for a in range(e):
                B[j * r2 + k, a, j] = chi[k, a]
    V = np.einsum("ij,jam->iam", U, B).reshape(r * e, l)
    assert np.linalg.norm(V.conj().T @ V - np.eye(l)) < 1e-12
    O = rng.normal(size=(l, l)) + 1j * rng.normal(size=(l, l))
    OR = rc.reconstruct_operator(rc.petz_kraus(V, r, e), O)
    OH = U @ np.kron(O, np.eye(r2)) @ U.conj().T
    rho = np.array([[0.7, 0.2j], [-0.2j, 0.3]])
    Nrho = rc.channel(V, r, e, rho)
    assert np.linalg.norm(OR @ Nrho - OH @ Nrho) < 1e-9
    assert np.linalg.norm(OR - OH) > 1e-3


def test_harlow_structure_data_on_blind_code():
    """HarlowData: K_p = Σ_s χ_ps W_s, W_s†W_t = δ ν_s, e ΣW_s O W_s† reconstrói O."""
    rng = np.random.default_rng(3)
    V, r, e = _blind_isometry(2, 2, 2, 3, rng)
    W, chi, nu = rc.harlow_structure(V, r, e)
    ks = rc.kraus_ops(V, r, e)
    l = V.shape[1]
    for p in range(e):
        assert np.linalg.norm(ks[p] - sum(chi[p, s] * W[s] for s in range(e))) < 1e-9
    for s in range(e):
        for t in range(e):
            expect = nu[s] * np.eye(l) if s == t else np.zeros((l, l))
            assert np.linalg.norm(W[s].conj().T @ W[t] - expect) < 1e-9
    O = rng.normal(size=(l, l)) + 1j * rng.normal(size=(l, l))
    OR = sum(W[s] @ O @ W[s].conj().T for s in range(e))
    for p in range(e):
        assert np.linalg.norm(OR @ ks[p] - ks[p] @ O) < 1e-9


def test_lean_five_qubit_amplitudes_match_python():
    """As amplitudes inteiras (×4) de Horizon/Codes/CincoQubits.lean coincidem com five_qubit_code()."""
    import re
    src = (Path(__file__).resolve().parents[1] / "Horizon" / "Codes" / "CincoQubits.lean").read_text()
    cols = []
    for name in ("a0", "a1"):
        body = re.search(rf"def {name} : Fin 32 → ℤ := !\[([^\]]*)\]", src).group(1)
        cols.append([int(x) for x in body.split(",")])
    A = np.array(cols).T
    assert np.allclose(4 * rc.five_qubit_code(), A)


def test_hs_duality_of_blindness_and_knill_laflamme_defects():
    """AK1: MK = MC† (adjunção, ω hermitiana) ⇒ AK2: normas de operador HS→HS iguais."""
    rng = np.random.default_rng(21)
    for (l, r, e) in [(2, 4, 3), (2, 8, 4), (3, 6, 3)]:
        V = rc.haar_isometry(l, r, e, rng)
        ec, ek, MC, MK = rc.hs_defect_norms(V, r, e)
        assert np.linalg.norm(MK - MC.conj().T) < 1e-9          # a adjunção, diretamente
        assert abs(ec - ek) < 1e-9 and ec > 1e-3
        # contraprova: com ω NÃO hermitiana a adjunção AK1 falha (hipótese ωᴴ=ω é usada)
        W = rng.normal(size=(e, e)) + 1j * rng.normal(size=(e, e))
        _, _, MC2, MK2 = rc.hs_defect_norms(V, r, e, omega=W)
        assert np.linalg.norm(MK2 - MC2.conj().T) > 1e-3
    Vb, r, e = _blind_isometry(2, 2, 2, 3, rng)       # cego exato ⇒ defeitos nulos (ω = 𝒩ᶜ(1/l))
    ec, ek, _, _ = rc.hs_defect_norms(Vb, r, e)
    assert ec < 1e-9 and ek < 1e-9


def test_evaporation_step_commutes_with_complementary_channel():
    """EV1 (chanC_step): chanC(stepV) = Σ_j K_j chanC(V) K_j†  (numérico, V e U aleatórios)."""
    rng = np.random.default_rng(31)
    l, r, e, rp, ep = 2, 3, 4, 2, 2           # U : B(e=4) → R'(2) ⊗ B'(2)
    V = rc.haar_isometry(l, r, e, rng)
    U = unitary_group.rvs(rp * ep, random_state=rng)
    V2 = rc.evaporation_step_V(V, U, r, rp, ep)
    assert np.allclose(V2.conj().T @ V2, np.eye(l))                  # EV3: ainda isometria
    rho = np.array([[0.7, 0.2 - 0.1j], [0.2 + 0.1j, 0.3]])
    cE = rc.complementary(V, r, e, rho)
    cE2 = rc.complementary(V2, r * rp, ep, rho)
    K = [U.reshape(rp, ep, e)[j] for j in range(rp)]
    assert np.allclose(cE2, sum(k @ cE @ k.conj().T for k in K), atol=1e-10)


def test_five_qubit_timeline_page_step():
    """ET1: I(L':R_t)=0 para t≤2 e =2 para t≥3; defeito de KL nulo ⇔ t≥3."""
    rows = rc.five_qubit_timeline()
    for row in rows:
        assert abs(row["I"] - (0.0 if row["t"] <= 2 else 2.0)) < 1e-9
        assert (row["kl"] < 1e-9) == (row["t"] >= 3)


def test_evaporation_step_strict_isometry():
    """EV1/EV3 com U : B(e=2) → R'(2)⊗B'(2) isometria estrita (e < rp·ep)."""
    rng = np.random.default_rng(32)
    l, r, e, rp, ep = 2, 3, 2, 2, 2
    V = rc.haar_isometry(l, r, e, rng)
    U = unitary_group.rvs(rp * ep, random_state=rng)[:, :e]
    assert np.allclose(U.conj().T @ U, np.eye(e))
    V2 = rc.evaporation_step_V(V, U, r, rp, ep)
    assert np.allclose(V2.conj().T @ V2, np.eye(l))
    rho = np.array([[0.6, 0.1j], [-0.1j, 0.4]])
    K = [U.reshape(rp, ep, e)[j] for j in range(rp)]
    cE = rc.complementary(V, r, e, rho)
    assert np.allclose(rc.complementary(V2, r * rp, ep, rho), sum(k @ cE @ k.conj().T for k in K), atol=1e-10)


def test_haar_hs_defect_decays_like_inverse_sqrt_r():
    """Empírico (não é teorema): ε_HS ~ r^{-1/2} para l=2, quase independente de |E|."""
    rs = (4, 8, 16, 32, 64)
    d = rc.haar_hs_scaling(2, (2, 8), rs, N=12, seed=5)
    for e in (2, 8):
        m = [d[(e, r)][0] for r in rs]
        assert all(a > b for a, b in zip(m, m[1:]))              # decresce com |R|
        assert -0.65 < rc.loglog_slope(rs, m) < -0.35


def test_haar_hs_defect_grows_with_L_and_saturates_in_E():
    """Empírico: ε_HS cresce com |L| (r fixo) e NÃO vai a zero quando |E| cresce (r=2)."""
    a = rc.haar_hs_scaling(2, (4,), (16,), 4, 3)[(4, 16)][0]
    b = rc.haar_hs_scaling(8, (4,), (16,), 4, 3)[(4, 16)][0]
    assert b > 1.5 * a
    big = rc.haar_hs_scaling(2, (16,), (2,), 4, 3)[(16, 2)][0]
    assert 0.6 < big < 0.85          # ≈ 1/√2, longe de 0


def test_hs_duality_holds_without_hermitian_omega():
    """AK2' (approxBlind_iff_approxKL'): ε_C = ε_KL mesmo com ω NÃO hermitiana (adjunção MK=MC† falha, mas as normas coincidem)."""
    rng = np.random.default_rng(4)
    for (l, r, e) in [(2, 4, 3), (3, 6, 3)]:
        V = rc.haar_isometry(l, r, e, rng)
        W = rng.normal(size=(e, e)) + 1j * rng.normal(size=(e, e))
        ec, ek, MC, MK = rc.hs_defect_norms(V, r, e, omega=W)
        assert abs(ec - ek) < 1e-9 * max(1.0, ec)
        assert np.linalg.norm(MK - MC.conj().T) > 1e-3


def test_dual_recovery_bound_holds_and_exact_case():
    """DR1–DR3 (ApproxRecovery.lean): erro real ≤ (2Sε+|E|²ε²)/τ; e = 0 no caso exato ([[5,1,3]], 2 qubits no ambiente, dim E = 4)."""
    rng = np.random.default_rng(8)
    for (l, r, e) in [(2, 16, 2), (2, 32, 2), (2, 16, 4), (3, 24, 2)]:
        V = rc.haar_isometry(l, r, e, rng)
        err, bound, eps, tau = rc.dual_recovery_check(V, r, e)
        assert err <= bound + 1e-9 and eps > 1e-3 and tau > 0
    Vr, r, e = rc.split_qubits(rc.five_qubit_code(), 5, (3, 4))
    err, bound, eps, tau = rc.dual_recovery_check(Vr, r, e)
    assert err < 1e-9 and eps < 1e-9           # recuperação exata: 𝒩†𝒩 = τ·id


def test_dual_recovery_refined_bound_is_valid_and_tighter_for_large_E():
    """DR5 (dual_recovery_approx'): erro real ≤ (2ε√τ + |L|²ε²)/τ, que independe de |E|."""
    rng = np.random.default_rng(9)
    for (l, r, e) in [(2, 16, 2), (2, 32, 4), (3, 24, 3)]:
        V = rc.haar_isometry(l, r, e, rng)
        err, bound, eps, tau = rc.dual_recovery_check(V, r, e)
        ref = rc.dual_recovery_refined_bound(V, r, e)
        assert err <= ref + 1e-9
    V = rc.haar_isometry(2, 32, 4, rng)
    assert rc.dual_recovery_refined_bound(V, 32, 4) < rc.dual_recovery_check(V, 32, 4)[1]


def test_dual_recovery_split_bound_is_valid_and_linear_term_is_small():
    """DR6 (dual_recovery_approx_split): erro ≤ (2δ+|L|²ε²)/τ; numericamente δ=‖D_KL(ω†)‖_F ≪ ε‖ω‖_F."""
    rng = np.random.default_rng(10)
    for (l, r, e) in [(2, 32, 2), (2, 64, 4), (3, 48, 3)]:
        V = rc.haar_isometry(l, r, e, rng)
        err, delta, lin_bound, split = rc.dual_recovery_split(V, r, e)
        assert err <= split + 1e-9
        assert delta < 0.5 * lin_bound            # o termo linear NÃO satura a cota ε‖ω‖


def test_dual_recovery_trace_preservation_condition():
    """DR7 (dual_tp_iff/dual_tp_card): τ⁻¹𝒩† é TP ⇔ τ⁻¹𝒩(1)=1; |L|=τ|R| é necessária."""
    Vr, r, e = rc.split_qubits(rc.five_qubit_code(), 5, (3, 4))     # 2 qubits no ambiente
    defect, tau, card = rc.dual_tp_defect(Vr, r, e)
    assert defect < 1e-9 and abs(card - 1) < 1e-9                    # aqui o recuperador dual É um canal
    Vr, r, e = rc.split_qubits(rc.five_qubit_code(), 5, (4,))        # 1 qubit: recuperação exata, mas NÃO TP
    defect, tau, card = rc.dual_tp_defect(Vr, r, e)
    assert defect > 1 and abs(card - 1) > 0.5
    assert rc.dual_recovery_check(Vr, r, e)[0] < 1e-9                # ...mesmo sendo 𝒩†𝒩 = τ·id
    rng = np.random.default_rng(12)
    V = rc.haar_isometry(2, 32, 2, rng)
    assert rc.dual_tp_defect(V, 32, 2)[0] > 1                        # Haar: longe de TP


def test_petz_beats_dual_in_hs_error_and_is_exact_on_blind_codes():
    """Petz (CPTP) tem erro HS→HS menor que o dual τ⁻¹𝒩† (CP) em Haar; ambos ≈ 0 no [[5,1,3]] cego."""
    rng = np.random.default_rng(13)
    for (l, r, e) in [(2, 32, 2), (2, 32, 4)]:
        V = rc.haar_isometry(l, r, e, rng)
        ep = rc.recovery_hs_error(V, r, e, rc.petz_kraus(V, r, e))
        ed = rc.recovery_hs_error(V, r, e, rc.dual_kraus(V, r, e))
        assert ep < ed
    Vr, r, e = rc.split_qubits(rc.five_qubit_code(), 5, (3, 4))
    assert rc.recovery_hs_error(Vr, r, e, rc.petz_kraus(Vr, r, e)) < 1e-9
    assert rc.recovery_hs_error(Vr, r, e, rc.dual_kraus(Vr, r, e)) < 1e-9


def test_linear_term_is_second_order_in_haar():
    """Empírico: δ/ε² limitado (< 1) e δ ≪ ε‖ω‖_F em Haar, para |L| = 2, 3 (suporte à conjectura δ ~ ε²)."""
    t = rc.delta_over_eps2_table((2, 3), 2, (32,), 6, 14)
    for (l, r), (m, sd, rel) in t.items():
        assert m < 1.0 and rel < 0.5


def test_step_blind_ratio_respects_proved_bound():
    """`approxBlind_step`: ε' ≤ |E|·ε (teorema); empiricamente em Haar a razão é bem < |E|."""
    t = rc.step_blind_ratio_table(2, 4, 2, 2, (8,), 6, 5)
    for r, (m, sd, N) in t.items():
        assert 0 < m < 4.0 and m < 1.5
    z = rc.step_blind_ratio_table(2, 4, 4, 1, (8,), 3, 5)
    assert z[8][0] < 1e-9


def test_traceless_norm_far_below_trivial_bound():
    """Máx. numérico da norma em traço nulo ≈ √(⌊e²/2⌋/e) (ajuste, e=2,3), < |E| (cota provada)."""
    for e in (2, 3):
        m, sd = rc.max_traceless_norm(e, e, e, 3, 3)
        assert abs(m - (np.floor(e * e / 2) / e) ** 0.5) < 1e-4 and m < e


def test_haar_emission_below_worst_case():
    (hn, _), (hu, _), (wn, wu) = rc.haar_vs_worst_emission(3, 8, 4, restarts=3)
    assert hn < wn and hu < wu and wn < 3


def test_traceless_sup_independent_of_output_dims():
    a = rc.max_traceless_norm(2, 4, 2, 3, 1)[0]
    b = rc.max_traceless_norm(2, 2, 4, 3, 1)[0]
    assert abs(a - 1) < 1e-6 and abs(b - 1) < 1e-6


def test_sqrt_Rprime_saturation():
    for rp, ep in [(2, 2), (3, 2), (4, 3)]:
        ratio, tr = rc.emission_saturation_ratio(rp, ep, 1)
        assert abs(ratio - rp ** 0.5) < 1e-9 and tr < 1e-9


def test_saturating_code_attains_sqrt_Rprime():
    for n in (2, 3, 4):
        V = rc.saturating_code(n)
        assert np.allclose(V.conj().T @ V, np.eye(2))
        eps, eps2, ratio = rc.saturating_code_ratio(n)
        assert abs(eps - n ** -0.5) < 1e-9 and abs(eps2 - 1) < 1e-9 and abs(ratio - n ** 0.5) < 1e-9


def test_hs_blindness_misleading_vs_trace():
    """Código saturante: ε_HS = n^{-1/2} → 0, mas ε_1 ≥ 1 (cota inferior por amostragem)."""
    for n in (2, 4):
        V = rc.saturating_code(n)
        assert abs(rc.hs_defect_norms(V, n, 2 * n)[1] - n ** -0.5) < 1e-9
        assert rc.trace_blindness_lower(V, n, 2 * n, 30, 1) > 0.99


def test_dual_trace_bound_holds_numerically():
    rng = np.random.default_rng(3)
    for e, r in [(2, 32), (3, 32)]:
        for _ in range(3):
            V = rc.haar_isometry(2, r, e, rng)
            err, bound, eps, tau = rc.dual_trace_check(V, r, e, 15, 0)
            assert err <= bound + 1e-9
    Vr, r, e = rc.split_qubits(rc.five_qubit_code(), 5, (4,))
    assert rc.dual_trace_check(Vr, r, e, 5, 0)[0] < 1e-9


def test_validation_script_theorem_checks_pass(capsys, monkeypatch):
    sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "experiments" / "validation"))
    import run_validation as rv
    monkeypatch.setattr(sys, "argv", ["run_validation.py", "--N", "2"])
    assert rv.main() == 0


def test_cptp_completion_bound_and_hypothesis():
    rng = np.random.default_rng(4)
    for e, r in [(2, 32), (3, 32)]:
        for _ in range(3):
            V = rc.haar_isometry(2, r, e, rng)
            d = rc.cptp_completion_check(V, r, e, 15, 0)
            assert d["ok"] and d["erro"] <= d["cota"] + 1e-9
            assert d["lam_over_tau"] > 1.0   # c = 1/τ NÃO é admissível em Haar (resultado negativo)
    Vr, r, e = rc.split_qubits(rc.five_qubit_code(), 5, (4,))
    d = rc.cptp_completion_check(Vr, r, e, 5, 0)
    assert d["erro"] < 1e-9 and abs(d["lam_over_tau"] - 1) < 1e-9


def test_trace_scaling_table_shape_and_order():
    t = rc.trace_scaling_table(2, (2,), (8, 32), 3, 10, 2026)
    assert set(t) == {(2, 8), (2, 32)}
    assert t[(2, 32)][2] < t[(2, 8)][2]  # ε₁ (cota inferior) decresce com |R|
    assert all(v[2] >= 0 for v in t.values())


def test_hp_code_is_isometry_and_clifford_bimodal():
    rng = np.random.default_rng(5)
    for kind in ("haar", "clifford"):
        V, r, e = rc.hp_code_isometry(1, 2, 1, rng, kind)
        assert np.allclose(V.conj().T @ V, np.eye(2)) and r * e == V.shape[0]
    # d = k+n_B: |E| = 1 ⇒ cego; d = 0: Z tem tudo ⇒ ε₁ = 1
    V, r, e = rc.hp_code_isometry(1, 2, 3, rng, "haar")
    assert rc.hp_trace_blindness(V, r, e, 5, 1) < 1e-9
    V, r, e = rc.hp_code_isometry(1, 2, 0, rng, "haar")
    assert rc.hp_trace_blindness(V, r, e, 5, 1) > 0.99


def test_hp_depth_zero_is_blind_and_bimodal():
    t = rc.hp_depth_table(1, 2, 1, (0, 20), 8, 5, 3)
    assert t[0][0] < 1e-9 and t[0][2] == 1.0       # U = 1: o diário está em D
    assert all(0.0 <= v[4] <= 1.0 for v in t.values())


def test_stabilizer_tableau_matches_unitary_and_exact_count():
    import stabilizer_hp as sh
    k, nb = 1, 3
    for seed in range(8):
        for d, dep in ((1, 30), (2, 120)):
            r1, r2 = np.random.default_rng(seed), np.random.default_rng(seed)
            x, z = sh.clifford_images(k + nb, k, r1, dep)
            V, r, e = rc.hp_code_isometry(k, nb, d, r2, "clifford", dep)
            eps = rc.hp_trace_blindness(V, r, e, 15, 1)
            assert (eps < 0.05) or (eps > 0.95)
            assert sh.leaks(x, z, d) == (eps > 0.5)
    # contagem exata (U uniforme): n=3,d=2 → 0,1369…; limites triviais
    assert abs(sh.uniform_leak_prob_exact(3, 2) - 0.13690) < 1e-4
    assert sh.uniform_leak_prob_exact(3, 3) == 0.0
    assert sh.union_bound(1, 3, 2) >= sh.uniform_leak_prob_exact(3, 2)
    c = sh.leak_curve(3, 1, 2, (0, 200), 500, 1)
    assert c[0][0] == 0.0 and 0.08 < c[200][0] < 0.26


def test_figcheck_rejects_overlap_and_accepts_clean(tmp_path):
    import sys
    from pathlib import Path
    sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "experiments" / "figures"))
    import matplotlib.pyplot as plt
    import figcheck
    x = np.linspace(0, 1, 30)
    fig, ax = plt.subplots(); ax.plot(x, x, label="legenda sobre a linha"); ax.legend(loc="center")
    with pytest.raises(RuntimeError, match="sobrepostos"):
        figcheck.save_fig(fig, tmp_path / "ruim.png")
    plt.close(fig)
    fig, ax = plt.subplots(); ax.plot(x, x, label="legenda fora"); ax.legend(loc="upper left", bbox_to_anchor=(1.02, 1))
    figcheck.save_fig(fig, tmp_path / "boa.png")
    assert (tmp_path / "boa.png").exists()


def test_petz_infidelity_clifford_formula_and_haar_independence():
    import stabilizer_hp as sh
    rng = np.random.default_rng(9)
    for _ in range(6):
        seed = int(rng.integers(1 << 30))
        x, z = sh.clifford_images(4, 1, np.random.default_rng(seed), 120)
        V, r, e = rc.hp_code_isometry(1, 3, 2, np.random.default_rng(seed), "clifford", 120)
        assert abs(rc.hp_petz_infidelity(V, r, e) - (1 - 2.0 ** (-sh.leak_dim(x, z, 2)))) < 1e-8
    p = sh.uniform_leak_dim_probs_exact(3, 2)
    assert abs(sum(p) - 1) < 1e-12 and abs(p[0] - (1 - sh.uniform_leak_prob_exact(3, 2))) < 1e-12
    t = rc.hp_haar_nb_table(1, (2, 3), 1, 4, 5)
    assert t[3][0] < t[2][0]


def test_petz_infidelity_subgroup_formula_k2():
    import stabilizer_hp as sh
    rng = np.random.default_rng(21)
    for d in (1, 2):
        seed = int(rng.integers(1 << 30))
        x, z = sh.clifford_images(5, 2, np.random.default_rng(seed), 100)
        V, r, e = rc.hp_code_isometry(2, 3, d, np.random.default_rng(seed), "clifford", 100)
        S = sh.leak_group_size(x, z, d)
        assert abs(rc.hp_petz_infidelity(V, r, e) - (1 - 1 / S)) < 1e-8
    pr = sh.leak_size_probs(6, 2, 2, 150, 300, 1)
    assert abs(sum(p for p, _ in pr.values()) - 1) < 1e-12


def test_ptm_of_petz_is_projection_on_commutant_and_fe_from_ptm():
    import stabilizer_hp as sh
    rng = np.random.default_rng(33)
    for k, nb, d in ((1, 3, 1), (1, 3, 2), (2, 3, 2)):
        seed = int(rng.integers(1 << 30))
        x, z = sh.clifford_images(k + nb, k, np.random.default_rng(seed), 100)
        V, r, e = rc.hp_code_isometry(k, nb, d, np.random.default_rng(seed), "clifford", 100)
        labs, ptm = rc.petz_ptm(V, r, e, k)
        S = sh.leaked_logical_paulis(x, z, d, k)
        perp = set(sh.commutant_paulis(S, k))
        pred = np.diag([1.0 if lab in perp else 0.0 for lab in labs])
        assert np.abs(ptm - pred).max() < 1e-8
        assert len(S) * len(perp) == 4**k                       # dualidade simplética (§6.20)
        fe = rc.entanglement_fidelity(V, r, e, rc.petz_kraus(V, r, e))
        assert abs(fe - np.trace(ptm).real / 4**k) < 1e-8       # F_e = (1/4^k) Σ Λ_aa


def test_h18_env_fidelity_bound_all_pairs():
    import scipy.linalg as sl
    sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "experiments" / "hayden_preskill"))
    from hayden_preskill import clifford_unitary
    rng = np.random.default_rng(909)
    n, nb = 4, 3
    worst, nontriv = -1.0, 0
    for i in range(24):
        seed = int(rng.integers(1 << 30))
        U0 = clifford_unitary(n, np.random.default_rng(seed), 100)
        G = rng.normal(size=(16, 16)) + 1j * rng.normal(size=(16, 16))
        G = (G + G.conj().T) / 2
        th = 0.0 if i < 8 else float(rng.uniform(0.02, 0.4))
        W = sl.expm(-1j * th * G / np.linalg.norm(G, 2))
        V, r, e = rc.hp_code_from_unitary(W @ U0, 1, nb, 2)
        for lam, f in rc.env_fidelity_bound_pairs(V, r, e):
            worst = max(worst, lam - f)
            nontriv += int(f < 1 - 1e-6)
    # H18: Λ_bb ≤ F_a (a refutação do PR #61 era bug: XZ é anti-hermitiano e `eigh` o tratava como hermitiano)
    assert worst < 1e-9
    assert nontriv > 0


def test_h20_direct_term_bounded_by_env_fidelity_any_recovery():
    import scipy.linalg as sl
    sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "experiments" / "hayden_preskill"))
    from hayden_preskill import clifford_unitary
    rng = np.random.default_rng(1618)
    worst_d, worst_l, cnt = -9.0, -9.0, 0
    for _ in range(10):
        seed = int(rng.integers(1 << 30))
        U0 = clifford_unitary(4, np.random.default_rng(seed), 100)
        G = rng.normal(size=(16, 16)) + 1j * rng.normal(size=(16, 16))
        G = (G + G.conj().T) / 2
        U = sl.expm(-1j * rng.uniform(0, 0.8) * G / np.linalg.norm(G, 2)) @ U0
        V, r, e = rc.hp_code_from_unitary(U, 1, 3, 2)
        recs = [rc.petz_kraus(V, r, e)]
        for _ in range(3):                                        # r -> 2 ⊗ m, traça m: Kraus aleatórios
            W = unitary_group.rvs(r, random_state=rng)
            recs.append([W.reshape(2, r // 2, r)[:, j, :] for j in range(r // 2)])
        for Ms in recs:
            for lam, D, F in rc.direct_term_any_recovery(V, r, e, Ms):
                worst_d = max(worst_d, D - F); worst_l = max(worst_l, lam - F); cnt += 1
    assert cnt > 0 and worst_d < 1e-9 and worst_l < 1e-9


def test_h21_fe_bound_three_paulis_k1():
    import scipy.linalg as sl
    sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "experiments" / "hayden_preskill"))
    from hayden_preskill import clifford_unitary
    rng = np.random.default_rng(99)
    worst, gaps = -9.0, []
    for i in range(18):
        U0 = clifford_unitary(4, np.random.default_rng(int(rng.integers(1 << 30))), 100)
        G = rng.normal(size=(16, 16)) + 1j * rng.normal(size=(16, 16))
        G = (G + G.conj().T) / 2
        U = U0 if i < 6 else sl.expm(-1j * rng.uniform(0.02, 1) * G / np.linalg.norm(G, 2)) @ U0
        V, r, e = rc.hp_code_from_unitary(U, 1, 3, 2)
        fe = rc.entanglement_fidelity(V, r, e, rc.petz_kraus(V, r, e))
        B = rc.fe_bound_three_paulis(V, r, e)
        worst = max(worst, fe - B); gaps.append(B - fe)
        if i < 6:
            assert abs(B - fe) < 1e-8                      # Clifford exato: cota saturada
    assert worst < 1e-9 and max(gaps) < 0.1


def test_h22_fe_gap_haar_nb_stable_and_nonnegative():
    t = rc.fe_gap_nb_table(1, (2, 3, 4), 6, 2222)
    assert all(v[4] > -1e-9 for v in t.values())                  # B limita F_e (H20/H21)
    assert abs(t[4][2] - t[3][2]) < 0.05                          # folga estabiliza em n_B (d=1: ~0,12)
    t2 = rc.fe_gap_nb_table(2, (2, 3, 4), 6, 2222)
    assert max(v[2] for v in t2.values()) < 0.05 < min(v[2] for v in t.values())   # d=2 ≪ d=1


def test_h23_fe_gap_peaks_at_d1():
    t = rc.fe_gap_d_table(3, (0, 1, 2, 3), 6, 3333)
    assert all(v[4] > -1e-9 for v in t.values())
    assert abs(t[0][0] - 0.25) < 1e-6 and t[0][2] < 1e-6      # d=0: só a identidade passa, B=F_e=1/4
    assert t[3][2] < 0.05 and t[1][2] == max(v[2] for v in t.values())


def test_h24_optimal_recovery_between_petz_and_bound():
    rng = np.random.default_rng(8080)
    for _ in range(3):
        V, r, e = rc.hp_code_isometry(1, 3, 1, rng, "haar")
        pe = rc.entanglement_fidelity(V, r, e, rc.petz_kraus(V, r, e))
        B = rc.fe_bound_three_paulis(V, r, e)
        o = rc.optimal_recovery_fe(V, r, e, restarts=1, iters=400, seed=0)
        o2 = rc.optimal_recovery_fe(V, r, e, restarts=1, iters=400, seed=1, petz_start=False)
        assert pe - 1e-9 <= o <= B + 1e-9                         # Petz é factível; B limita toda recuperação
        assert o - pe < 0.03 and B - o > 0.05                     # H24: Petz quase ótimo, B frouxa (d=1)
        assert abs(o - o2) < 1e-4                                 # início aleatório chega ao mesmo valor


def test_h25_refuted_commutator_and_h26_spectral_fidelity():
    """σ_+ + σ_- = (2/e)·1 ⇒ [σ_+,σ_-]=0 (H25 refutada: a variável é identicamente 0) e
    F = Σ √(λ(2/e−λ)) (fórmula espectral)."""
    rng = np.random.default_rng(6060)
    for kind in ("haar", "clifford"):
        for d in (1, 2):
            V, r, e = rc.hp_code_isometry(1, 3, d, rng, kind, 100)
            for a in (1, 2, 3):
                sp, sm = rc.env_states_pm(V, r, e, a)
                assert np.abs(sp + sm - 2.0 / e * np.eye(e)).max() < 1e-12
                assert np.linalg.norm(sp @ sm - sm @ sp) < 1e-12
                F = np.linalg.svd(rc._psd_sqrt(sp) @ rc._psd_sqrt(sm), compute_uv=False).sum()
                assert abs(F - rc.env_fidelity_spectral(sp, e)) < 1e-8


def test_h27_spectral_dispersion_limits():
    rng = np.random.default_rng(7070)
    V, r, e = rc.hp_code_isometry(1, 3, 1, rng, "clifford", 100)
    assert rc.env_spectral_dispersion(V, r, e) < 1e-10               # Clifford: σ_± iguais ou ortogonais
    V, r, e = rc.hp_code_isometry(1, 3, 1, rng, "haar")
    q = rc.env_spectral_dispersion(V, r, e)
    assert 0.1 < q < 0.25                                            # Haar: longe de ambos os extremos


def test_h29_petz_exactly_optimal_when_env_dim_2_k1():
    rng = np.random.default_rng(1212)
    for nb in (2, 3):
        for _ in range(3):
            V, r, e = rc.hp_code_isometry(1, nb, nb, rng, "haar")          # d = n_B  ⇒ |E| = 2
            assert e == 2
            pe = rc.entanglement_fidelity(V, r, e, rc.petz_kraus(V, r, e))
            assert abs(rc.optimal_recovery_fe(V, r, e, restarts=1, iters=300, seed=3, m=8) - pe) < 1e-10
    V, r, e = rc.hp_code_isometry(1, 3, 2, rng, "haar")                   # controle: |E| = 4 ⇒ gap > 0
    pe = rc.entanglement_fidelity(V, r, e, rc.petz_kraus(V, r, e))
    assert rc.optimal_recovery_fe(V, r, e, restarts=1, iters=300, seed=3, m=16) - pe > 1e-8


def test_h30_refuted_petz_not_exactly_optimal_for_k2_even_when_env_small():
    """H30 (Petz exato se |E|≤|L|) refutada: k=2 tem gap>0 com |E|=4 (=|L|) e, minúsculo mas real, com
    |E|=2; o zero exato de H29 vale só para k=1 (§7.38)."""
    rng = np.random.default_rng(4546)
    V, r, e = rc.hp_code_isometry(2, 2, 3, rng, "haar")                        # k=2, |E|=2
    pe = rc.entanglement_fidelity(V, r, e, rc.petz_kraus(V, r, e))
    assert rc.optimal_recovery_fe(V, r, e, restarts=1, iters=300, seed=3, m=8) - pe > 1e-11
    V, r, e = rc.hp_code_isometry(2, 2, 2, rng, "haar")                        # k=2, |E|=4=|L|
    pe = rc.entanglement_fidelity(V, r, e, rc.petz_kraus(V, r, e))
    assert rc.optimal_recovery_fe(V, r, e, restarts=1, iters=300, seed=3, m=16) - pe > 1e-5


def test_h31_h32_pauli_complement_family_and_reduction():
    rng = np.random.default_rng(6161)
    for _ in range(6):                                                 # H31: família de 3 parâmetros
        V, r, e = rc.pauli_complement_code(rng.dirichlet(np.ones(4)))
        pe = rc.entanglement_fidelity(V, r, e, rc.petz_kraus(V, r, e))
        assert abs(rc.optimal_recovery_fe(V, r, e, restarts=1, iters=300, seed=1, m=16) - pe) < 1e-10
    rng = np.random.default_rng(6262)
    for nb in (2, 3):                                                  # H32: redução (|E|=2 HP ⇒ Pauli)
        V, r, e = rc.hp_code_isometry(1, nb, nb, rng, "haar")
        pe = rc.entanglement_fidelity(V, r, e, rc.petz_kraus(V, r, e))
        s, pr, _ = rc.env2_pauli_probs(V, r, e)
        assert pr.min() > -1e-10 and abs(pr.sum() - 1) < 1e-10        # positividade completa
        V2, r2, e2 = rc.pauli_complement_code(np.clip(pr, 0, None) / np.clip(pr, 0, None).sum())
        assert abs(pe - rc.entanglement_fidelity(V2, r2, e2, rc.petz_kraus(V2, r2, e2))) < 1e-8


def test_h34_optimal_recovery_equals_max_fidelity_complementary():
    rng = np.random.default_rng(7373)
    for k, nb, d, kind in ((1, 2, 1, "haar"), (1, 3, 2, "haar"), (2, 2, 2, "haar"), (1, 3, 1, "clifford")):
        V, r, e = rc.hp_code_isometry(k, nb, d, rng, kind, 100)
        o = rc.optimal_recovery_fe(V, r, e, restarts=1, iters=300, seed=1, m=min(4 * e, 2 * (2 ** k) * r))
        assert abs(o - rc.fe_opt_by_fidelity(V, r, e)) < 1e-5


def test_h33_refuted_petz_is_not_fidelity_at_sigma_E_in_general():
    """F²(J_c, 1/l⊗𝒩^c(1/l)) = F_e(Petz) só em casos simétricos; em Haar k=1,|E|=8 difere >1e-3."""
    rng = np.random.default_rng(7373)
    V, r, e = rc.hp_code_isometry(1, 2, 1, rng, "haar")
    l = 2
    J = rc.choi_complementary(V, r, e)
    sE = np.einsum("rei,rfi->ef", V.reshape(r, e, l), V.reshape(r, e, l).conj()) / l
    f2 = np.linalg.svd(rc._psd_sqrt(J) @ rc._psd_sqrt(np.kron(np.eye(l) / l, sE)), compute_uv=False).sum() ** 2
    pe = rc.entanglement_fidelity(V, r, e, rc.petz_kraus(V, r, e))
    assert pe - f2 > 1e-3


def test_pauli_family_closed_form_petz_and_fidelity():
    """F_e(Petz)=(Σ√p)²/4 e Λ_bb = 2(√(p_I p_b)+√(p_b' p_b'')) na família de Pauli."""
    rng = np.random.default_rng(1)
    for _ in range(4):
        p = rng.dirichlet(np.ones(4))
        V, r, e = rc.pauli_complement_code(p)
        pe = rc.entanglement_fidelity(V, r, e, rc.petz_kraus(V, r, e))
        assert abs(pe - np.sqrt(p).sum() ** 2 / 4) < 1e-10
        labs, ptm = rc.petz_ptm(V, r, e, 1)
        lam = np.real(np.diag(ptm))
        idx = {"X": 2, "Y": 3, "Z": 1}                      # ordem de labs: (0,0),(0,1)=Z,(1,0)=X,(1,1)=Y
        pI, pX, pY, pZ = p
        pred = {"Z": 2 * (np.sqrt(pI * pZ) + np.sqrt(pX * pY)), "X": 2 * (np.sqrt(pI * pX) + np.sqrt(pY * pZ)),
                "Y": 2 * (np.sqrt(pI * pY) + np.sqrt(pX * pZ))}
        for nme, i in idx.items():
            assert abs(lam[i] - pred[nme]) < 1e-10
        assert abs(rc.fe_opt_by_fidelity(V, r, e) - pe) < 1e-6          # máx em ω=1/2 (simetria + concavidade)


def test_h35_omega_star_local_quadratic_and_petz_between():
    """Dentro de um código, F²(ω*) − F²(ω*+t(σ_E−ω*)) ∝ t² (inclinação ≈ 2); Petz fica entre F²(σ_E) e o ótimo."""
    rng = np.random.default_rng(8484)
    for _ in range(2):
        V, r, e = rc.hp_code_isometry(1, 3, 1, rng, "haar", 100)
        l = 2
        w, fs, fsE = rc.optimal_omega(V, r, e)
        sJ = rc._psd_sqrt(rc.choi_complementary(V, r, e))
        Vt = V.reshape(r, e, l)
        sE = np.einsum("rei,rfi->ef", Vt, Vt.conj()) / l
        ts = np.array([0.05, 0.1, 0.2, 0.4])
        g = np.array([fs - np.linalg.svd(sJ @ rc._psd_sqrt(np.kron(np.eye(l) / l, w + t * (sE - w))),
                                         compute_uv=False).sum() ** 2 for t in ts])
        assert 1.85 < np.polyfit(np.log(ts), np.log(g), 1)[0] < 2.1
        pe = rc.entanglement_fidelity(V, r, e, rc.petz_kraus(V, r, e))
        assert fsE - 1e-9 <= pe <= fs + 1e-8


def test_h36_h37_phi_in_unit_interval_and_not_constant_across_families():
    """φ = (F_e(Petz) − F²(σ_E)) / (F²(ω*) − F²(σ_E)) ∈ [0,1] (ordem F²(σ_E) ≤ Petz ≤ ótimo) e
    varia muito em Clifford perturbado (concentração de medida explica a constância em Haar)."""
    import scipy.linalg as sl
    sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "experiments" / "hayden_preskill"))
    from hayden_preskill import clifford_unitary
    rng = np.random.default_rng(9292)
    phis = []
    for _ in range(6):
        U0 = clifford_unitary(4, np.random.default_rng(int(rng.integers(1 << 30))), 100)
        G = rng.normal(size=(16, 16)) + 1j * rng.normal(size=(16, 16))
        G = (G + G.conj().T) / 2
        th = 10 ** rng.uniform(np.log10(0.05), 0)
        V, r, e = rc.hp_code_from_unitary(sl.expm(-1j * th * G / np.linalg.norm(G, 2)) @ U0, 1, 3, 1)
        _, fs, f0 = rc.optimal_omega(V, r, e)
        pe = rc.entanglement_fidelity(V, r, e, rc.petz_kraus(V, r, e))
        if fs - f0 > 1e-6:
            phis.append((pe - f0) / (fs - f0))
    phis = np.array(phis)
    assert phis.min() > -1e-6 and phis.max() < 1 + 1e-6
    assert phis.std(ddof=1) > 0.05


def test_h38_gap_and_petz_fe_stable_up_to_n7_haar_d1():
    """Haar k=1 d=1: F_e(Petz)≈0,765 e a folga B−F_e≈0,12 estáveis de n_B=4 a 6 (n=7); §7.43."""
    t = rc.fe_gap_nb_table(1, (4, 6), 6, 1414)
    assert all(v[4] > 0 for v in t.values())
    assert abs(t[6][0] - 0.765) < 0.01 and abs(t[4][0] - 0.765) < 0.015
    assert abs(t[6][2] - t[4][2]) < 0.01 and 0.115 < t[6][2] < 0.135


def test_h39_petz_near_optimal_at_n6_haar_d1():
    """ótimo − Petz ∈ [2e-4, 2e-3] em Haar k=1 d=1, n_B=4 (n=5); início aleatório = início em Petz."""
    rng = np.random.default_rng(1515)
    for _ in range(2):
        V, r, e = rc.hp_code_isometry(1, 4, 1, rng, "haar")
        pe = rc.entanglement_fidelity(V, r, e, rc.petz_kraus(V, r, e))
        o = rc.optimal_recovery_fe(V, r, e, restarts=1, iters=150, seed=1, m=4 * e)
        o2 = rc.optimal_recovery_fe(V, r, e, restarts=1, iters=300, seed=2, m=4 * e, petz_start=False)
        assert 2e-4 < o - pe < 2e-3 and abs(o - o2) < 1e-5


def test_h40_closed_form_lower_bound_of_optimal_fe():
    rng = np.random.default_rng(1616)
    for _ in range(3):
        V, r, e = rc.hp_code_isometry(1, 3, 1, rng, "haar")
        est = rc.fe_lower_closed(V, r, e)
        _, fs, f0 = rc.optimal_omega(V, r, e)
        assert abs(est - f0) < 1e-10                                    # = F²(σ_E), σ_E = 1/e
        pe = rc.entanglement_fidelity(V, r, e, rc.petz_kraus(V, r, e))
        o = rc.optimal_recovery_fe(V, r, e, restarts=1, iters=150, seed=1, m=4 * e)
        assert est <= pe + 1e-9 and est <= o + 1e-9 and 3e-3 < o - est < 1.2e-2


def test_h41_h42_gradient_at_uniform_omega_scale():
    """κ = ‖P∇F²(1/e)‖_F / (√e F²): ≈0,078 em d=1 (e=8) e ≈0,013 em d=2 (e=4); H41 (γ∝e^−0,5) e H42 refutadas."""
    rng = np.random.default_rng(1717)
    V, r, e = rc.hp_code_isometry(1, 3, 1, rng, "haar")
    gn, f0 = rc.grad_f2_uniform_norm(V, r, e)
    assert 0.06 < gn / (np.sqrt(e) * f0) < 0.1
    V, r, e = rc.hp_code_isometry(1, 3, 2, rng, "haar")
    gn, f0 = rc.grad_f2_uniform_norm(V, r, e)
    assert 0.005 < gn / (np.sqrt(e) * f0) < 0.03


def test_h43_pauli_family_cauchy_schwarz_and_bound_slack():
    """Λ_b = F_a cosα (Cauchy–Schwarz) na família V_p; B−F_e = ¼Σ(min F − Λ_b) ≥ 0; zero em uniforme/puro/(½,½,0,0)."""
    rng = np.random.default_rng(1919)
    gaps = []
    for _ in range(100):
        p = rng.dirichlet(np.ones(4))
        err, gap, mn = rc.pauli_family_cauchy_schwarz(p)
        assert err < 1e-12 and mn > -1e-12
        gaps.append(gap)
    assert min(gaps) > 0 and 0.02 < np.mean(gaps) < 0.035 and max(gaps) < 0.13
    for p in ([.25] * 4, [1, 0, 0, 0], [.5, .5, 0, 0], [0, 0, .5, .5]):
        assert abs(rc.pauli_family_cauchy_schwarz(p)[1]) < 1e-12
    p = rng.dirichlet(np.ones(4)); V, r, e = rc.pauli_complement_code(p)
    pe = rc.entanglement_fidelity(V, r, e, rc.petz_kraus(V, r, e))
    assert abs((rc.fe_bound_three_paulis(V, r, e) - pe) - rc.pauli_family_cauchy_schwarz(p)[1]) < 1e-12


def test_h44_petz_twirl_k3_and_negative_control():
    """H44/H44c (§7.49): Λ_Petz = projeção em S⊥ também em k=3 e n_B=4; Clifford perturbado falha."""
    import h44_h45 as hh
    sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "experiments" / "hayden_preskill"))
    rows = hh.h44(n_per=3)
    assert max(r[4] for r in rows) < 1e-8 and max(r[5] for r in rows) < 1e-8
    assert any(r[3] > 1 for r in rows)                       # há S nontrivial (não vacuoso)
    ctrl = hh.h44c(6)
    assert np.mean(np.array(ctrl) > 1e-3) >= 0.8


def test_h45_optimal_recovery_never_exceeds_inverse_leak_group():
    """H45 (§7.49): nenhuma recuperação (Reimpell–Werner, inícios aleatórios) excede 1/|S| em Clifford."""
    import h44_h45 as hh
    import stabilizer_hp as sh
    for k, nb, d in ((1, 3, 1), (2, 3, 3)):
        for s in (11, 12):
            V, r, e, S = hh.clifford_case(k, nb, d, s)
            opt = rc.optimal_recovery_fe(V, r, e, restarts=2, iters=150, seed=s)
            assert opt <= 1 / len(S) + 1e-8
            assert opt >= 1 / len(S) - 1e-6


def test_h17_lemma_L1_recoverable_on_R_iff_in_commutant():
    """§7.50 L1/L2: (h⊗1)V = VP tem solução h só em R sse P ∈ S⊥; ρ=𝒩(1/l) é projetor normalizado."""
    import itertools
    import h44_h45 as hh
    import stabilizer_hp as sh
    rng = np.random.default_rng(77)
    n_in = n_out = 0
    for k, nb, d in ((1, 3, 1), (2, 3, 2), (2, 3, 3)):
        for _ in range(2):
            V, r, e, S = hh.clifford_case(k, nb, d, int(rng.integers(1 << 30)))
            perp = set(sh.commutant_paulis(S, k))
            ev = np.linalg.eigvalsh(rc.channel(V, r, e, np.eye(2**k) / 2**k))
            nz = ev[ev > 1e-10]
            assert np.ptp(nz) < 1e-9
            A = V.reshape(r, e * 2**k)
            for xs in itertools.product((0, 1), repeat=2 * k):
                lab = (tuple(xs[:k]), tuple(xs[k:]))
                B = (V @ rc.logical_pauli(*lab)).reshape(r, e * 2**k)
                h = B @ np.linalg.pinv(A, rcond=1e-10)
                ok = np.abs(h @ A - B).max() < 1e-9
                assert ok == (lab in perp)
                n_in += ok
                n_out += not ok
    assert n_in > 0 and n_out > 0


def test_h46_random_starts_reach_but_never_exceed_bound():
    """H46 (§7.51): inícios aleatórios puros chegam a 1/|S| (|S|>1) sem excedê-lo."""
    import h44_h45 as hh
    V, r, e, S = hh.clifford_case(1, 3, 1, 4603)
    assert len(S) > 1
    opt = rc.optimal_recovery_fe(V, r, e, restarts=3, iters=200, seed=4603, petz_start=False)
    assert 1 / len(S) - 1e-6 <= opt <= 1 / len(S) + 1e-8


def test_h47_petz_equals_twirl_as_channel_choi():
    """H47 (§7.52): Choi(Petz∘N) = Choi(twirl sobre S intrínseco), k=1,2,3."""
    import h44_h45 as hh
    rows = hh.h47(per=1)
    assert max(r[5] for r in rows) < 1e-8
    assert all(r[3] == r[4] for r in rows)


def test_h48_refuted_sigma_generic():
    """H48 (σ genérico, §7.53) é refutada: erro > 1e-8 nos casos com |S|>1; |S|=1 é trivial."""
    import h44_h45 as h
    rows = h.h48()
    big = [r for r in rows if r[3] > 1]
    assert len(big) >= 3
    assert all(r[6] > 1e-3 for r in big)
    assert all(r[6] < 1e-8 for r in rows if r[3] == 1)


def test_h49_lower_bound_sigma_generic():
    """H49 (§7.54): F_e(σ) >= F_pred(σ) em 40 códigos × 5 σ (não refutada); |S|>1 em dezenas de pares."""
    import h44_h45 as h
    rows = h.h49()
    assert len(rows) == 200
    big = [r for r in rows if r[3] > 1]
    assert len(big) >= 100
    assert all(r[4] - r[5] > -1e-9 for r in rows)


def test_h50_pauli_symmetry_fe_sigma():
    """H50 (§7.55): F_e(σ) = F_e(PσP†) para todo Pauli lógico P (não refutada)."""
    import h44_h45 as h
    rows = h.h50()
    assert len(rows) == 1300
    assert all(r[5] < 1e-9 for r in rows)


def test_h51_bound_B_non_clifford():
    """H51 (§7.56): F_e(Petz) <= B(V) em Clifford, Clifford dopado e Haar (não refutada)."""
    import h44_h45 as h
    rows = h.h51()
    assert len(rows) == 96
    assert all(r[4] - r[5] < 1e-9 for r in rows)
    haar = [r for r in rows if r[0] == "haar"]
    assert all(r[5] - r[4] > 1e-3 for r in haar)


def test_h64_formula_abelian_S():
    """H64 (§7.64): F_e(σ) = Σ_χ (Tr[σ_χ^{-1/2} Π_χ σ^{3/2} Π_χ])² para S abeliano (|S|>1): 17 casos, erro < 1e-8."""
    import h44_h45 as h
    rows = h.h64()
    ab = [r for r in rows if r[4]]
    assert len(rows) == 25 and len(ab) == 17
    assert all(r[5] == r[3] for r in ab)
    assert max(r[6] for r in ab) < 1e-8
