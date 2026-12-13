"""Hayden–Preskill com circuitos Clifford no nível do tableau simplético (hipóteses H9, H10).

Camada: MODELO numérico exato para estabilizadores (docs/MATEMATICA.md §7.24).

Fato usado (derivado em §7.24, não provado em Lean): no código V|m> = (U ⊗ 1_{R_e})(|m> ⊗ |Φ>_{B R_e})
com U Clifford, o ambiente E = Z (qubits de saída além dos d primeiros, que formam D) aprende algo sobre o
diário **se e somente se** existe um Pauli lógico não trivial P ⊗ 1_B (P ∈ grupo de Pauli dos k qubits do
diário) cuja imagem U (P ⊗ 1_B) U† tem suporte só em Z. Então ε₁ ∈ {0, 1} e a checagem é um problema de
álgebra linear sobre F₂: basta rastrear as 2k imagens dos geradores lógicos (vetores (x, z) ∈ F₂^{2n}), sem
simular o estado nem a unitária. Custo O(profundidade · k) por circuito, escala a n ≈ 100.

Convenção de qubits (idêntica a `hayden_preskill.clifford_unitary`): qubit 0 = bit mais significativo;
diário = qubits 0..k−1 da entrada; D = qubits 0..d−1 da saída; Z = qubits d..n−1 da saída.
"""
from __future__ import annotations

import numpy as np


def _step_gate(x: np.ndarray, z: np.ndarray, g: int, a: int, b: int) -> None:
    """Aplica UMA porta ao(s) vetor(es) de Pauli (x, z) (eixo final = qubits), in place.
    g=0: H(a); g=1: S(a); g=2: CNOT(a → b). Sinais ignorados (não afetam o suporte)."""
    if g == 0:
        x[..., a], z[..., a] = z[..., a].copy(), x[..., a].copy()
    elif g == 1:
        z[..., a] ^= x[..., a]
    else:
        x[..., b] ^= x[..., a]
        z[..., a] ^= z[..., b]


def logical_generators(n: int, k: int) -> tuple[np.ndarray, np.ndarray]:
    """(x, z) de forma (2k, n): imagens iniciais de X_0..X_{k−1}, Z_0..Z_{k−1}."""
    x = np.zeros((2 * k, n), dtype=bool)
    z = np.zeros((2 * k, n), dtype=bool)
    for j in range(k):
        x[j, j] = True
        z[k + j, j] = True
    return x, z


def clifford_images(n: int, k: int, rng: np.random.Generator, depth: int):
    """Imagens dos geradores lógicos sob U = g_T ⋯ g_1, com as **mesmas** sorteios de RNG que
    `hayden_preskill.clifford_unitary(n, rng, depth)` (permite checagem cruzada contra a unitária)."""
    x, z = logical_generators(n, k)
    for _ in range(depth):
        g = int(rng.integers(3 if n > 1 else 2))
        if g == 2:
            c, t = rng.choice(n, size=2, replace=False)
            _step_gate(x, z, 2, int(c), int(t))
        else:
            q = int(rng.integers(n))
            _step_gate(x, z, g, q, q)
    return x, z


def leaks(x: np.ndarray, z: np.ndarray, d: int) -> bool:
    """True ⇔ algum elemento não trivial do subgrupo gerado pelas imagens tem suporte só em Z
    (qubits ≥ d), isto é, E aprende algo (ε₁ = 1). Percorre os 4^k − 1 produtos não vazios."""
    m = x.shape[0]
    for mask in range(1, 2**m):
        idx = [i for i in range(m) if (mask >> i) & 1]
        xs = np.logical_xor.reduce(x[idx], axis=0)
        zs = np.logical_xor.reduce(z[idx], axis=0)
        if not (xs[:d].any() or zs[:d].any()):
            return True
    return False


def leak_curve(n_b: int, k: int, d: int, checkpoints, S: int, seed: int):
    """P(vazamento) vs profundidade para circuitos Clifford aleatórios (H, S, CNOT uniformes, como em
    `clifford_unitary`) com n = k + n_b qubits. `checkpoints`: profundidades crescentes.
    Devolve {profundidade: (p̂, erro-padrão binomial, S)}. Vetorizado em S circuitos independentes."""
    n = k + n_b
    rng = np.random.default_rng(seed)
    x = np.zeros((S, 2 * k, n), dtype=bool)
    z = np.zeros_like(x)
    for j in range(k):
        x[:, j, j] = True
        z[:, k + j, j] = True
    rows = np.arange(S)
    out = {}
    done = 0
    m = 2 * k
    masks = [[i for i in range(m) if (mk >> i) & 1] for mk in range(1, 2**m)]
    for cp in checkpoints:
        for _ in range(cp - done):
            g = rng.integers(3 if n > 1 else 2, size=S)
            a = rng.integers(n, size=S)
            b = (a + rng.integers(1, n, size=S)) % n if n > 1 else a   # b ≠ a uniforme
            h = g == 0
            if h.any():
                r = rows[h]; q = a[h]
                xs, zs = x[r, :, q].copy(), z[r, :, q].copy()
                x[r, :, q], z[r, :, q] = zs, xs
            s = g == 1
            if s.any():
                r = rows[s]; q = a[s]
                z[r, :, q] ^= x[r, :, q]
            c = g == 2
            if c.any():
                r = rows[c]; qa = a[c]; qb = b[c]
                x[r, :, qb] ^= x[r, :, qa]
                z[r, :, qa] ^= z[r, :, qb]
        done = cp
        bad = np.zeros(S, dtype=bool)
        for idx in masks:
            xs = np.logical_xor.reduce(x[:, idx, :], axis=1)
            zs = np.logical_xor.reduce(z[:, idx, :], axis=1)
            bad |= ~(xs[:, :d].any(axis=1) | zs[:, :d].any(axis=1))
        p = float(bad.mean())
        out[cp] = (p, float(np.sqrt(p * (1 - p) / S)), S)
    return out


def uniform_leak_prob_exact(n: int, d: int) -> float:
    """Contagem **exata** de P(vazamento) para k = 1 e U Clifford **uniforme** em n qubits.
    O grupo simplético age transitivamente nos pares (a, b) com ω(a, b) = 1, logo (U X_0 U†, U Z_0 U†)
    é um par simplético uniforme; vazamento ⇔ a ∈ W ou b ∈ W ou a+b ∈ W, W = {Pauli com D = 1}.
    Enumeração em F₂^{2n} (n ≤ 6)."""
    N4 = 4**n
    v = np.arange(N4, dtype=np.int64)
    xv, zv = v >> n, v & ((1 << n) - 1)
    inW = ((xv >> (n - d)) == 0) & ((zv >> (n - d)) == 0)
    total = 0
    bad = 0
    for a in range(1, N4):
        xa, za = a >> n, a & ((1 << n) - 1)
        omega = np.bitwise_count((xa & zv) ^ (za & xv)).astype(np.int64) & 1
        ok = omega == 1
        total += int(ok.sum())
        f = inW[a] | inW | inW[a ^ v]
        bad += int((f & ok).sum())
    return bad / total


def union_bound(k: int, n: int, d: int) -> float:
    """Cota da união (4^k − 1)(4^{n−d} − 1)/(4^n − 1) ≈ (4^k − 1) 4^{−d}: cada elemento lógico
    não trivial é uniforme nos 4^n − 1 Paulis não triviais (vale para U uniforme)."""
    return (4**k - 1) * (4 ** (n - d) - 1) / (4**n - 1)


def leak_dim(x: np.ndarray, z: np.ndarray, d: int) -> int:
    """dim_F2 do subgrupo de Paulis lógicos cuja imagem tem suporte só em Z (qubits ≥ d):
    0 = cego, 1 = um observável lógico vaza, 2 = (k=1) os três vazam. |subgrupo ∖ 1| = 2^dim − 1."""
    m = x.shape[0]
    cnt = 0
    for mask in range(1, 2**m):
        idx = [i for i in range(m) if (mask >> i) & 1]
        xs = np.logical_xor.reduce(x[idx], axis=0)
        zs = np.logical_xor.reduce(z[idx], axis=0)
        cnt += int(not (xs[:d].any() or zs[:d].any()))
    return int(np.log2(cnt + 1))


def uniform_leak_dim_probs_exact(n: int, d: int) -> tuple[float, float, float]:
    """(P(dim=0), P(dim=1), P(dim=2)) exatos para k=1 e U Clifford uniforme (mesma enumeração de
    `uniform_leak_prob_exact`). m = nº de {a, b, a+b} em W só pode ser 0, 1 ou 3."""
    N4 = 4**n
    v = np.arange(N4, dtype=np.int64)
    xv, zv = v >> n, v & ((1 << n) - 1)
    inW = ((xv >> (n - d)) == 0) & ((zv >> (n - d)) == 0)
    cnt = {0: 0, 1: 0, 3: 0}
    for a in range(1, N4):
        xa, za = a >> n, a & ((1 << n) - 1)
        ok = (np.bitwise_count((xa & zv) ^ (za & xv)).astype(np.int64) & 1) == 1
        m = inW[a].astype(np.int64) + inW.astype(np.int64) + inW[a ^ v].astype(np.int64)
        for key in (0, 1, 3):
            cnt[key] += int(((m == key) & ok).sum())
    tot = sum(cnt.values())
    return cnt[0] / tot, cnt[1] / tot, cnt[3] / tot


def leak_group_size(x: np.ndarray, z: np.ndarray, d: int) -> int:
    """|S| = tamanho (módulo fase) do subgrupo S de Paulis lógicos com imagem só em Z; potência de 2,
    1 = cego. Generaliza `leak_dim` (|S| = 2^dim). Funciona para qualquer k."""
    m = x.shape[0]
    cnt = 0
    for mask in range(1, 2**m):
        idx = [i for i in range(m) if (mask >> i) & 1]
        xs = np.logical_xor.reduce(x[idx], axis=0)
        zs = np.logical_xor.reduce(z[idx], axis=0)
        cnt += int(not (xs[:d].any() or zs[:d].any()))
    return cnt + 1


def leak_size_probs(n_b: int, k: int, d: int, T: int, S: int, seed: int) -> dict[int, tuple[float, float]]:
    """{|S|: (p̂, erro-padrão)} após T portas Clifford aleatórias (todos-com-todos), S circuitos
    independentes, n = k + n_b qubits (vetorizado como `leak_curve`)."""
    n = k + n_b
    rng = np.random.default_rng(seed)
    x = np.zeros((S, 2 * k, n), dtype=bool)
    z = np.zeros_like(x)
    for j in range(k):
        x[:, j, j] = True
        z[:, k + j, j] = True
    rows = np.arange(S)
    for _ in range(T):
        g = rng.integers(3, size=S)
        a = rng.integers(n, size=S)
        b = (a + rng.integers(1, n, size=S)) % n
        h = g == 0
        if h.any():
            r = rows[h]; q = a[h]
            xs, zs = x[r, :, q].copy(), z[r, :, q].copy()
            x[r, :, q], z[r, :, q] = zs, xs
        s_ = g == 1
        if s_.any():
            r = rows[s_]; q = a[s_]
            z[r, :, q] ^= x[r, :, q]
        c = g == 2
        if c.any():
            r = rows[c]; qa = a[c]; qb = b[c]
            x[r, :, qb] ^= x[r, :, qa]
            z[r, :, qa] ^= z[r, :, qb]
    m = 2 * k
    cnt = np.zeros(S, dtype=np.int64)
    for mk in range(1, 2**m):
        idx = [i for i in range(m) if (mk >> i) & 1]
        xs = np.logical_xor.reduce(x[:, idx, :], axis=1)
        zs = np.logical_xor.reduce(z[:, idx, :], axis=1)
        cnt += ~(xs[:, :d].any(axis=1) | zs[:, :d].any(axis=1))
    sizes = cnt + 1
    out = {}
    for sz in np.unique(sizes):
        p = float(np.mean(sizes == sz))
        out[int(sz)] = (p, float(np.sqrt(p * (1 - p) / S)))
    return out


def leaked_logical_paulis(x: np.ndarray, z: np.ndarray, d: int, k: int) -> list[tuple[tuple[int, ...], tuple[int, ...]]]:
    """Lista dos Paulis lógicos (módulo fase) cuja imagem tem suporte só em Z, como pares de vetores
    F₂ (xs, zs) de comprimento k: os geradores 0..k−1 são X_j, k..2k−1 são Z_j; um produto de geradores
    (máscara m) vira (xs_j = m_j, zs_j = m_{k+j}). Inclui a identidade (0,0)."""
    m = x.shape[0]
    out = [((0,) * k, (0,) * k)]
    for mask in range(1, 2**m):
        idx = [i for i in range(m) if (mask >> i) & 1]
        xs = np.logical_xor.reduce(x[idx], axis=0)
        zs = np.logical_xor.reduce(z[idx], axis=0)
        if not (xs[:d].any() or zs[:d].any()):
            out.append((tuple((mask >> j) & 1 for j in range(k)), tuple((mask >> (k + j)) & 1 for j in range(k))))
    return out


def symplectic(a: tuple, b: tuple) -> int:
    """⟨a, b⟩ = x_a·z_b + z_a·x_b (mod 2) para a = (xs, zs), b = (xs, zs)."""
    return (sum(p * q for p, q in zip(a[0], b[1])) + sum(p * q for p, q in zip(a[1], b[0]))) % 2


def commutant_paulis(S: list, k: int) -> list:
    """S^⊥ = {P : ⟨P, s⟩ = 0 ∀ s ∈ S} (enumeração em F₂^{2k})."""
    import itertools
    allv = [((tuple(v[:k])), tuple(v[k:])) for v in itertools.product((0, 1), repeat=2 * k)]
    return [p for p in allv if all(symplectic(p, s) == 0 for s in S)]
