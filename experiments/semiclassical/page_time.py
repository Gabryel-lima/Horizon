"""Tempo de Page e trajetória M(t) para buracos negros de Schwarzschild.

Camada: MODELO (PLANO_DE_PESQUISA.md, seções 11 e 13.2; marco M7).

Hipóteses (todas explícitas):
  H1. Evaporação lenta: dM/dt = -κ / M^2  (lei de Stefan-Boltzmann com T_H ∝ 1/M
      e área ∝ M^2). Logo M(t) = M0 (1 - t/t_evap)^(1/3), com t_evap ∝ M0^3.
      O fator κ (espécies emitidas, fatores de corpo cinza) NÃO afeta a forma
      de M(t)/M0 em função de t/t_evap, só a escala t_evap.
  H2. A radiação emitida carrega entropia ΔS_rad = η · ΔS_BH. Para radiação de
      corpo negro em 3D, η = 4/3 (S = 4E/3T); o valor realista, com fatores de
      corpo cinza e espécies, é maior que 4/3 e depende do conteúdo de partículas.
      η é PARÂMETRO, não resultado: varremos sua sensibilidade.
  H3. Tempo de Page: instante em que a entropia grossa da radiação iguala a do
      buraco negro, S_rad(t) = S_BH(t). (Depois disso, num modelo unitário e
      embaralhador, a entropia fina da radiação passa a decrescer.)

Resultado (derivado abaixo, não assumido):
    S_BH(t_P)/S_BH(0) = η/(1+η)     ⇒   M_P/M0 = sqrt(η/(1+η))
    τ_P = t_P/t_evap = 1 - (η/(1+η))^(3/2)
Ambos independem de M0: a curva em função da fração evaporada é universal
dentro de H1-H3. Só a conversão para anos depende do objeto.

NÃO é: observação, nem previsão do interior. É uma previsão condicional a H1-H3
e à unitariedade da evaporação.
"""
from __future__ import annotations

import math

import exemplars as ex

ETA_BLACKBODY = 4.0 / 3.0
AGE_UNIVERSE_YR = 1.38e10


def page_mass_fraction(eta: float) -> float:
    """M_P/M0 tal que S_rad = S_BH, com ΔS_rad = η ΔS_BH e S_BH ∝ M^2."""
    return math.sqrt(eta / (1.0 + eta))


def page_time_fraction(eta: float) -> float:
    """τ_P = t_P/t_evap, usando M(t)^3 = M0^3 (1 - t/t_evap)."""
    return 1.0 - page_mass_fraction(eta) ** 3


def mass_fraction(tau: float) -> float:
    """M(t)/M0 em função de τ = t/t_evap."""
    return (1.0 - tau) ** (1.0 / 3.0)


def evaporated_entropy_fraction(tau: float) -> float:
    """f = 1 - S_BH(t)/S_BH(0) = 1 - (M/M0)^2."""
    return 1.0 - mass_fraction(tau) ** 2


def toy_page_time_qubits(n_bh0: int, eta: float) -> float:
    """Mapeia ao modelo de brinquedo: B tem n_bh0 qubits, a radiação ganha η por qubit perdido.
    Retorna quantos qubits do BH foram perdidos no tempo de Page (S_rad = S_BH).
    n_bh0 - x = η x  ⇒  x = n_bh0 / (1 + η)."""
    return n_bh0 / (1.0 + eta)


def report(eta: float = ETA_BLACKBODY) -> list[dict]:
    rows = []
    for name, M in ex.EXEMPLARS:
        t_ev = ex.t_evap(M) / ex.yr
        t_p = page_time_fraction(eta) * t_ev
        rows.append(
            dict(
                name=name,
                M_kg=M,
                t_evap_yr=t_ev,
                t_page_yr=t_p,
                t_page_over_age=t_p / AGE_UNIVERSE_YR,
                M_page_kg=page_mass_fraction(eta) * M,
                S_bits=ex.entropy_bits(M),
            )
        )
    return rows


if __name__ == "__main__":
    print("Sensibilidade a η (S_rad = η ΔS_BH); universal, independe de M0:")
    print(f"{'η':>6} {'M_P/M0':>8} {'t_P/t_evap':>11} {'f=1-S/S0':>9}")
    for eta in (1.0, 4 / 3, 1.5, 2.0, 3.0):
        tau = page_time_fraction(eta)
        print(f"{eta:6.3f} {page_mass_fraction(eta):8.4f} {tau:11.4f} {evaporated_entropy_fraction(tau):9.4f}")

    print(f"\nη = 4/3 (corpo negro 3D). Idade do universo = {AGE_UNIVERSE_YR:.2e} anos.")
    print(f"{'objeto':32s} {'t_evap [anos]':>13s} {'t_Page [anos]':>13s} {'t_P/idade':>10s}")
    for r in report():
        print(f"{r['name']:32s} {r['t_evap_yr']:13.2e} {r['t_page_yr']:13.2e} {r['t_page_over_age']:10.1e}")
    print("\nBrinquedo: com n_B0 = 12 qubits, tempo de Page em qubits perdidos pelo BH =",
          f"{toy_page_time_qubits(12, ETA_BLACKBODY):.2f} (η=4/3), "
          f"{toy_page_time_qubits(12, 1.0):.2f} (η=1, caso do modelo de Haar).")
