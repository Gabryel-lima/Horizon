"""Ordens de grandeza semiclássicas para buracos negros de Schwarzschild.

Camada: MODELO (não é teorema, não é dado observacional).

Aproximações (todas explícitas):
  - Schwarzschild (sem spin, sem carga), espaço-tempo assintoticamente plano.
  - Luminosidade de corpo negro geométrico com área do horizonte e T_H,
    um único canal sem massa. Ignora fatores de corpo cinza e o número de
    espécies emitidas, que alteram L e t_evap por fatores O(1)-O(10).
  - t_evap integra dM/dt = -L/c^2 com essa mesma L: só ordem de grandeza.
  - Massas dos exemplares: valores centrais publicados, sem barras de erro.
"""
import math

hbar = 1.054571817e-34   # J s
c = 2.99792458e8         # m/s
G = 6.67430e-11          # m^3 kg^-1 s^-2
kB = 1.380649e-23        # J/K
sigma_SB = 5.670374419e-8
M_sun = 1.98847e30       # kg
yr = 3.15576e7           # s
T_CMB = 2.7255           # K

def hawking_T(M):            return hbar * c**3 / (8 * math.pi * G * M * kB)
def horizon_area(M):         return 16 * math.pi * G**2 * M**2 / c**4
def entropy_bits(M):         return 4 * math.pi * G * M**2 / (hbar * c) / math.log(2)
def luminosity_bb(M):        return sigma_SB * horizon_area(M) * hawking_T(M)**4
def t_evap(M):               return 5120 * math.pi * G**2 * M**3 / (hbar * c**4)
def mass_at_T(T):            return hbar * c**3 / (8 * math.pi * G * kB * T)

EXEMPLARS = [
    ("Sgr A* (centro da Via Lactea)", 4.3e6 * M_sun),
    ("M87* (EHT)",                   6.5e9 * M_sun),
    ("Cygnus X-1",                   21.2 * M_sun),
    ("Remanescente GW150914",        62.0 * M_sun),
    ("1 massa solar",                1.0 * M_sun),
    ("BH primordial ~5e11 kg",       5.0e11),
]

if __name__ == "__main__":
    print(f"{'objeto':32s} {'M [kg]':>9s} {'T_H [K]':>9s} {'T_H/T_CMB':>10s} "
          f"{'L [W]':>9s} {'t_evap [anos]':>13s} {'S_BH [bits]':>11s}")
    for name, M in EXEMPLARS:
        T = hawking_T(M)
        print(f"{name:32s} {M:9.2e} {T:9.2e} {T/T_CMB:10.2e} "
              f"{luminosity_bb(M):9.2e} {t_evap(M)/yr:13.2e} {entropy_bits(M):11.2e}")
    Mc = mass_at_T(T_CMB)
    print(f"\nMassa com T_H = T_CMB: {Mc:.2e} kg ({Mc/M_sun:.2e} M_sun). "
          "Acima disso o buraco negro hoje absorve mais do que emite.")
    print(f"Escala: 1 M_sun -> {entropy_bits(M_sun):.1e} bits; um modelo de brinquedo "
          "simulável tem ~20-40 qubits.")
