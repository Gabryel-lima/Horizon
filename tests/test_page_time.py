"""Testes do tempo de Page semiclássico (experiments/semiclassical/page_time.py)."""
import math
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "experiments" / "semiclassical"))
import exemplars as ex  # noqa: E402
import page_time as pt  # noqa: E402


def test_eta_one_gives_half_entropy():
    # η = 1: S_rad = ΔS_BH, logo o cruzamento ocorre em S_BH = S0/2
    tau = pt.page_time_fraction(1.0)
    assert math.isclose(pt.evaporated_entropy_fraction(tau), 0.5, rel_tol=1e-12)


def test_crossing_condition_holds():
    for eta in (1.0, 4 / 3, 2.0):
        tau = pt.page_time_fraction(eta)
        s_bh = pt.mass_fraction(tau) ** 2           # S_BH/S0
        s_rad = eta * (1.0 - s_bh)                  # S_rad/S0
        assert math.isclose(s_bh, s_rad, rel_tol=1e-12)


def test_mass_law_endpoints():
    assert pt.mass_fraction(0.0) == 1.0
    assert pt.mass_fraction(1.0) == 0.0


def test_page_time_decreases_with_eta():
    assert pt.page_time_fraction(2.0) < pt.page_time_fraction(1.0)


def test_page_fraction_is_mass_independent():
    # τ_P e M_P/M0 só dependem de η; t_P escala como M^3
    a, b = ex.M_sun, 10 * ex.M_sun
    ra = pt.report()
    t_a = pt.page_time_fraction(pt.ETA_BLACKBODY) * ex.t_evap(a)
    t_b = pt.page_time_fraction(pt.ETA_BLACKBODY) * ex.t_evap(b)
    assert math.isclose(t_b / t_a, 1000.0, rel_tol=1e-12)
    assert len(ra) == len(ex.EXEMPLARS)


def test_toy_mapping_eta_one_is_half():
    assert pt.toy_page_time_qubits(12, 1.0) == 6.0
