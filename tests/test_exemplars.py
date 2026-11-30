"""Sanidade das fórmulas semiclássicas contra valores de referência conhecidos."""
import math
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "experiments" / "semiclassical"))
import exemplars as ex  # noqa: E402


def test_hawking_temperature_solar_mass():
    # Valor de referência: T_H(1 M_sun) ≈ 6.17e-8 K
    assert math.isclose(ex.hawking_T(ex.M_sun), 6.17e-8, rel_tol=1e-2)


def test_temperature_scales_as_inverse_mass():
    assert math.isclose(ex.hawking_T(2 * ex.M_sun) * 2, ex.hawking_T(ex.M_sun), rel_tol=1e-12)


def test_entropy_scales_as_mass_squared():
    assert math.isclose(ex.entropy_bits(2 * ex.M_sun), 4 * ex.entropy_bits(ex.M_sun), rel_tol=1e-12)


def test_cmb_crossover_is_consistent():
    assert math.isclose(ex.hawking_T(ex.mass_at_T(ex.T_CMB)), ex.T_CMB, rel_tol=1e-12)
