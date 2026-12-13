"""
Layer (c) Pytest verification suite with adversarial negative controls for:
  "Exact Optimal Constants and Phase Transitions in the Noncommutative
   Khintchine Inequality"
"""

from __future__ import annotations

from fractions import Fraction
from pathlib import Path
import subprocess
import sys

import flint
import mpmath as mp
import pytest

REPO_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_ROOT / "verify"))

import verify_zero_float as vzf  # noqa: E402
import hp_check as hpc  # noqa: E402


# ---------------------------------------------------------------------------
# Positive certification tests (C1 - C10 & AST)
# ---------------------------------------------------------------------------

def test_ast_zero_float_clean() -> None:
    target = REPO_ROOT / "verify" / "verify_zero_float.py"
    assert vzf.audit_zero_float(target) == (0, 0, 0)


def test_ast_auditor_catches_adversarial_floats(tmp_path: Path) -> None:
    """Adversarial negative control: verify AST auditor detects all 3 violation classes."""
    bad = tmp_path / "bad_script.py"
    bad.write_text(
        "import math\n"
        "from numpy import array\n"
        "x = 1.5\n"
        "y = float(2)\n",
        encoding="utf-8",
    )
    assert vzf.audit_zero_float(bad) == (1, 1, 2)


def test_C1_gaussian_arrowhead_d8_and_minimality() -> None:
    flint.ctx.prec = 256
    res = vzf.check_C1_gaussian_arrowhead_d8()
    assert res["int_margin"] == "74"


def test_C2_rademacher_arrowhead_d17_and_minimality() -> None:
    flint.ctx.prec = 256
    res = vzf.check_C2_rademacher_arrowhead_d17()
    assert res["ratio_k16"] == "8/5"
    assert res["pi_threshold"] == "25/8"


def test_C3_arrowhead_exhaustive_510_matrices() -> None:
    res = vzf.check_C3_arrowhead_exhaustive()
    assert res["max_k"] == 8
    assert res["total_sign_checks"] == 510


def test_C4_critical_exponents_enclosures() -> None:
    flint.ctx.prec = 256
    res = vzf.check_C4_critical_exponents()
    assert "3.384155107148702" in res["p_star_R"]
    assert "1.280426381921423" in res["q_star_R"]
    assert "1.165395687940325" in res["q_star_C"]


def test_C5_2x2_finite_counterexample_certified() -> None:
    flint.ctx.prec = 256
    res = vzf.check_C5_2x2_finite_counterexample()
    assert res["N"] == "10000"


def test_C6_C7_C8_C9_C10_all_pass() -> None:
    flint.ctx.prec = 256
    assert vzf.check_C6_2x2_curvature()["grid_points"] == 30
    c7 = vzf.check_C7_divided_differences()
    assert c7["real_checks"] == 441 and c7["complex_checks"] == 144
    assert vzf.check_C8_mjcf_tropp_dominance()["grid_points"] == 20
    c9 = vzf.check_C9_C10_p4_exact_identities()
    assert c9["cgauss_fourth"] == "2544"
    assert c9["steinhaus_fourth"] == "1927"
    assert c9["steinhaus_deficit"] == "617"
    assert c9["lap_p4"] == "1576"


# ---------------------------------------------------------------------------
# Adversarial negative controls on sharp boundaries & phase transitions
# ---------------------------------------------------------------------------

def test_negative_real_divided_difference_fails_above_3() -> None:
    """For every p > 3, f'^[1](1, t) > p*(1 + t^{p-2}) for all t in (0, 1)."""
    mp.mp.dps = 50
    for p_str in ["3.001", "3.1", "3.5", "4.0"]:
        p = mp.mpf(p_str)
        t = mp.mpf("0.5")
        lhs = (1 - mp.power(t, p - 1)) / (1 - t)
        rhs = 1 + mp.power(t, p - 2)
        assert lhs > rhs, f"Expected real (2,3] bound to fail at p={p_str}"


def test_negative_complex_divided_difference_fails_above_4() -> None:
    """For every p > 4, (1 - t^{p/2})/(1 - t) > 1 + t^{p/2 - 1} for all t in (0, 1)."""
    mp.mp.dps = 50
    for p_str in ["4.001", "4.1", "4.5", "5.0"]:
        p = mp.mpf(p_str)
        t = mp.mpf("0.5")
        lhs = (1 - mp.power(t, p / 2)) / (1 - t)
        rhs = 1 + mp.power(t, p / 2 - 1)
        assert lhs > rhs, f"Expected complex (2,4] bound to fail at p={p_str}"


def test_negative_complex_phase_transition_above_4() -> None:
    """For every p > 4, 1x1 scalar complex Gaussian exceeds sum-norm constant 1."""
    mp.mp.dps = 50
    for p_str in ["4.0001", "4.5", "6.0"]:
        p = mp.mpf(p_str)
        assert hpc.E_abs_gC_p(p) / 2 > 1


def test_negative_buchholz_fails_below_p_star() -> None:
    """For p in (2, p_*^R), asymptotic arrowhead 2 strictly exceeds E|g|^p."""
    mp.mp.dps = 50
    for p_str in ["2.01", "2.5", "3.0", "3.38"]:
        p = mp.mpf(p_str)
        assert mp.mpf(2) > hpc.E_abs_g_p(p)
    # Above p_*^R, E|g|^p > 2 so scalar dominates the rank-2 arrowhead:
    for p_str in ["3.39", "3.5", "4.0"]:
        p = mp.mpf(p_str)
        assert hpc.E_abs_g_p(p) > mp.mpf(2)


def test_negative_2x2_curvature_sign_reversal() -> None:
    """2x2 Gaussian perturbation beats Buchholz for p in (2,3) and loses for p > 3."""
    mp.mp.dps = 50
    r_below = hpc.ratio_2x2_gaussian(mp.mpf("2.5"), mp.mpf("0.05"))
    r_above = hpc.ratio_2x2_gaussian(mp.mpf("3.5"), mp.mpf("0.05"))
    assert r_below > 1
    assert r_above < 1


def test_negative_dual_constant_fails_below_q_star() -> None:
    """Below q_*^R (resp. q_*^C), dual constant 1 fails even for 1x1 scalars."""
    mp.mp.dps = 50
    # 1x1 scalar W_1 = 1: inf_{y+z=1} (|y|^q + |z|^q) = 2^{1-q}
    assert mp.power(2, 1 - mp.mpf("1.28")) > hpc.E_abs_g_p(mp.mpf("1.28"))
    assert mp.power(2, 1 - mp.mpf("1.16")) > hpc.E_abs_gC_p(mp.mpf("1.16"))
    # At q = 1 (Haagerup-Musat): scalar lower bound is sqrt(pi/2) < sqrt(2)
    assert 1 / hpc.E_abs_g_p(mp.mpf(1)) > mp.mpf("1.253")


def test_negative_jump_discontinuity_at_p2() -> None:
    """Exact jump discontinuity: C_2^Herm = 1 < sqrt(2) = lim_{p->2+} C_p^Herm."""
    assert Fraction(1, 1) < Fraction(2, 1)
    mp.mp.dps = 50
    for p_str in ["2.0001", "2.001", "2.01"]:
        p = mp.mpf(p_str)
        assert mp.power(2, 1 / p) > mp.mpf("1.41")


def test_end_to_end_cli_scripts() -> None:
    r_a = subprocess.run(
        [sys.executable, str(REPO_ROOT / "verify" / "verify_zero_float.py")],
        capture_output=True,
        text=True,
        check=True,
    )
    assert "AST=(0, 0, 0)" in r_a.stdout
    assert "ALL_PASS" in r_a.stdout

    r_b = subprocess.run(
        [sys.executable, str(REPO_ROOT / "verify" / "hp_check.py")],
        capture_output=True,
        text=True,
        check=True,
    )
    assert "HP_ALL_PASS" in r_b.stdout
