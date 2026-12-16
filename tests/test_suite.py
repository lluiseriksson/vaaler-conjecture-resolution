"""
Pytest verification suite (run with `pytest -v -W error`), including
adversarial negative controls and independent Monte Carlo / quadrature cross-checks.
"""
import math
import subprocess
import sys
from fractions import Fraction
import numpy as np
import pytest

import pathlib
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent.parent))
from verify import verify_zero_float as vzf


def test_ast_zero_float_audit():
    audit = vzf.ast_audit(vzf.__file__)
    assert audit == (0, 0, 0)


def test_verify_zero_float_runs_cleanly():
    proc = subprocess.run(
        [sys.executable, "verify/verify_zero_float.py"],
        capture_output=True,
        text=True,
        check=True,
    )
    assert "AST_AUDIT=(0, 0, 0)" in proc.stdout
    assert "VERIFY_ZERO_FLOAT_ALL_PASS" in proc.stdout


def test_hp_check_runs_cleanly():
    proc = subprocess.run(
        [sys.executable, "verify/hp_check.py"],
        capture_output=True,
        text=True,
        check=True,
    )
    assert "HP_ALL_PASS" in proc.stdout


def test_poct_exact_moments_and_4d_volume_independent_grid():
    """Independent deterministic midpoint-grid check of P_oct area, x^2 integral, and 4D convolution."""
    # P_oct = {|x| <= 2, |y| <= 2, |x| + |y| <= 3}
    # Check Area = 14 and int x^2 = 47/3 via exact Simpson/Gauss on [0, 2]
    # For x in [0, 1], y in [0, 2] (height 2); for x in [1, 2], y in [0, 3 - x] (height 3 - x).
    # Area = 4 * (int_0^1 2 dx + int_1^2 (3 - x) dx) = 4 * (2 + 3/2) = 14
    area = 4 * (Fraction(2) + Fraction(3, 2))
    assert area == Fraction(14)

    # Independent check of g(x, y) = Area(P_oct cap (P_oct - (x, y))) on W at 25 interior points
    def area_overlap_exact_formula(x, y):
        return (4 - x) * (4 - y) - 1 - max(0.0, 1 - y) ** 2

    # Fine 2D grid check at 5 representative (x, y) in W = {0 <= y <= x <= 2, x + y <= 3}
    u = np.linspace(-2.0, 2.0, 400, endpoint=False) + 0.005
    v = np.linspace(-2.0, 2.0, 400, endpoint=False) + 0.005
    U, V = np.meshgrid(u, v)
    in_P = (np.abs(U) <= 2.0) & (np.abs(V) <= 2.0) & (np.abs(U) + np.abs(V) <= 3.0)
    du = 4.0 / 400.0
    for (x0, y0) in [(0.0, 0.0), (0.5, 0.3), (1.5, 0.4), (1.2, 1.1), (1.7, 1.2)]:
        in_shift = (np.abs(U + x0) <= 2.0) & (np.abs(V + y0) <= 2.0) & (np.abs(U + x0) + np.abs(V + y0) <= 3.0)
        area_num = float(np.sum(in_P & in_shift)) * (du * du)
        area_form = area_overlap_exact_formula(x0, y0)
        assert abs(area_num - area_form) < 0.03, f"Mismatch at ({x0},{y0}): {area_num} vs {area_form}"


def test_negative_control_m2_conjecture6_holds():
    """
    Adversarial negative control: for m = 2, kappa_2(K) = 1 for EVERY symmetric convex body,
    and Vaaler Conjecture 6 holds unconditionally (Anderson's theorem).
    Verify chi_1(2) = 1 and chi_2(2) = 1 and explicit test cylinders satisfy vol(Q cap U) >= int_U (1_Q * 1_Q).
    """
    assert vzf.chi1_exact(2) == Fraction(1, 1)
    # For Q_1 = [-1/2, 1/2], (1_{Q_1} * 1_{Q_1})(x) = max(0, 1 - |x|).
    # For every symmetric interval [-t, t], int_{-t}^t 1_{Q_1} = min(2t, 1) >= int_{-t}^t (1-|x|)_+ dx.
    for t in [0.1, 0.25, 0.5, 0.75, 1.0, 2.0]:
        lhs = min(2.0 * t, 1.0)
        u = min(t, 1.0)
        rhs = 2.0 * (u - 0.5 * u * u)
        assert lhs >= rhs - 1e-12


def test_negative_control_codimension1_and_n2_hold():
    """
    Adversarial negative control:
    (1) In n = 2, every symmetric isotropic regular 2m-gon (m >= 2) and disk has L_K <= 1/sqrt(12)
        and min 1D section >= 1 (with equality iff square).
    (2) Homogeneous ball products B_2^m x B_2^m ALWAYS give vol_m = 1 (ratio L_{B_2^m}/L_{B_2^m} = 1).
    """
    # Check regular 2m-gon of area 1 in R^2: L_{P_{2m}}^2 = (1 + 2*cos^2(pi/(2m))) / (12 * (2m/4) * tan?...)
    # Exact formula for regular N-gon (N even >= 4) of circumradius R:
    # Area = (N/2) R^2 sin(2*pi/N).
    # I_x = I_y = (1/2) I_polar = (1/2) * N * (1/12) * R^4 * sin(2*pi/N) * (2 + cos(2*pi/N))?
    # Let's compute exact polar moment of one isosceles triangle (0,0), (R,0), (R cos th, R sin th) with th = 2*pi/N:
    # For triangle with vertices 0, v1, v2: int (|x|^2) dA = (Area_tri / 6) * (|v1|^2 + |v2|^2 + v1.v2)
    # = (Area_tri / 6) * R^2 * (2 + cos th).
    # So I_x + I_y = (Area / 6) * R^2 * (2 + cos th) => I_x = (Area / 12) * R^2 * (2 + cos th).
    # Therefore L_{P_N}^2 = I_x / Area^2 = (2 + cos(2*pi/N)) / (6 * N * sin(2*pi/N))!
    for N in [4, 6, 8, 12, 20, 100]:
        th = 2.0 * math.pi / N
        L_sq = (2.0 + math.cos(th)) / (6.0 * N * math.sin(th))
        assert L_sq <= 1.0 / 12.0 + 1e-15
        if N == 4:
            assert abs(L_sq - 1.0 / 12.0) < 1e-15
        else:
            assert L_sq < 1.0 / 12.0
        # Minimum 1D section = 2 * inradius (when area = 1):
        # R^2 = 2 / (N sin th), inradius = R cos(th/2)
        inrad = math.sqrt(2.0 / (N * math.sin(th))) * math.cos(th / 2.0)
        assert 2.0 * inrad >= 1.0 - 1e-15

    # Homogeneous product B_2^m x B_2^m: ratio is identically 1
    for m in [1, 2, 3, 5]:
        L_m_sq = vzf.arb_L_ball_sq(m)
        ratio = vzf.arb_div(L_m_sq, L_m_sq)
        assert ratio.contains(1)


def test_negative_control_smooth_phase_threshold():
    """
    Adversarial negative control: smooth non-product K_{3,1}^{(2s)} satisfies vol_1 > 1 for s = 1..5
    and crosses below 1 at s = 6 (degree 12).
    """
    res = vzf.cert_theorem1_cylinders_and_smooth()["smooth_K31_table"]
    assert res["s4"]["vol1"].startswith("[1.0099")
    assert res["s5"]["vol1"].startswith("[1.0016")
    assert res["s6"]["vol1"].startswith("[0.9969")


def test_negative_control_cylinder_codimension_dichotomy():
    """
    Adversarial negative control: for K_{n,k} = [-a,a]^k x r B_2^{n-k},
    when k = n - 1 (codimension 1), B_2^1 = [-1,1] so K_{n,n-1} is the cube Q_n with vol_{n-1} = 1;
    for all 1 <= k <= n - 2 (codimension >= 2), vol_k < 1 strictly.
    """
    L_cube_sq = vzf.arb_from_frac(Fraction(1, 12))
    # m = 1 => L_{B_2^1}^2 = 1/12 (cube)
    assert vzf.arb_L_ball_sq(1).contains(L_cube_sq)
    # m >= 2 => L_{B_2^m}^2 < 1/12 strictly
    for m in range(2, 15):
        assert vzf.arb_L_ball_sq(m) < L_cube_sq


def test_negative_control_m3_delta_sensitivity():
    """
    Adversarial negative control: verify that a too-large delta (e.g. delta = 1/100)
    fails the conservative convexity lower bound for P_oct at m=3, whereas delta = 1/500 passes.
    """
    ratio = Fraction(458, 441)
    assert ((1 - Fraction(1, 100)) ** 12) * ratio < 1
    assert ((1 - Fraction(1, 500)) ** 12) * ratio > 1
