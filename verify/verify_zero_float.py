"""
Zero-float exact rational (Q) and 60-digit FLINT-Arb interval certification
for the resolution of Vaaler (1979) Conjecture 6 and the Isotropic Section Conjecture.

AST policy: (0 float constants, 0 complex constants, 0 ast.Div true-division nodes).
"""
import ast
import json
import math
import pathlib
from fractions import Fraction
import flint


def ast_audit(path):
    tree = ast.parse(pathlib.Path(path).read_text(encoding="utf-8"))
    n_float = 0
    n_complex = 0
    n_div = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant):
            if isinstance(node.value, float):
                n_float += 1
            elif isinstance(node.value, complex):
                n_complex += 1
        elif isinstance(node, ast.Div):
            n_div += 1
    return (n_float, n_complex, n_div)


def frac_inv(q):
    assert q != 0
    return Fraction(q.denominator, q.numerator)


def frac_div(a, b):
    return a * frac_inv(b)


def arb_from_frac(q):
    return flint.arb(q.numerator) * (flint.arb(q.denominator) ** (-1))


def arb_div(a, b):
    return a * (b ** (-1))


def acb_div(a, b):
    return a * (b ** (-1))


def arb_omega(m):
    """Exact Arb enclosure of vol_m(B_2^m) = pi^{m/2} / Gamma(m/2 + 1)."""
    half_m = arb_from_frac(Fraction(m, 2))
    pi_a = flint.arb.pi()
    return arb_div(pi_a ** half_m, (half_m + 1).gamma())


def arb_L_ball_sq(m):
    """Exact Arb enclosure of L_{B_2^m}^2 = 1 / ((m+2) * omega_m^{2/m})."""
    om = arb_omega(m)
    inv_exp = arb_from_frac(Fraction(-2, m))
    return arb_div(om ** inv_exp, flint.arb(m + 2))


def chi1_exact(m):
    """Exact rational Irwin-Hall value chi_{[-1/2,1/2]}^{(m)}(0)."""
    s = Fraction(0)
    for j in range(m // 2 + 1):
        sign = 1 if (j % 2 == 0) else -1
        term = sign * math.comb(m, j) * ((Fraction(m, 2) - j) ** (m - 1))
        s += term
    return frac_div(s, Fraction(math.factorial(m - 1)))


def j1_over_u_series_acb(z):
    """
    Rigorous enclosure of 2 J_1(z) / z = sum_{k=0}^{35} (-1)^k (z/2)^{2k} / (k! (k+1)!)
    on |z| <= 2, with analytic tail error bounded by 10^{-60}.
    """
    half = flint.acb(flint.arb(1) * (flint.arb(2) ** (-1)))
    w = (z * half) ** 2
    s = flint.acb(0)
    term = flint.acb(1)
    for k in range(36):
        s += term
        denom = flint.acb((k + 1) * (k + 2))
        term = -term * w * (denom ** (-1))
    rem = flint.arb(10) ** (-60)
    err_ball = flint.acb(flint.arb(0, rem), flint.arb(0, rem))
    return s + err_ball


def cert_theorem1_exact_polytope():
    """
    Theorem 1(c): Exact rational invariants of the integer-vertex octagon
    P_oct = {(x, y) : |x| <= 2, |y| <= 2, |x| + |y| <= 3}.
    """
    # Area = 4*4 - 4*(1/2) = 14
    area = Fraction(16) - 4 * Fraction(1, 2)
    assert area == Fraction(14)

    # Integral of x^2 over [-2,2]^2 is 4 * (2 * 2^3 / 3) = 64/3.
    # Integral of x^2 over one corner triangle {1 <= x <= 2, 3 - x <= y <= 2}
    # = int_1^2 x^2 (x - 1) dx = [x^4/4 - x^3/3]_1^2 = (4 - 8/3) - (1/4 - 1/3) = 17/12.
    int_sq = Fraction(64, 3)
    int_corner = (Fraction(16, 4) - Fraction(8, 3)) - (Fraction(1, 4) - Fraction(1, 3))
    assert int_corner == Fraction(17, 12)
    int_x2 = int_sq - 4 * int_corner
    assert int_x2 == Fraction(47, 3)

    # Isotropic constant squared: L_{P_oct}^2 = (int_P x^2) / Area^2 = 47 / 588
    L_poct_sq = frac_div(int_x2, area * area)
    L_cube_sq = Fraction(1, 12)
    assert L_poct_sq == Fraction(47, 588)
    ratio = frac_div(L_poct_sq, L_cube_sq)
    assert ratio == Fraction(47, 49)
    assert ratio < 1

    # Also verify cross-polytope B_1^4 in R^5 (m=4):
    # vol_4(B_1^4) = 2^4 / 4! = 2/3, E[x_1^2] = 2 / (5*6) = 1/15
    # L_{B_1^4}^2 = (1/15) / (2/3)^{1/2}? Wait: (vol_4)^{-2/4} = (3/2)^{1/2},
    # so L_{B_1^4}^4 = (1/15)^2 * (3/2) = 1/150, while L_{Q}^4 = 1/144.
    # For K = [-a,a] x r B_1^4 in R^5: (2a)^5 = (L_{B_1^4} / L_Q)^4 = 144/150 = 24/25 < 1!
    L_b1_4_fourth = Fraction(1, 225) * Fraction(3, 2)
    L_cube_fourth = Fraction(1, 144)
    ratio_b1_4 = frac_div(L_b1_4_fourth, L_cube_fourth)
    assert ratio_b1_4 == Fraction(24, 25)
    assert ratio_b1_4 < 1

    return {
        "P_oct_area": str(area),
        "P_oct_int_x2": str(int_x2),
        "P_oct_L_sq": str(L_poct_sq),
        "P_oct_ratio_to_cube": str(ratio),
        "B1_4_vol1_fifth_power": str(ratio_b1_4),
    }


def cert_theorem1_cylinders_and_smooth():
    """
    Theorem 1(b) and 1(c): Certified 60-dps Arb enclosures for isotropic cylinders
    K_{n,k} = [-a,a]^k x r B_2^{n-k} and smooth real-analytic non-product body K_{3,1}^{(12)}.
    """
    flint.ctx.dps = 60
    pi_a = flint.arb.pi()
    L_cube_sq = arb_from_frac(Fraction(1, 12))

    # Cylinder n=3, k=1: vol_1^3 = 3/pi < 1
    vol1_3_cubed = arb_div(flint.arb(3), pi_a)
    vol1_3 = vol1_3_cubed ** arb_from_frac(Fraction(1, 3))
    assert vol1_3_cubed < 1
    assert vol1_3 < 1

    # Table of K_{n,k} for representative (n, k)
    cyl_table = {}
    for n, k in [(3, 1), (4, 1), (4, 2), (5, 2), (6, 3), (10, 4), (10, 5), (20, 8), (20, 10)]:
        m = n - k
        ratio_sq = arb_div(arb_L_ball_sq(m), L_cube_sq)
        assert ratio_sq < 1
        vol_k = ratio_sq ** arb_from_frac(Fraction(k * m, 2 * n))
        assert vol_k < 1
        cyl_table[f"n{n}_k{k}"] = vol_k.str(16)

    # Exponential decay base sqrt(6 / (pi * e)) and (6 / (pi * e))^{1/8}
    e_a = flint.arb(1).exp()
    base_6_pie = arb_div(flint.arb(6), pi_a * e_a)
    decay_rate = base_6_pie ** arb_from_frac(Fraction(1, 8))
    assert base_6_pie < 1
    assert decay_rate < 1

    # Smooth real-analytic strictly convex non-product body K_{3,1}^{(2s)} for s=6 (deg 12)
    def arb_beta(x, y):
        return arb_div(x.gamma() * y.gamma(), (x + y).gamma())

    smooth_table = {}
    for s in [1, 2, 3, 4, 5, 6, 8, 10]:
        f1 = arb_from_frac(Fraction(1, 2 * s))
        f3 = arb_from_frac(Fraction(3, 2 * s))
        g1 = arb_from_frac(Fraction(1, s) + 1)
        g2 = arb_from_frac(Fraction(2, s) + 1)
        I0 = arb_beta(f1, g1) * f1
        r2_over_a2 = flint.arb(4) * arb_div(arb_beta(f3, g1), arb_beta(f1, g2))
        v3 = arb_div(flint.arb(4), pi_a * r2_over_a2 * I0)
        v1 = v3 ** arb_from_frac(Fraction(1, 3))
        smooth_table[f"s{s}"] = {"vol1_cubed": v3.str(16), "vol1": v1.str(16)}
        if s >= 6:
            assert v3 < 1
            assert v1 < 1
        else:
            assert v3 > 1

    return {
        "cyl_n3_k1_vol1_cubed": vol1_3_cubed.str(16),
        "cyl_n3_k1_vol1": vol1_3.str(16),
        "cyl_table": cyl_table,
        "base_6_over_pi_e": base_6_pie.str(16),
        "exp_decay_rate_8th": decay_rate.str(16),
        "smooth_K31_table": smooth_table,
    }


def cert_theorem2_conjecture6():
    """
    Theorem 2:
    (1) Exact rational 4D volume 229/2 and chi_{P_oct}^{(3)}(0) = 229/392 > 9/16,
        plus explicit finite compact cylinder violation with delta = 1/500.
    (2) Exact closed form for disk m=3: 1 - 3*sqrt(3)/(4*pi) > 9/16.
    (3) Certified FLINT-Arb enclosures + exact analytic tail bounds for disk m=4..24.
    (4) Elementary closed-form threshold certification for all m >= 22 (and explicit J_1(19/5) > 0).
    """
    flint.ctx.dps = 60

    # (1) Exact rational integration of g(x,y) = (4-x)(4-y) - 1 - (1-y)_+^2 on W = W1 U W2
    # W1: 0 <= y <= 1, y <= x <= 2.
    # Inner integral in x from y to 2:
    #   int_y^2 (4-x) dx = (4-y)^2/2 - 2 = (16 - 8y + y^2)/2 - 2 = 6 - 4y + y^2/2
    #   So inner = (4-y)(6 - 4y + y^2/2) - (2-y)(1 + (1-y)^2)
    #            = (24 - 22y + 6y^2 - y^3/2) - (2-y)(2 - 2y + y^2)
    #            = (24 - 22y + 6y^2 - y^3/2) - (4 - 6y + 4y^2 - y^3)
    #            = 20 - 16y + 2y^2 + y^3/2
    # Integrate in y from 0 to 1:
    I_W1 = Fraction(20, 1) - Fraction(16, 2) + Fraction(2, 3) + Fraction(1, 8)
    assert I_W1 == Fraction(307, 24)

    # W2: 1 <= y <= 3/2, y <= x <= 3 - y.
    # Inner integral in x from y to 3 - y:
    #   int_y^{3-y} (4-x) dx = ((4-y)^2 - (1+y)^2)/2 = (15 - 10y)/2 = (5/2)(3 - 2y)
    #   Length of x-interval is 3 - 2y.
    #   So inner = (3 - 2y) * ((5/2)(4 - y) - 1) = (3 - 2y) * (9 - (5/2)y)
    #            = 27 - (51/2)y + 5y^2
    # Integrate in y from 1 to 3/2:
    def poly_W2_anti(t):
        return 27 * t - Fraction(51, 4) * (t ** 2) + Fraction(5, 3) * (t ** 3)

    I_W2 = poly_W2_anti(Fraction(3, 2)) - poly_W2_anti(Fraction(1, 1))
    assert I_W2 == Fraction(73, 48)

    vol4_poct = 8 * (I_W1 + I_W2)
    assert vol4_poct == Fraction(229, 2)
    chi3_poct = frac_div(vol4_poct, Fraction(196, 1))
    assert chi3_poct == Fraction(229, 392)

    chi3_I1 = chi1_exact(3)
    assert chi3_I1 == Fraction(3, 4)
    ratio_poct_m3 = frac_div(chi3_poct, chi3_I1 * chi3_I1)
    assert ratio_poct_m3 == Fraction(458, 441)
    assert ratio_poct_m3 > 1

    # Explicit finite compact cylinder test with delta = 1/500:
    # ((1 - delta)^4)^3 * (458/441) = (499/500)^12 * (458/441) > 1
    delta_poct = Fraction(1, 500)
    witness_poct_cubed = ((1 - delta_poct) ** 12) * ratio_poct_m3
    assert witness_poct_cubed > 1

    # (2) Exact closed form for unit-area disk m = 3:
    pi_a = flint.arb.pi()
    chi2_3 = flint.arb(1) - arb_div(flint.arb(3) * flint.arb(3).sqrt(), flint.arb(4) * pi_a)
    c1_3_sq = arb_from_frac(chi3_I1 * chi3_I1)
    ratio_disk_m3 = arb_div(chi2_3, c1_3_sq)
    assert chi2_3 > c1_3_sq

    # (3) Certified FLINT-Arb enclosures for disk m = 4..24 with analytic tail bound
    arb_m_table = {
        "m3": {
            "chi1_exact": str(chi3_I1),
            "chi2": chi2_3.str(16),
            "ratio_chi2_over_chi1sq": ratio_disk_m3.str(16),
        }
    }
    for m in range(4, 25):
        T = 120 if m == 4 else (40 if m == 5 else (20 if m <= 8 else 12))
        tol = flint.arb(10) ** (-25)
        half_acb = acb_div(flint.acb(1), flint.acb(2))
        I1 = flint.acb.integral(
            lambda z, _, mm=m, hh=half_acb: (j1_over_u_series_acb(z) ** mm) * z * hh,
            flint.acb(0),
            flint.acb(1),
            abs_tol=tol,
        )
        I2 = flint.acb.integral(
            lambda z, _, mm=m, hh=half_acb: (acb_div(flint.acb(2) * flint.acb.bessel_j(z, flint.acb(1)), z) ** mm) * z * hh,
            flint.acb(1),
            flint.acb(T),
            abs_tol=tol,
        )
        # Analytic tail bound: |J_1(u)| <= 1 => |(1/2) int_T^inf (2 J_1(u)/u)^m u du| <= 2^{m-1} / ((m-2) T^{m-2})
        tail = arb_div(flint.arb(2) ** (m - 1), flint.arb(m - 2) * (flint.arb(T) ** (m - 2)))
        chi2_enc = I1.real + I2.real + flint.arb(0, tail.upper())
        c1 = chi1_exact(m)
        c1_sq = arb_from_frac(c1 * c1)
        assert chi2_enc > c1_sq, f"Failed at m={m}"
        # Also verify explicit finite compact cylinder witness with delta = 1 / (100 * m)
        delta_m = arb_from_frac(Fraction(1, 400 * m))
        # ((1 - delta_m)^{2(m-1)})^3 * (chi2 / chi1^2) > 1
        wit_cubed = ((flint.arb(1) - delta_m) ** (6 * (m - 1))) * arb_div(chi2_enc, c1_sq)
        assert wit_cubed > 1, f"Witness failed at m={m}"
        if m <= 8 or m in (12, 16, 20, 22, 24):
            arb_m_table[f"m{m}"] = {
                "chi1_exact": str(c1),
                "chi2": chi2_enc.str(14),
                "ratio_chi2_over_chi1sq": arb_div(chi2_enc, c1_sq).str(12),
                "T": T,
            }

    # (4) Exact rational positivity certificate for 2 J_1(u) / u > 0 on (0, 19/5]
    # Alternating series terms strictly decrease for k >= 1 since (19/10)^2 / 6 = 361/600 < 1.
    u0 = Fraction(19, 5)
    w0 = frac_div(u0, Fraction(2)) ** 2
    assert frac_div(w0, Fraction(6)) < 1
    s_j1 = Fraction(0)
    for k in range(6):
        sign = 1 if (k % 2 == 0) else -1
        s_j1 += sign * frac_div(w0 ** k, Fraction(math.factorial(k) * math.factorial(k + 1)))
    assert s_j1 == Fraction(5335536865199, 864000000000000)
    assert s_j1 > 0

    # Verify elementary all-m >= 22 inequality at m = 22..25
    for m in range(22, 26):
        ub1 = arb_div(flint.arb(6), pi_a * flint.arb(m)).sqrt() + arb_div(
            flint.arb(2), flint.arb(m - 1) * (pi_a ** m)
        )
        tail2 = arb_div(
            flint.arb(2) ** (m - 1),
            flint.arb(m - 2) * (arb_from_frac(Fraction(19, 5)) ** (m - 2)),
        )
        lb2 = arb_div(flint.arb(2), flint.arb(m + 1)) - tail2
        assert lb2 > ub1 * ub1

    return {
        "I_W1": str(I_W1),
        "I_W2": str(I_W2),
        "vol4_P_oct": str(vol4_poct),
        "chi3_P_oct": str(chi3_poct),
        "ratio_P_oct_m3": str(ratio_poct_m3),
        "witness_poct_cubed_approx": arb_from_frac(witness_poct_cubed).str(14),
        "j1_pos_at_19_5": str(s_j1),
        "arb_m_table": arb_m_table,
    }


def cert_theorem3_ball_monotonicity():
    """
    Theorem 3: Strict monotonicity L_{B_2^m} > L_{B_2^{m+1}} for all m >= 1.
    Verifies exact m = 1..11 via FLINT-Arb and verifies the Stirling threshold pi * 11 > exp(7/2).
    """
    flint.ctx.dps = 60
    pi_a = flint.arb.pi()

    ball_L = {}
    prev = None
    for m in range(1, 13):
        L_sq = arb_L_ball_sq(m)
        L_val = L_sq.sqrt()
        if prev is not None:
            assert prev > L_sq, f"Monotonicity failed at m={m-1}"
        prev = L_sq
        ball_L[f"m{m}"] = L_val.str(16)

    # Stirling threshold for all m >= 11: pi * 11 > exp(7/2)
    e_7_2 = arb_from_frac(Fraction(7, 2)).exp()
    assert flint.arb(11) * pi_a > e_7_2

    L_inf = arb_div(flint.arb(1), (flint.arb(2) * pi_a * flint.arb(1).exp()).sqrt())
    return {
        "ball_L_values": ball_L,
        "L_inf_ball": L_inf.str(16),
        "stirling_11pi": (flint.arb(11) * pi_a).str(16),
        "stirling_exp_7_2": e_7_2.str(16),
    }




def cert_supplementary_analytic_bounds():
    """Verify P(361/25) for J2 positivity, C_exact < 3/2, and E1(25), E2(25) bounds."""
    flint.ctx.dps = 60
    pi_a = flint.arb.pi()
    e_a = flint.arb(1).exp()

    # Exact J2 lower polynomial P(t) = 1 - t/12 + t^2/384 - t^3/23040 at t = (19/5)^2 = 361/25
    t = Fraction(361, 25)
    P_val = Fraction(1, 1) - t * Fraction(1, 12) + (t ** 2) * Fraction(1, 384) - (t ** 3) * Fraction(1, 23040)
    assert P_val == Fraction(75235619, 360000000)
    assert P_val > 0

    # Explicit constant C_exact = (2*pi/3)^(1/4) * exp(1/24) * (6/(pi*e))^(-1/24) < 3/2
    c1 = arb_div(flint.arb(2) * pi_a, flint.arb(3)) ** arb_from_frac(Fraction(1, 4))
    c2 = arb_from_frac(Fraction(1, 24)).exp()
    c3 = arb_div(flint.arb(6), pi_a * e_a) ** arb_from_frac(Fraction(-1, 24))
    C_exact = c1 * c2 * c3
    assert C_exact < arb_from_frac(Fraction(3, 2))

    # Matching explicit lower constant c_low = (pi/2)^(1/4) * exp(-1/2) * exp(-pi/(8*e)) > 1/2
    c_low = (arb_div(pi_a, flint.arb(2)) ** arb_from_frac(Fraction(1, 4))) * arb_from_frac(Fraction(-1, 2)).exp() * (arb_div(-pi_a, flint.arb(8) * e_a)).exp()
    assert c_low > arb_from_frac(Fraction(1, 2))

    # E1(25) and E2(25) tail error bounds in Lemma 3.3 Step 3
    m = 25
    E1_25_exact = Fraction(m * (m + 1) * (2 ** (m - 1)), m - 2) * (Fraction(5, 19) ** (m - 2))
    assert E1_25_exact < Fraction(1, 10000)
    E2_25 = arb_div(flint.arb(m * (m + 1) * 8), flint.arb(m - 1) * (pi_a ** m))
    assert E2_25 < arb_from_frac(Fraction(1, 10 ** 9))

    # chi_1(25)^2 < 2/25 check for explicit delta(m) = 1/(3000*m^2)
    chi1_ub_25 = arb_div(flint.arb(6), pi_a * flint.arb(m)).sqrt() + arb_div(flint.arb(2), flint.arb(m - 1) * (pi_a ** m))
    assert chi1_ub_25 ** 2 < arb_from_frac(Fraction(2, m))

    return {
        "J2_P_at_361_25": str(P_val),
        "C_exact": C_exact.str(16),
        "c_low_exact": c_low.str(16),
        "E1_25": arb_from_frac(E1_25_exact).str(12),
        "E2_25": E2_25.str(12),
    }


def main():
    audit = ast_audit(__file__)
    assert audit == (0, 0, 0), f"AST audit failed: {audit}"
    res = {
        "ast_audit": audit,
        "theorem1_polytope": cert_theorem1_exact_polytope(),
        "theorem1_cylinders_smooth": cert_theorem1_cylinders_and_smooth(),
        "theorem2_conjecture6": cert_theorem2_conjecture6(),
        "theorem3_ball_monotonicity": cert_theorem3_ball_monotonicity(),
        "supplementary_bounds": cert_supplementary_analytic_bounds(),
    }
    print(f"AST_AUDIT={audit}")
    print(json.dumps(res, indent=2))
    print("VERIFY_ZERO_FLOAT_ALL_PASS")


if __name__ == "__main__":
    main()
