#!/usr/bin/env python3
"""
Layer (b) 60-digit high-precision mpmath verifier for:
  "Exact Optimal Constants and Phase Transitions in the Noncommutative
   Khintchine Inequality"

Independently cross-checks all critical exponents, arrowhead thresholds,
2x2 integral counterexample, 2x2 curvature asymptotics, and divided-difference
inequalities at 60 decimal digits of precision.
"""

from __future__ import annotations

import sys
import mpmath as mp


def E_abs_g_p(p: mp.mpf) -> mp.mpf:
    return mp.power(2, p / 2) * mp.gamma((p + 1) / 2) / mp.sqrt(mp.pi)


def E_abs_gC_p(p: mp.mpf) -> mp.mpf:
    return mp.gamma(1 + p / 2)


def ratio_2x2_gaussian(p: mp.mpf, eps: mp.mpf) -> mp.mpf:
    """
    Exact ratio E[Tr|g1*diag(1,0) + g2*eps*sigma_x|^p] / (E|g|^p * Tr(V^{p/2}))
    computed via 60-digit adaptive quadrature on [0, pi/2].
    """
    four_e2 = 4 * eps * eps

    def integrand(th: mp.mpf) -> mp.mpf:
        c = mp.cos(th)
        s = mp.sin(th)
        rad = mp.sqrt(c * c + four_e2 * s * s)
        hp = (rad + c) / 2
        hm = (2 * eps * eps * s * s) / (rad + c)
        return mp.power(hp, p) + mp.power(hm, p)

    num = mp.quad(integrand, [0, mp.pi / 2])
    I_p = mp.gamma((p + 1) / 2) * mp.sqrt(mp.pi) / (2 * mp.gamma(p / 2 + 1))
    tr_v = mp.power(1 + eps * eps, p / 2) + mp.power(eps, p)
    return num / (tr_v * I_p)


def main() -> int:
    mp.mp.dps = 60

    # 1. Critical exponents at 60 digits
    p_star_R = mp.findroot(lambda p: E_abs_g_p(p) - 2, mp.mpf("3.384155"))
    q_star_R = mp.findroot(lambda q: mp.power(2, 1 - q) - E_abs_g_p(q), mp.mpf("1.280426"))
    q_star_C = mp.findroot(lambda q: mp.power(2, 1 - q) - E_abs_gC_p(q), mp.mpf("1.165395"))

    assert mp.mpf("3.384155107148702") < p_star_R < mp.mpf("3.384155107148703")
    assert mp.mpf("1.280426381921423") < q_star_R < mp.mpf("1.280426381921424")
    assert mp.mpf("1.165395687940325") < q_star_C < mp.mpf("1.165395687940326")
    assert abs(E_abs_g_p(p_star_R) - 2) < mp.mpf("1e-55")
    assert abs(mp.power(2, 1 - q_star_R) - E_abs_g_p(q_star_R)) < mp.mpf("1e-55")
    assert abs(mp.power(2, 1 - q_star_C) - E_abs_gC_p(q_star_C)) < mp.mpf("1e-55")

    print("p_star_R =", mp.nstr(p_star_R, 35))
    print("q_star_R =", mp.nstr(q_star_R, 35))
    print("q_star_C =", mp.nstr(q_star_C, 35))

    # 2. Arrowhead thresholds at p = 3
    eg3 = E_abs_g_p(mp.mpf(3))
    assert abs(eg3 - mp.sqrt(mp.mpf(8) / mp.pi)) < mp.mpf("1e-55")
    asymptotic_excess = 2 / eg3
    assert abs(asymptotic_excess - mp.sqrt(mp.pi / 2)) < mp.mpf("1e-55")

    def gauss_arrow_rel(k: int) -> mp.mpf:
        km = mp.mpf(k)
        mom = mp.power(2 / km, mp.mpf("1.5")) * mp.gamma((km + 3) / 2) / mp.gamma(km / 2)
        return (2 * mom / (1 + mp.power(km, mp.mpf("-0.5")))) / eg3

    rel6 = gauss_arrow_rel(6)
    rel7 = gauss_arrow_rel(7)
    rel7_alg = mp.mpf(128) / (35 * (mp.sqrt(7) + 1))
    assert rel6 < 1 < rel7
    assert abs(rel7 - rel7_alg) < mp.mpf("1e-55")

    rad15 = 2 / (1 + 1 / mp.sqrt(15))
    rad16 = mp.mpf(8) / 5
    assert rad15 < eg3 < rad16
    print("rel_k6 =", mp.nstr(rel6, 25), "| rel_k7 =", mp.nstr(rel7, 25))
    print("rad15/eg3 =", mp.nstr(rad15 / eg3, 25), "| rad16/eg3 =", mp.nstr(rad16 / eg3, 25))

    # 3. Finite-epsilon 2x2 counterexample at p = 5/2, eps = 1/10
    r_2x2 = ratio_2x2_gaussian(mp.mpf("2.5"), mp.mpf("0.1"))
    assert mp.mpf("1.0010639") < r_2x2 < mp.mpf("1.0012791")
    print("R_2x2(5/2, 1/10) =", mp.nstr(r_2x2, 35))

    # 4. 2x2 curvature asymptotics (R(p, eps) - 1) / eps^2 -> p*(3-p)/(2*(p-1))
    eps_small = mp.mpf("1e-6")
    for p_str in ["2.25", "2.5", "2.75", "3.0", "3.5", "4.0"]:
        p_val = mp.mpf(p_str)
        r_val = ratio_2x2_gaussian(p_val, eps_small)
        num_curv = (r_val - 1) / (eps_small * eps_small)
        exact_curv = p_val * (3 - p_val) / (2 * (p_val - 1))
        tol = mp.mpf("1e-1") if p_val < mp.mpf("2.4") else mp.mpf("2e-3")
        # Recall error is O(eps^{p-2}), so for p=2.25, eps^{0.25} ~ 0.0316
        assert abs(num_curv - exact_curv) < tol, (
            f"Curvature mismatch at p={p_str}: {num_curv} vs {exact_curv}"
        )
        print(f"p={p_str}: num_curv={mp.nstr(num_curv, 10)}, exact={mp.nstr(exact_curv, 10)}")

    # 5. Divided-difference inequalities & sharp phase-transition failures
    # Real (2, 3]: holds on t in [0, 1] for p <= 3, fails for p > 3
    for p_str in ["2.1", "2.5", "3.0"]:
        pv = mp.mpf(p_str)
        for t_str in ["0.01", "0.25", "0.5", "0.9", "0.999"]:
            tv = mp.mpf(t_str)
            lhs = (1 - mp.power(tv, pv - 1)) / (1 - tv)
            rhs = 1 + mp.power(tv, pv - 2)
            assert lhs <= rhs + mp.mpf("1e-55")
    # Failure at p = 3.01, t = 0.5:
    pv_fail = mp.mpf("3.01")
    tv_fail = mp.mpf("0.5")
    assert (1 - mp.power(tv_fail, pv_fail - 1)) / (1 - tv_fail) > 1 + mp.power(tv_fail, pv_fail - 2)

    # Complex (2, 4]: holds for p <= 4, fails for p > 4
    for p_str in ["2.1", "3.0", "3.5", "4.0"]:
        pv = mp.mpf(p_str)
        s = pv / 2 - 1
        for t_str in ["0.01", "0.25", "0.5", "0.9", "0.999"]:
            tv = mp.mpf(t_str)
            lhs = (1 - mp.power(tv, pv / 2)) / (1 - tv)
            rhs = 1 + mp.power(tv, s)
            assert lhs <= rhs + mp.mpf("1e-55")
    # Failure at p = 4.01, t = 0.5:
    pv_cfail = mp.mpf("4.01")
    assert (1 - mp.power(tv_fail, pv_cfail / 2)) / (1 - tv_fail) > 1 + mp.power(tv_fail, pv_cfail / 2 - 1)

    # 6. Dual scalar phase-transition thresholds
    # For q in (1, q_*^R), 2^{1-q} / E|g|^q > 1; at q = 1, equals sqrt(pi/2)
    assert abs(mp.power(2, 0) / E_abs_g_p(mp.mpf(1)) - mp.sqrt(mp.pi / 2)) < mp.mpf("1e-55")
    assert mp.power(2, 1 - mp.mpf("1.28")) > E_abs_g_p(mp.mpf("1.28"))
    assert mp.power(2, 1 - mp.mpf("1.29")) < E_abs_g_p(mp.mpf("1.29"))
    assert mp.power(2, 1 - mp.mpf("1.16")) > E_abs_gC_p(mp.mpf("1.16"))
    assert mp.power(2, 1 - mp.mpf("1.17")) < E_abs_gC_p(mp.mpf("1.17"))

    print("HP_ALL_PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
