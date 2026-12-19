"""Exact integer and rational verification for edge polytope stability disproof.

Zero floating-point operations: only int, Fraction, math.comb, and math.factorial.
"""

from __future__ import annotations

import json
from fractions import Fraction
from math import comb, factorial
from pathlib import Path


def hstar_bq(q: int) -> list[int]:
    """Closed-form h*-vector of P_{B_q}, B_q = K_{q+1} v K_{q+1}, dim = 2q."""
    assert q >= 2
    h = [comb(2 * q + 1, 2 * j) for j in range(q + 1)]
    for j in range(1, (q + 2) // 2 + 1):
        h[j] -= 2 * q * comb(q + 1, 2 * j - 1)
    h[1] += q * q - 1
    return h


def hstar_gq(q: int) -> list[int]:
    """Closed-form h*-vector of P_{G_q}, G_q = K_{4q} \\ 2 K_{q,q}, dim = 4q - 1."""
    assert q >= 2
    h = [comb(4 * q, 2 * j) for j in range(2 * q + 1)]
    for j in range(1, (q + 2) // 2 + 1):
        h[j] -= 4 * q * comb(q + 1, 2 * j - 1)
    h[1] += 2 * q * q
    h[2] -= 2 * q * q * (2 * q - 1)
    return h


def trim_trailing_zeros(seq: list[int]) -> list[int]:
    out = list(seq)
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out


def ehrhart_int_poly_asc(h: list[int], dim: int) -> list[int]:
    """Integer coefficients [a_0, ..., a_dim] of dim! * i(P, z) in ascending order."""
    coeffs = [0] * (dim + 1)
    for j, hj in enumerate(h):
        if hj == 0:
            continue
        p = [1]
        for c in range(1 - j, dim - j + 1):
            nxt = [0] * (len(p) + 1)
            for idx, val in enumerate(p):
                nxt[idx] += val * c
                nxt[idx + 1] += val
            p = nxt
        for idx in range(dim + 1):
            coeffs[idx] += hj * p[idx]
    return coeffs


def eval_int_poly(coeffs_asc: list[int], x: int) -> int:
    acc = 0
    for c in reversed(coeffs_asc):
        acc = acc * x + c
    return acc


def deriv_int_poly(coeffs_asc: list[int]) -> list[int]:
    return [i * coeffs_asc[i] for i in range(1, len(coeffs_asc))]


def hermite_biehler_parts(coeffs_asc: list[int]) -> tuple[list[int], list[int]]:
    """For P(iy) = u0(y^2) + i * y * v0(y^2), return integer polynomials (u0, v0)."""
    dim = len(coeffs_asc) - 1
    u0 = [coeffs_asc[2 * k] * ((-1) ** k) for k in range(dim // 2 + 1)]
    v0 = [coeffs_asc[2 * k + 1] * ((-1) ** k) for k in range((dim - 1) // 2 + 1)]
    return u0, v0


def wronskian_at_int(coeffs_asc: list[int], t: int) -> int:
    """Evaluate W(t) = u0(t)*(v0(t) + 2*t*v0'(t)) - 2*t*u0'(t)*v0(t) at integer t."""
    u0, v0 = hermite_biehler_parts(coeffs_asc)
    du0 = deriv_int_poly(u0)
    dv0 = deriv_int_poly(v0)
    return eval_int_poly(u0, t) * (
        eval_int_poly(v0, t) + 2 * t * eval_int_poly(dv0, t)
    ) - 2 * t * eval_int_poly(du0, t) * eval_int_poly(v0, t)


def routh_first_column(coeffs_asc: list[int]) -> tuple[list[Fraction], int | None]:
    """Exact rational Routh first column from ascending integer coefficients."""
    a = [Fraction(c) for c in reversed(coeffs_asc)]
    dim = len(a) - 1
    rows = [a[0::2], a[1::2]]
    if len(rows[1]) < len(rows[0]):
        rows[1].append(Fraction(0))
    fc = [rows[0][0], rows[1][0]]
    for k in range(2, dim + 1):
        r1, r2 = rows[k - 2], rows[k - 1]
        piv = r2[0]
        if piv == 0:
            return fc + [Fraction(0)], k
        new_row = []
        for j in range(1, len(r1)):
            b = r2[j] if j < len(r2) else Fraction(0)
            new_row.append((piv * r1[j] - r1[0] * b) / piv)
        while len(new_row) < len(r1):
            new_row.append(Fraction(0))
        rows.append(new_row)
        fc.append(new_row[0])
    return fc, None


def exact_count_bq_facets(q: int, m: int) -> int:
    """Count integer points in m * P_{B_q} directly from the independent-set facets."""
    total = 0

    def rec_a(idx: int, rem: int, s_a: int, m_a: int) -> None:
        nonlocal total
        if idx == q:
            def rec_b(jdx: int, r2: int, s_b: int, m_b: int) -> None:
                nonlocal total
                if jdx == q:
                    z = r2
                    if z <= m and 2 * m_a + s_b <= 2 * m and 2 * m_b + s_a <= 2 * m and m_a + m_b <= m:
                        total += 1
                    return
                for val in range(min(r2, m) + 1):
                    rec_b(jdx + 1, r2 - val, s_b + val, max(m_b, val))
            rec_b(0, rem, 0, 0)
            return
        for val in range(min(rem, m) + 1):
            rec_a(idx + 1, rem - val, s_a + val, max(m_a, val))

    rec_a(0, 2 * m, 0, 0)
    return total


def exact_count_gq_facets(q: int, m: int) -> int:
    """Count integer points in m * P_{G_q} directly using part-sum/max grouping."""
    def part_dist(max_sum: int) -> dict[tuple[int, int], int]:
        dist: dict[tuple[int, int], int] = {(0, 0): 1}
        for _ in range(q):
            nxt: dict[tuple[int, int], int] = {}
            for (s, mx), cnt in dist.items():
                for v in range(min(m, max_sum - s) + 1):
                    key = (s + v, max(mx, v))
                    nxt[key] = nxt.get(key, 0) + cnt
            dist = nxt
        return dist

    pdist = part_dist(2 * m)
    side_dist: dict[int, int] = {}
    for (s1, m1), c1 in pdist.items():
        for (s2, m2), c2 in pdist.items():
            s_a = s1 + s2
            if s_a <= 2 * m and 2 * m1 + s2 <= 2 * m and 2 * m2 + s1 <= 2 * m and m1 + m2 <= m:
                side_dist[s_a] = side_dist.get(s_a, 0) + c1 * c2
    total = 0
    for s_a, ca in side_dist.items():
        total += ca * side_dist.get(2 * m - s_a, 0)
    return total


def check_single_pair_bq(q: int, m: int) -> bool:
    lhs = 0
    for r_a in range(m):
        for r_b in range(m - r_a):
            for z in range(m - r_a - r_b):
                w = m - 1 - (r_a + r_b + z)
                wt = comb(r_a + q - 2, q - 2) * comb(r_b + q - 2, q - 2)
                lhs += wt * (2 * w - z + 1)
    return lhs == comb(m + 2 * q - 1, 2 * q)


def check_single_pair_gq(q: int, m: int) -> bool:
    lhs = 0
    for r1 in range(m):
        for r2 in range(m - r1):
            for s_b in range(m - r1 - r2):
                w = m - 1 - (r1 + r2 + s_b)
                wt = (
                    comb(r1 + q - 2, q - 2)
                    * comb(r2 + q - 2, q - 2)
                    * comb(s_b + 2 * q - 1, 2 * q - 1)
                )
                lhs += wt * (2 * w - s_b + 1)
    rhs = comb(m + 4 * q - 2, 4 * q - 1) - (2 * q - 1) * comb(m + 4 * q - 3, 4 * q - 1)
    return lhs == rhs


def rising_binom_rat(alpha: Fraction, r: int) -> Fraction:
    res = Fraction(1)
    for j in range(1, r + 1):
        res *= (alpha + j - 1) / j
    return res


def check_negbin_identity_exact(q: int, dim: int, z: Fraction) -> bool:
    lhs = Fraction(0)
    for j in range(1, (q + 2) // 2 + 1):
        lhs += comb(q + 1, 2 * j - 1) * rising_binom_rat(z - j + 1, dim)
    a_q = dim - q
    i1 = Fraction(0)
    for k in range(dim + 1):
        r = dim - k
        prob = Fraction(comb(a_q - 1 + k, k), 1 << (a_q + k))
        i1 += prob * rising_binom_rat(2 * z, r)
    i2 = Fraction(0)
    for k in range(dim - q):
        r = dim - q - 1 - k
        prob = Fraction(comb(dim + k, k), 1 << (dim + 1 + k))
        i2 += prob * rising_binom_rat(2 * z, r)
    return lhs == i1 - i2


def main() -> None:
    facet_checks = []
    for q, max_m in [(2, 4), (3, 3)]:
        dim = 2 * q
        poly = ehrhart_int_poly_asc(hstar_bq(q), dim)
        fac = factorial(dim)
        for m in range(max_m + 1):
            assert eval_int_poly(poly, m) == fac * exact_count_bq_facets(q, m)
        facet_checks.append({"family": "B", "q": q, "max_m": max_m, "exact_match": True})

    for q, max_m in [(2, 4), (3, 3)]:
        dim = 4 * q - 1
        poly = ehrhart_int_poly_asc(hstar_gq(q), dim)
        fac = factorial(dim)
        for m in range(max_m + 1):
            assert eval_int_poly(poly, m) == fac * exact_count_gq_facets(q, m)
        facet_checks.append({"family": "G", "q": q, "max_m": max_m, "exact_match": True})

    bq_pair_ok = all(check_single_pair_bq(q, m) for q in range(2, 7) for m in range(1, 7))
    gq_pair_ok = all(check_single_pair_gq(q, m) for q in range(2, 5) for m in range(1, 6))
    assert bq_pair_ok and gq_pair_ok

    rat_zs = [Fraction(3, 2), Fraction(2, 1), Fraction(5, 2), Fraction(3, 1)]
    negbin_bq_ok = all(check_negbin_identity_exact(q, 2 * q, z) for q in range(2, 7) for z in rat_zs)
    negbin_gq_ok = all(check_negbin_identity_exact(q, 4 * q - 1, z) for q in range(2, 5) for z in rat_zs)
    assert negbin_bq_ok and negbin_gq_ok

    bq_table = []
    for q in range(2, 26):
        dim = 2 * q
        h = hstar_bq(q)
        assert all(v >= 0 for v in h) and h[0] == 1 and dim + 1 + h[1] == q * (q + 1)
        poly = ehrhart_int_poly_asc(h, dim)
        assert poly[0] == factorial(dim) and poly[dim] == sum(h) and all(c > 0 for c in poly)
        entry = {
            "q": q, "order": 2 * q + 1, "dim": dim, "edges": q * (q + 1),
            "vol": sum(h), "hstar": trim_trailing_zeros(h),
            "hstar_nonneg": True, "ehrhart_pos": True,
        }
        if q <= 8:
            fc, zidx = routh_first_column(poly)
            assert zidx is None
            neg_idx = [i for i, v in enumerate(fc) if v <= 0]
            entry["routh_neg_count"] = len(neg_idx)
            entry["routh_neg_indices"] = neg_idx
        bq_table.append(entry)

    gq_table = []
    for q in range(2, 21):
        dim = 4 * q - 1
        h = hstar_gq(q)
        assert all(v >= 0 for v in h) and h[0] == 1 and dim + 1 + h[1] == 2 * q * (3 * q - 1)
        poly = ehrhart_int_poly_asc(h, dim)
        assert poly[0] == factorial(dim) and poly[dim] == sum(h) and all(c > 0 for c in poly)
        entry = {
            "q": q, "order": 4 * q, "dim": dim, "edges": 2 * q * (3 * q - 1),
            "vol": sum(h), "hstar": trim_trailing_zeros(h),
            "hstar_nonneg": True, "ehrhart_pos": True,
        }
        if q <= 7:
            fc, zidx = routh_first_column(poly)
            assert zidx is None
            neg_idx = [i for i, v in enumerate(fc) if v <= 0]
            entry["routh_neg_count"] = len(neg_idx)
            entry["routh_neg_indices"] = neg_idx
        gq_table.append(entry)

    certificates = []
    for name, h, dim, t in [
        ("B_5", hstar_bq(5), 10, 3),
        ("B_6", hstar_bq(6), 12, 3),
        ("G_6", hstar_gq(6), 23, 1),
    ]:
        poly = ehrhart_int_poly_asc(h, dim)
        w0, wt = wronskian_at_int(poly, 0), wronskian_at_int(poly, t)
        assert w0 > 0 and wt < 0
        certificates.append({
            "name": name, "dim": dim, "t": t,
            "W_0": str(w0), "W_t": str(wt),
            "ehrhart_int_poly_asc": [str(c) for c in poly],
        })

    routh_summary = {
        "B_5": [e for e in bq_table if e["q"] == 5][0]["routh_neg_indices"],
        "B_6": [e for e in bq_table if e["q"] == 6][0]["routh_neg_indices"],
        "B_7": [e for e in bq_table if e["q"] == 7][0]["routh_neg_indices"],
        "B_8": [e for e in bq_table if e["q"] == 8][0]["routh_neg_indices"],
        "G_6": [e for e in gq_table if e["q"] == 6][0]["routh_neg_indices"],
        "G_7": [e for e in gq_table if e["q"] == 7][0]["routh_neg_indices"],
    }
    assert all([e for e in bq_table if e["q"] == q][0]["routh_neg_count"] == 0 for q in [2, 3, 4])
    assert all([e for e in gq_table if e["q"] == q][0]["routh_neg_count"] == 0 for q in [2, 3, 4, 5])

    out = {
        "facet_checks": facet_checks,
        "single_pair_bq_ok": bq_pair_ok,
        "single_pair_gq_ok": gq_pair_ok,
        "negbin_bq_ok": negbin_bq_ok,
        "negbin_gq_ok": negbin_gq_ok,
        "wronskian_certificates": certificates,
        "routh_neg_indices": routh_summary,
        "bq_table": bq_table,
        "gq_table": gq_table,
    }
    out_path = Path("data/results.json")
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    print("verify_zero_float.py: ALL EXACT CHECKS PASSED")
    for cert in certificates:
        print(f"  {cert['name']} (D={cert['dim']}): W({cert['t']}) = {cert['W_t']} < 0")
    print("  Routh negative indices:", routh_summary)


if __name__ == "__main__":
    main()
