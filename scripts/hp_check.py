"""High-precision numerical cross-check (160 dps mpmath) for B_q and G_q.

NOTE: This script is a high-precision numerical cross-check only; exact
instability certificates are provided by scripts/verify_zero_float.py
(exact integer Wronskian witnesses and rational Routh arrays) and lean/Main.lean.
"""

from __future__ import annotations

import json
from math import comb
from pathlib import Path

import mpmath as mp

mp.mp.dps = 160


def hstar_bq(q: int) -> list[int]:
    h = [comb(2 * q + 1, 2 * j) for j in range(q + 1)]
    for j in range(1, (q + 2) // 2 + 1):
        h[j] -= 2 * q * comb(q + 1, 2 * j - 1)
    h[1] += q * q - 1
    return h


def hstar_gq(q: int) -> list[int]:
    h = [comb(4 * q, 2 * j) for j in range(2 * q + 1)]
    for j in range(1, (q + 2) // 2 + 1):
        h[j] -= 4 * q * comb(q + 1, 2 * j - 1)
    h[1] += 2 * q * q
    h[2] -= 2 * q * q * (2 * q - 1)
    return h


def ehrhart_int_poly_desc(h: list[int], dim: int) -> list[mp.mpf]:
    coeffs = [0] * (dim + 1)
    for j, hj in enumerate(h):
        if hj == 0:
            continue
        p = [1]
        for c in range(1 - j, dim - j + 1):
            nxt = [0] * (len(p) + 1)
            for idx, val in enumerate(p):
                nxt[idx] += val
                nxt[idx + 1] += val * c
            p = nxt
        for idx in range(dim + 1):
            coeffs[idx] += hj * p[idx]
    return [mp.mpf(c) for c in coeffs]


def eval_poly_desc(coeffs: list[mp.mpf], z: mp.mpc) -> mp.mpc:
    acc = mp.mpc(0)
    for c in coeffs:
        acc = acc * z + c
    return acc


def roots_of(h: list[int], dim: int) -> list[mp.mpc]:
    coeffs = ehrhart_int_poly_desc(h, dim)
    rts = mp.polyroots(coeffs, maxsteps=800, extraprec=220)
    return [mp.mpc(z) for z in rts]


def eval_gamma(h: list[int], dim: int, z: mp.mpc) -> mp.mpc:
    base = mp.gamma(z + dim + 1) / (mp.gamma(dim + 1) * mp.gamma(z + 1))
    term = mp.mpc(1)
    tot = mp.mpc(0)
    for j, hj in enumerate(h):
        if hj:
            tot += hj * term
        term *= (z - j) / (z + dim - j)
    return base * tot


def main() -> None:
    bq_qs = [2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 15, 20, 25]
    bq_roots = []
    for q in bq_qs:
        dim = 2 * q
        h = hstar_bq(q)
        coeffs = ehrhart_int_poly_desc(h, dim)
        rts = roots_of(h, dim)
        max_res = max(abs(eval_poly_desc(coeffs, z)) for z in rts)
        pos = sorted([z for z in rts if z.real > 0], key=lambda z: (-z.real, -z.imag))
        top = max(rts, key=lambda z: (z.real, z.imag))
        bq_roots.append({
            "q": q,
            "order": 2 * q + 1,
            "dim": dim,
            "num_pos": len(pos),
            "max_re": mp.nstr(top.real, 10),
            "max_re_im": mp.nstr(abs(top.imag), 10),
            "max_residual_norm": mp.nstr(max_res / max(abs(c) for c in coeffs), 6),
            "all_roots": [[mp.nstr(z.real, 10), mp.nstr(z.imag, 10)] for z in rts] if q == 5 else None,
        })
        print(f"B_{q:2d} (d={2*q+1:2d}): #pos={len(pos)}, top={mp.nstr(top.real, 8)} +/- {mp.nstr(abs(top.imag), 8)}i", flush=True)

    gq_qs = [2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 15, 20]
    gq_roots = []
    for q in gq_qs:
        dim = 4 * q - 1
        h = hstar_gq(q)
        coeffs = ehrhart_int_poly_desc(h, dim)
        rts = roots_of(h, dim)
        max_res = max(abs(eval_poly_desc(coeffs, z)) for z in rts)
        pos = sorted([z for z in rts if z.real > 0], key=lambda z: (-z.real, -z.imag))
        top = max(rts, key=lambda z: (z.real, z.imag))
        gq_roots.append({
            "q": q,
            "order": 4 * q,
            "dim": dim,
            "num_pos": len(pos),
            "max_re": mp.nstr(top.real, 10),
            "max_re_im": mp.nstr(abs(top.imag), 10),
            "max_residual_norm": mp.nstr(max_res / max(abs(c) for c in coeffs), 6),
            "all_roots": [[mp.nstr(z.real, 10), mp.nstr(z.imag, 10)] for z in rts] if q == 6 else None,
        })
        print(f"G_{q:2d} (d={4*q:2d}): #pos={len(pos)}, top={mp.nstr(top.real, 8)} +/- {mp.nstr(abs(top.imag), 8)}i", flush=True)

    limit_roots = []
    for k in range(1, 5):
        guess = mp.mpc(
            1 + mp.log(2 * mp.pi * k / mp.log(4)) / mp.log(4),
            (2 * k + 0.5) * mp.pi / mp.log(4),
        )
        rt = mp.findroot(lambda w: mp.power(4, w) - 4 * w, guess)
        limit_roots.append({
            "k": k,
            "bq_re": mp.nstr(rt.real, 10),
            "bq_im": mp.nstr(rt.imag, 10),
            "gq_re": mp.nstr(rt.real / 2, 10),
            "gq_im": mp.nstr(rt.imag / 2, 10),
        })

    asym_checks = []
    for z_str, z in [("1.5+1.0i", mp.mpc("1.5", "1.0")), ("2.0", mp.mpf("2.0"))]:
        tb = (mp.power(4, z) - 4 * z) / mp.gamma(2 * z + 1)
        tg = (mp.power(16, z) - 8 * z) / mp.gamma(2 * z + 1)
        rows = []
        for q in [20, 50, 100, 200]:
            vb = eval_gamma(hstar_bq(q), 2 * q, z) / (mp.mpf(q) ** (2 * z))
            vg = eval_gamma(hstar_gq(q), 4 * q - 1, z) / (mp.mpf(q) ** (2 * z))
            rows.append({
                "q": q,
                "bq_err": mp.nstr(abs(vb - tb), 5),
                "gq_err": mp.nstr(abs(vg - tg), 5),
            })
        asym_checks.append({"z": z_str, "rows": rows})

    out = {
        "dps": mp.mp.dps,
        "bq_roots": bq_roots,
        "gq_roots": gq_roots,
        "limit_roots": limit_roots,
        "asym_checks": asym_checks,
    }
    Path("data/hp_results.json").write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    print("hp_check.py: DONE (160 dps numerical cross-check)", flush=True)


if __name__ == "__main__":
    main()
