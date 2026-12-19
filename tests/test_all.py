"""Test suite verifying AST zero-float discipline and exact mathematical identities."""

from __future__ import annotations

import ast
import json
import sys
from fractions import Fraction
from math import factorial
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))

import verify_zero_float as vzf  # noqa: E402


def test_verify_zero_float_ast_clean() -> None:
    """Assert zero float literals, zero float() calls, zero floating-point imports."""
    src = (ROOT / "scripts" / "verify_zero_float.py").read_text(encoding="utf-8")
    tree = ast.parse(src)
    float_lits = [
        node for node in ast.walk(tree)
        if isinstance(node, ast.Constant) and isinstance(node.value, float)
    ]
    float_calls = [
        node for node in ast.walk(tree)
        if isinstance(node, ast.Call)
        and isinstance(node.func, ast.Name)
        and node.func.id == "float"
    ]
    banned_imports = {"numpy", "scipy", "mpmath", "decimal", "cmath"}
    bad_imports = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in banned_imports:
                    bad_imports.append(alias.name)
        elif isinstance(node, ast.ImportFrom) and node.module:
            if node.module.split(".")[0] in banned_imports:
                bad_imports.append(node.module)
    assert (len(float_lits), len(float_calls), len(bad_imports)) == (0, 0, 0)


def test_wronskian_certificates() -> None:
    p_b5 = vzf.ehrhart_int_poly_asc(vzf.hstar_bq(5), 10)
    assert p_b5[0] == factorial(10)
    assert p_b5[10] == 728
    assert vzf.wronskian_at_int(p_b5, 3) == -101501248020480

    p_b6 = vzf.ehrhart_int_poly_asc(vzf.hstar_bq(6), 12)
    assert vzf.wronskian_at_int(p_b6, 3) == -9944066824679909376

    p_g6 = vzf.ehrhart_int_poly_asc(vzf.hstar_gq(6), 23)
    assert vzf.wronskian_at_int(p_g6, 0) > 0
    assert vzf.wronskian_at_int(p_g6, 1) < 0


def test_bq_edge_counts_and_facets() -> None:
    for q in [2, 3]:
        h = vzf.hstar_bq(q)
        poly = vzf.ehrhart_int_poly_asc(h, 2 * q)
        for m in range(4):
            assert vzf.eval_int_poly(poly, m) == factorial(2 * q) * vzf.exact_count_bq_facets(q, m)


def test_gq_edge_counts_and_facets() -> None:
    for q in [2, 3]:
        h = vzf.hstar_gq(q)
        poly = vzf.ehrhart_int_poly_asc(h, 4 * q - 1)
        for m in range(3):
            assert vzf.eval_int_poly(poly, m) == factorial(4 * q - 1) * vzf.exact_count_gq_facets(q, m)


def test_single_pair_identities() -> None:
    assert all(vzf.check_single_pair_bq(q, m) for q in range(2, 6) for m in range(1, 6))
    assert all(vzf.check_single_pair_gq(q, m) for q in range(2, 4) for m in range(1, 5))


def test_negbin_identities_exact() -> None:
    for z in [Fraction(3, 2), Fraction(2, 1), Fraction(5, 2)]:
        assert vzf.check_negbin_identity_exact(5, 10, z)
        assert vzf.check_negbin_identity_exact(3, 11, z)


def test_results_json_exists_and_consistent() -> None:
    data = json.loads((ROOT / "data" / "results.json").read_text(encoding="utf-8"))
    assert data["single_pair_bq_ok"] is True
    assert data["single_pair_gq_ok"] is True
    assert data["negbin_bq_ok"] is True
    assert data["negbin_gq_ok"] is True
    certs = {c["name"]: c for c in data["wronskian_certificates"]}
    assert int(certs["B_5"]["W_t"]) < 0
    assert int(certs["B_6"]["W_t"]) < 0
    assert int(certs["G_6"]["W_t"]) < 0
    assert len(data["bq_table"]) == 24
    assert len(data["gq_table"]) == 19
