"""Parse real TeX table cells in paper/main.tex and verify parity with JSON/Lean artifacts."""

from __future__ import annotations

import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


def extract_table_rows(tex: str, label: str) -> list[list[str]]:
    pat = re.compile(
        r"\\begin\{table\}.*?\\label\{" + re.escape(label) + r"\}.*?\\midrule(.*?)\\bottomrule.*?\\end\{table\}",
        re.S,
    )
    m = pat.search(tex)
    assert m is not None, f"Table {label} not found"
    body = m.group(1).strip()
    rows = []
    for raw in body.split(r"\\"):
        line = raw.strip()
        if not line:
            continue
        cells = [c.strip() for c in line.split("&")]
        rows.append(cells)
    return rows


def clean_num(cell: str) -> float:
    s = cell.replace("$", "").replace("+", "").replace(" ", "")
    return float(s)


def main() -> None:
    tex = (ROOT / "paper" / "main.tex").read_text(encoding="utf-8")
    res = json.loads((ROOT / "data" / "results.json").read_text(encoding="utf-8"))
    hp = json.loads((ROOT / "data" / "hp_results.json").read_text(encoding="utf-8"))
    lean_txt = (ROOT / "data" / "lean_audit.txt").read_text(encoding="utf-8")

    # 1. Style and honesty checks.
    assert "Lluis Eriksson" in tex and "Llu\u00eds" not in tex
    for bad in ["--", "\u2014", "\u2013"]:
        assert tex.count(bad) == 0, f"Forbidden dash {bad!r} found in paper/main.tex"
    assert not re.search(r"\b[0-9a-f]{40}\b", tex), "Hardcoded commit SHA found in paper/main.tex"
    low = tex.lower()
    for phrase in ["axiom-free", "proves exactness", "completely self-contained analytical proof"]:
        assert phrase not in low, f"Forbidden phrase {phrase!r} found"

    # 2. Verify tab:bq cell by cell.
    bq_rows = extract_table_rows(tex, "tab:bq")
    assert len(bq_rows) == len(hp["bq_roots"])
    for cells in bq_rows:
        q, d, dim, edges, npos = int(cells[0]), int(cells[1]), int(cells[2]), int(cells[3]), int(cells[4])
        re_val, im_val = clean_num(cells[5]), clean_num(cells[6])
        routh_cell = cells[7]
        er = [x for x in res["bq_table"] if x["q"] == q][0]
        hr = [x for x in hp["bq_roots"] if x["q"] == q][0]
        assert (d, dim, edges, npos) == (er["order"], er["dim"], er["edges"], hr["num_pos"])
        assert abs(re_val - float(hr["max_re"])) < 1e-7
        assert abs(im_val - float(hr["max_re_im"])) < 1e-7
        if "routh_neg_indices" in er:
            expected = "none" if not er["routh_neg_indices"] else f"${er['routh_neg_indices']}$"
            assert routh_cell == expected, f"B_{q} routh mismatch: {routh_cell} vs {expected}"
        else:
            assert routh_cell == "not run"

    # 3. Verify tab:gq cell by cell.
    gq_rows = extract_table_rows(tex, "tab:gq")
    assert len(gq_rows) == len(hp["gq_roots"])
    for cells in gq_rows:
        q, d, dim, edges, npos = int(cells[0]), int(cells[1]), int(cells[2]), int(cells[3]), int(cells[4])
        re_val, im_val = clean_num(cells[5]), clean_num(cells[6])
        routh_cell = cells[7]
        er = [x for x in res["gq_table"] if x["q"] == q][0]
        hr = [x for x in hp["gq_roots"] if x["q"] == q][0]
        assert (d, dim, edges, npos) == (er["order"], er["dim"], er["edges"], hr["num_pos"])
        assert abs(re_val - float(hr["max_re"])) < 1e-7
        assert abs(im_val - float(hr["max_re_im"])) < 1e-7
        if "routh_neg_indices" in er:
            expected = "none" if not er["routh_neg_indices"] else f"${er['routh_neg_indices']}$"
            assert routh_cell == expected, f"G_{q} routh mismatch: {routh_cell} vs {expected}"
        else:
            assert routh_cell == "not run"

    # 4. Verify tab:limit cell by cell.
    lim_rows = extract_table_rows(tex, "tab:limit")
    assert len(lim_rows) == len(hp["limit_roots"])
    for cells, lr in zip(lim_rows, hp["limit_roots"]):
        assert int(cells[0]) == lr["k"]
        assert abs(clean_num(cells[1]) - float(lr["bq_re"])) < 1e-7
        assert abs(clean_num(cells[2]) - float(lr["bq_im"])) < 1e-7
        assert abs(clean_num(cells[3]) - float(lr["gq_re"])) < 1e-7
        assert abs(clean_num(cells[4]) - float(lr["gq_im"])) < 1e-7

    # 5. Verify tab:lean verbatim against data/lean_audit.txt.
    audit_entries = []
    for line in lean_txt.splitlines():
        m1 = re.match(r"^'([^']+)' does not depend on any axioms$", line.strip())
        m2 = re.match(r"^'([^']+)' depends on axioms: (\[[^\]]+\])$", line.strip())
        if m1:
            audit_entries.append((m1.group(1), "none"))
        elif m2:
            audit_entries.append((m2.group(1), m2.group(2)))
    lean_rows = extract_table_rows(tex, "tab:lean")
    assert len(lean_rows) == len(audit_entries), f"{len(lean_rows)} != {len(audit_entries)}"
    for cells, (decl, ax) in zip(lean_rows, audit_entries):
        d_tex = cells[0].replace(r"\texttt{", "").replace("}", "").replace(r"\_", "_")
        a_tex = cells[1].replace(r"\texttt{", "").replace("}", "")
        assert d_tex == decl, f"Lean decl mismatch: {d_tex} != {decl}"
        assert a_tex == ax, f"Lean axioms mismatch for {decl}: {a_tex} != {ax}"

    # 6. Verify exact Wronskian integer values appear in main.tex.
    for cert in res["wronskian_certificates"]:
        raw = cert["W_t"]
        formatted = raw[0] + f"{int(raw[1:]):,}".replace(",", "{,}")
        assert formatted in tex, f"Missing exact Wronskian value {formatted} for {cert['name']}"

    print(f"check_tex_parity.py: ALL PARITY CHECKS PASSED ({len(lean_rows)} Lean decls, {len(bq_rows)} B_q rows, {len(gq_rows)} G_q rows, {len(lim_rows)} limit rows)")


if __name__ == "__main__":
    main()
