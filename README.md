# Unbounded Right-Half-Plane Roots of Ehrhart Polynomials of Edge Polytopes

Author: Lluis Eriksson

Companion verification package for the negative resolution of Question `q:leftplane` in
Matsui, Higashitani, Nagazawa, Ohsugi, and Hibi (*J. Algebraic Combin.* **34** (2011), 721-749; `arXiv:1003.5444v2`).

## Main Results

We study two explicit infinite families of connected simple graphs for all integers `q >= 2`:

- Clique-bowties `B_q = K_{q+1} v K_{q+1}` of order `d = 2q + 1` and polytope dimension `D = 2q` (smallest counterexample in our families: `B_5`, `d = 11`, `D = 10`, `|E| = 30`).
- Vertex-transitive, `(3q - 1)`-regular, `2q`-connected complements `G_q = K_{4q} \ (K_{q,q} + K_{q,q})` of order `d = 4q` and polytope dimension `D = 4q - 1` (counterexample at `G_6`, `d = 24`, `D = 23`, `|E| = 204`).

We prove analytically:
1. Exact independent-set facet descriptions for both polytopes (layer-cake Farkas proof).
2. Exact closed-form `h*`-polynomials for all `q >= 2`.
3. Uniform asymptotic limits `q^{-2z} i(P_{B_q}, z) -> (4^z - 4z) / Gamma(2z + 1)` and `q^{-2z} i(P_{G_q}, z) -> (16^z - 8z) / Gamma(2z + 1)` on compact subsets of `{Re(z) > 1}`, proving via Rouche's and Hurwitz's theorems that `sup Re(z) -> +infinity` and arbitrarily many roots lie in `{Re(z) > M}` for every `M > 0`.

## Verification Layers

- `scripts/verify_zero_float.py`: Exact integer and rational verification (AST-checked zero floating-point literals, zero `float()` calls, zero floating-point imports). Certifies `W_{B_5}(3) = -101501248020480 < 0`, `W_{B_6}(3) = -9944066824679909376 < 0`, and `W_{G_6}(1) < 0`, plus rational Routh first-column arrays, facet counts, `h*` nonnegativity, and Ehrhart positivity.
- `lean/EdgeStability.lean`: Pure-`Init` Lean 4.36.0 (`autoImplicit=false`, `warningAsError=true`, zero Mathlib, zero `sorry`, zero `native_decide`), re-checked by `leanchecker --fresh EdgeStability`. Audits 33 declarations (axioms subset of `{propext, Quot.sound}`; `Classical.choice` unused).
- `scripts/hp_check.py`: 160-digit `mpmath` high-precision numerical cross-check (not a proof of exactness).
- `scripts/check_tex_parity.py`: Parses real LaTeX table cells and verifies exact parity against `data/results.json`, `data/hp_results.json`, and `data/lean_audit.txt`.

## Reproduction

```bash
python scripts/verify_zero_float.py
python scripts/hp_check.py
pytest -W error
python scripts/check_tex_parity.py
sha256sum -c SHA256SUMS
cd lean && lake build && lake env lean AuditAxioms.lean && lake env leanchecker --fresh EdgeStability
```
