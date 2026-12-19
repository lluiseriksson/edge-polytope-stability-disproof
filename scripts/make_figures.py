"""Generate publication-quality matplotlib figures from data/hp_results.json."""

from __future__ import annotations

import json
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt


def main() -> None:
    hp = json.loads(Path("data/hp_results.json").read_text(encoding="utf-8"))
    out_dir = Path("figures")
    out_dir.mkdir(parents=True, exist_ok=True)

    plt.rcParams.update({
        "font.family": "serif",
        "font.size": 10,
        "axes.labelsize": 11,
        "axes.titlesize": 11,
        "legend.fontsize": 9,
        "figure.dpi": 150,
    })

    # Figure 1: max Re(z) vs order d for B_q and G_q.
    fig, ax = plt.subplots(figsize=(6.8, 4.1))
    bq_d = [r["order"] for r in hp["bq_roots"]]
    bq_re = [float(r["max_re"]) for r in hp["bq_roots"]]
    gq_d = [r["order"] for r in hp["gq_roots"]]
    gq_re = [float(r["max_re"]) for r in hp["gq_roots"]]

    ax.axhline(0.0, color="#333333", linewidth=1.0, linestyle="--", zorder=1, label="Stability boundary Re(z) = 0")
    ax.plot(bq_d, bq_re, "o-", color="#b22222", linewidth=1.8, markersize=5.2, label=r"$B_q = K_{q+1} \vee K_{q+1}$ ($d = 2q+1$)")
    ax.plot(gq_d, gq_re, "s-", color="#1f5a96", linewidth=1.8, markersize=5.0, label=r"$G_q = K_{4q} \setminus 2K_{q,q}$ ($d = 4q$, vertex-transitive)")
    ax.plot([9], [-0.001610], "D", color="#2d7a2d", markersize=6.5, zorder=5, label=r"Matsui et al. (2011), max over $d \leq 9$")

    ax.annotate(r"$B_5$ ($d=11$)" + "\n" + r"$+0.0489$", xy=(11, 0.048861), xytext=(14.5, -0.34),
                arrowprops=dict(arrowstyle="->", color="#b22222", lw=0.9), fontsize=8.5, color="#b22222")
    ax.annotate(r"$G_6$ ($d=24$)" + "\n" + r"$+0.0438$", xy=(24, 0.043791), xytext=(28, -0.34),
                arrowprops=dict(arrowstyle="->", color="#1f5a96", lw=0.9), fontsize=8.5, color="#1f5a96")

    ax.set_xlabel("Graph order $d = |V(G)|$")
    ax.set_ylabel(r"$\max\{\operatorname{Re}(z) : i(\mathcal{P}_G, z) = 0\}$")
    ax.set_xlim(3, 83)
    ax.set_ylim(-1.12, 1.18)
    ax.grid(True, linestyle=":", alpha=0.55)
    ax.legend(loc="lower right", frameon=True, framealpha=0.95)
    fig.tight_layout()
    fig.savefig(out_dir / "root_trajectory.pdf")
    plt.close(fig)

    # Figure 2: Complex-plane roots of B_5 (d=11, D=10) and G_6 (d=24, D=23).
    fig, axes = plt.subplots(1, 2, figsize=(7.6, 3.6))
    for ax, family, key, q_val, title in [
        (axes[0], "bq_roots", "B_5", 5, r"$B_5 = K_6 \vee K_6$ ($d=11$, $D=10$)"),
        (axes[1], "gq_roots", "G_6", 6, r"$G_6 = K_{24} \setminus 2K_{6,6}$ ($d=24$, $D=23$)"),
    ]:
        rec = [r for r in hp[family] if r["q"] == q_val][0]
        pts = [(float(x), float(y)) for x, y in rec["all_roots"]]
        lhp = [p for p in pts if p[0] <= 0]
        rhp = [p for p in pts if p[0] > 0]
        ax.axvline(0.0, color="#333333", linewidth=1.0, linestyle="--")
        ax.axhline(0.0, color="#aaaaaa", linewidth=0.6)
        ax.scatter([p[0] for p in lhp], [p[1] for p in lhp], s=26, color="#1f5a96", zorder=3, label=r"$\operatorname{Re}(z) < 0$")
        ax.scatter([p[0] for p in rhp], [p[1] for p in rhp], s=44, color="#b22222", marker="x", linewidths=1.8, zorder=4, label=r"$\operatorname{Re}(z) > 0$")
        ax.set_title(title)
        ax.set_xlabel(r"$\operatorname{Re}(z)$")
        ax.set_ylabel(r"$\operatorname{Im}(z)$")
        ax.grid(True, linestyle=":", alpha=0.5)
        ax.legend(loc="upper left", fontsize=8, frameon=True)
    fig.tight_layout()
    fig.savefig(out_dir / "complex_roots_B5_G6.pdf")
    plt.close(fig)
    print("make_figures.py: generated root_trajectory.pdf and complex_roots_B5_G6.pdf")


if __name__ == "__main__":
    main()
