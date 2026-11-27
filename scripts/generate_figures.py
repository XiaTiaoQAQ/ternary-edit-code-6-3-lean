"""Generate publication-grade figures for E_3(6,3) = 35 from repository data."""

from collections import Counter
import itertools
from pathlib import Path
import matplotlib.pyplot as plt
import matplotlib.patches as mpatches
from matplotlib.patches import FancyBboxPatch, FancyArrowPatch
import numpy as np

ROOT = Path(__file__).resolve().parent.parent
FIG_DIR = ROOT / "figures"
FIG_DIR.mkdir(parents=True, exist_ok=True)

# Clean academic typography & palette
plt.rcParams.update({
    "font.family": "DejaVu Sans",
    "font.size": 10,
    "axes.titlesize": 11.5,
    "axes.titleweight": "bold",
    "axes.labelsize": 10,
    "axes.edgecolor": "#334155",
    "axes.linewidth": 0.9,
    "xtick.color": "#334155",
    "ytick.color": "#334155",
    "figure.facecolor": "white",
    "axes.facecolor": "white",
    "savefig.dpi": 300,
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
})

NAVY = "#1B365D"
TEAL = "#0F766E"
CORAL = "#C84B31"
AMBER = "#D97706"
SLATE = "#475569"
LIGHT_BG = "#F8FAFC"
MINT_BG = "#ECFDF5"
BLUE_BG = "#EFF6FF"
AMBER_BG = "#FFFBEB"
ROSE_BG = "#FEF2F2"


def levenshtein(a: str, b: str) -> int:
    dp = list(range(len(b) + 1))
    for i, ca in enumerate(a, 1):
        prev = dp[0]
        dp[0] = i
        for j, cb in enumerate(b, 1):
            cur = dp[j]
            dp[j] = min(dp[j] + 1, dp[j - 1] + 1, prev + (0 if ca == cb else 1))
            prev = cur
    return dp[-1]


def one_edit_outputs(w: str) -> set[str]:
    res = {w}
    for i in range(len(w)):
        res.add(w[:i] + w[i + 1:])
        for a in "012":
            res.add(w[:i] + a + w[i + 1:])
    for i in range(len(w) + 1):
        for a in "012":
            res.add(w[:i] + a + w[i:])
    return res


def compute_exact_data():
    code35 = (ROOT / "code35.txt").read_text().split()
    assert len(code35) == 35
    words = ["".join(p) for p in itertools.product("012", repeat=6)]

    owners: dict[str, list[int]] = {}
    for idx, w in enumerate(words):
        for r in one_edit_outputs(w):
            owners.setdefault(r, []).append(idx)

    adj = [set() for _ in words]
    for srcs in owners.values():
        for i in range(len(srcs)):
            for j in range(i + 1, len(srcs)):
                u, v = srcs[i], srcs[j]
                adj[u].add(v)
                adj[v].add(u)

    edges = sum(len(s) for s in adj) // 2
    assert edges == 33834

    code_set = set(code35)
    all_degs = [len(adj[i]) for i in range(len(words))]
    code_degs = [len(adj[i]) for i, w in enumerate(words) if w in code_set]

    lev_hist = Counter(levenshtein(a, b) for a, b in itertools.combinations(code35, 2))
    ham_hist = Counter(sum(x != y for x, y in zip(a, b)) for a, b in itertools.combinations(code35, 2))
    matrix = np.array([[sum(w[0] == a and w[-1] == b for w in code35) for b in "012"] for a in "012"])

    return {
        "code35": code35,
        "all_degs": all_degs,
        "code_degs": code_degs,
        "lev_hist": lev_hist,
        "ham_hist": ham_hist,
        "matrix": matrix,
    }


def draw_box(ax, x, y, w, h, title, body, fc, ec, title_color=NAVY, title_size=9.5, body_size=8.2):
    patch = FancyBboxPatch(
        (x, y), w, h,
        boxstyle="round,pad=0.012,rounding_size=0.018",
        facecolor=fc, edgecolor=ec, linewidth=1.4, zorder=3
    )
    ax.add_patch(patch)
    if body:
        ax.text(x + w / 2, y + h * 0.72, title, ha="center", va="center",
                fontsize=title_size, fontweight="bold", color=title_color, zorder=4)
        ax.text(x + w / 2, y + h * 0.31, body, ha="center", va="center",
                fontsize=body_size, color="#1E293B", linespacing=1.28, zorder=4)
    else:
        ax.text(x + w / 2, y + h / 2, title, ha="center", va="center",
                fontsize=title_size, fontweight="bold", color=title_color, zorder=4)


def draw_arrow(ax, p1, p2, color="#475569", style="-|>", rad=0.0, lw=1.35):
    arr = FancyArrowPatch(
        p1, p2,
        arrowstyle=style, mutation_scale=12,
        color=color, linewidth=lw,
        connectionstyle=f"arc3,rad={rad}", zorder=2
    )
    ax.add_patch(arr)


def make_proof_architecture():
    fig, ax = plt.subplots(figsize=(11.6, 6.9))
    ax.set_xlim(0, 1)
    ax.set_ylim(0, 1)
    ax.axis("off")

    # Header
    ax.text(0.5, 0.965, r"Formal Proof & Cross-Verification Architecture for $E_3(6,3) = 35$",
            ha="center", va="center", fontsize=13.5, fontweight="bold", color=NAVY)
    ax.text(0.5, 0.927,
            "Unrestricted ternary length-6 codes (729 words, 33,834 conflict edges; unit-cost Levenshtein distance ≥ 3)",
            ha="center", va="center", fontsize=9.3, color=SLATE)

    # LEFT COLUMN: LOWER BOUND
    draw_box(ax, 0.02, 0.745, 0.255, 0.135,
             "Lower Bound: 35-Word Code",
             "Unrestricted CP-SAT (OR-Tools)\n729 vars, 0 symmetry constraints\n595 pairs: min edit dist = 3",
             MINT_BG, TEAL, title_color=TEAL, title_size=9.3, body_size=8.0)

    draw_box(ax, 0.02, 0.485, 0.255, 0.185,
             "Lean Pure-Kernel Witness",
             "Code35.lean (exists_code35)\nPure kernel decide — NO native_decide\nAxioms: propext, Quot.sound\n+ three_edits_attained witness",
             MINT_BG, TEAL, title_color=TEAL, title_size=9.3, body_size=7.9)

    draw_box(ax, 0.02, 0.235, 0.255, 0.165,
             "Positive Controls",
             "SearchControls.lean + 4 C++ entries\nBoth Lean & C++ upper-bound\nengines retain the 35-word code",
             LIGHT_BG, SLATE, title_color=SLATE, title_size=9.3, body_size=7.9)

    # RIGHT AREA: UPPER BOUND
    draw_box(ax, 0.315, 0.745, 0.665, 0.135,
             "Upper Bound Reduction: Prefix Shortening  (Assume |C| = 36)",
             "Partition C by first symbol into T₀, T₁, T₂ ⊂ Σ⁵  •  Lean pure-kernel bounds: E₃(4,3) ≤ 7, E₃(5,3) ≤ 15\n"
             "Exact labeled Σ⁵ catalogs (2 generators match): k=15: 78 | k=14: 5,628 | k=13: 821,520 | k=12: 45,325,712",
             BLUE_BG, NAVY, title_color=NAVY, title_size=9.4, body_size=7.7)

    # Three exhaustive branches (with generous gaps between boxes)
    draw_box(ax, 0.315, 0.455, 0.205, 0.225,
             "Case 1: max |Tₐ| ≥ 14",
             "78 (k=15) & 5,628 (k=14)\n45,900 integer cover\nleaf certificates\n\nLean: pure kernel decide\n(FourteenUpper.lean)",
             MINT_BG, TEAL, title_color=TEAL, title_size=9.1, body_size=7.7)

    draw_box(ax, 0.545, 0.455, 0.205, 0.225,
             "Case 2: max |Tₐ| = 13",
             "Profiles (13,13,10) & (13,12,11)\n821,520 catalog proved\nexact & complete in Lean\n\nLean: native_decide\n+ 2 independent C++ routes",
             AMBER_BG, AMBER, title_color="#92400E", title_size=9.1, body_size=7.7)

    draw_box(ax, 0.775, 0.455, 0.205, 0.225,
             "Case 3: (12, 12, 12)",
             "Reversal ⇒ col sums (12,12,12)\n406 count matrices → 80 reps\n199,608 root cell seeds\n\nLean: native_decide\n+ 3 independent C++ routes*",
             ROSE_BG, CORAL, title_color="#991B1B", title_size=9.1, body_size=7.7)

    # Extra callout for 3 C++ routes (3 compact lines so zero border overflow)
    draw_box(ax, 0.315, 0.235, 0.665, 0.165,
             "Independent Cross-Verification Layer (Zero Shared Search Code with Lean)",
             "• Route A (Cells): 45,265,510 matrix-guided cell completions (0 extensions)\n"
             "• Route B (Columns): all 45,325,712 raw labeled T₀ across 8 shards (0 extensions)\n"
             "• Route C* (Directed 3-Walks): 146,724,338 verified edges → 0 closed 3-walks (RowTriangles.lean)",
             LIGHT_BG, "#64748B", title_color=NAVY, title_size=9.2, body_size=7.8)

    # Final theorem box & Corollaries
    draw_box(ax, 0.05, 0.035, 0.555, 0.135,
             "Main Lean 4.14.0 Theorem: six_edit_distance_optimum",
             "E₃(6, 3) = 35  (6,665 verified modules; 0 sorry; 0 custom axioms)\n"
             "Axioms: [propext, Classical.choice, Quot.sound, Lean.ofReduceBool]",
             "#1B365D", NAVY, title_color="white", title_size=10.1, body_size=8.3)
    ax.texts[-1].set_color("#E2E8F0")

    draw_box(ax, 0.655, 0.035, 0.325, 0.135,
             "Immediate Corollaries (Lean)",
             "By E₃(n+1, 3) ≤ 3·E₃(n, 3):\nE₃(7, 3) ≤ 105  (prev. 108)\nE₃(8, 3) ≤ 315  (prev. 324)",
             BLUE_BG, NAVY, title_color=NAVY, title_size=9.4, body_size=8.3)

    # Clean non-overlapping arrows
    draw_arrow(ax, (0.1475, 0.745), (0.1475, 0.672), TEAL)
    # Dashed arrow from Witness to Positive Controls
    arr_ctrl = FancyArrowPatch((0.1475, 0.485), (0.1475, 0.402), arrowstyle="-|>",
                               mutation_scale=11, color=SLATE, linewidth=1.2, linestyle="--", zorder=2)
    ax.add_patch(arr_ctrl)
    # Clean elbow arrow from Witness right edge down into Main Theorem
    ax.plot([0.275, 0.295, 0.295], [0.555, 0.555, 0.172], color=TEAL, lw=1.45, zorder=2)
    draw_arrow(ax, (0.295, 0.195), (0.295, 0.170), TEAL, lw=1.45)

    draw_arrow(ax, (0.418, 0.745), (0.418, 0.682), NAVY)
    draw_arrow(ax, (0.648, 0.745), (0.648, 0.682), NAVY)
    draw_arrow(ax, (0.878, 0.745), (0.878, 0.682), NAVY)

    draw_arrow(ax, (0.418, 0.455), (0.418, 0.402), "#64748B")
    draw_arrow(ax, (0.648, 0.455), (0.648, 0.402), "#64748B")
    draw_arrow(ax, (0.878, 0.455), (0.878, 0.402), "#64748B")

    draw_arrow(ax, (0.50, 0.235), (0.44, 0.172), NAVY, lw=1.45)
    draw_arrow(ax, (0.605, 0.102), (0.655, 0.102), NAVY, lw=1.65)

    plt.tight_layout(pad=0.25)
    for ext in ("png", "pdf"):
        fig.savefig(FIG_DIR / f"proof_architecture.{ext}", bbox_inches="tight")
    plt.close(fig)


def make_code35_analysis(data):
    fig, axes = plt.subplots(1, 3, figsize=(13.5, 4.3), gridspec_kw={"width_ratios": [1.18, 0.92, 1.18]})

    # Panel A: Levenshtein vs Hamming Pairwise Distance Histogram
    ax = axes[0]
    ds = np.array([3, 4, 5, 6])
    lev_vals = [data["lev_hist"][d] for d in ds]
    ham_vals = [data["ham_hist"][d] for d in ds]
    w = 0.36
    b1 = ax.bar(ds - w / 2, lev_vals, width=w, color=NAVY, label="Levenshtein $d_L$", zorder=3)
    b2 = ax.bar(ds + w / 2, ham_vals, width=w, color=TEAL, alpha=0.84, label="Hamming $d_H$", zorder=3)
    for bars in (b1, b2):
        for bar in bars:
            h = bar.get_height()
            ax.text(bar.get_x() + bar.get_width() / 2, h + 6, f"{int(h)}",
                    ha="center", va="bottom", fontsize=8.3, fontweight="bold", color="#1E293B")
    ax.axvspan(1.75, 2.52, color="#FEE2E2", alpha=0.45, zorder=1)
    ax.axvline(2.52, color=CORAL, linestyle="--", linewidth=1.3, zorder=2)
    ax.text(2.13, 180, "Forbidden\n($d_L \\leq 2$)\n0 pairs", color=CORAL, fontsize=8.2,
            ha="center", va="center", fontweight="bold")
    ax.set_xticks(ds)
    ax.set_xlim(1.75, 6.6)
    ax.set_ylim(0, 315)
    ax.set_xlabel("Pairwise Distance $d$")
    ax.set_ylabel("Number of Unordered Pairs (of 595)")
    ax.set_title("(a) Distance Spectrum of Optimal 35-Word Code")
    ax.grid(axis="y", linestyle=":", alpha=0.5, zorder=0)
    ax.legend(frameon=True, facecolor="white", edgecolor="#CBD5E1", fontsize=8.5, loc="upper right")
    ax.spines["top"].set_visible(False)
    ax.spines["right"].set_visible(False)

    # Panel B: 3x3 First-vs-Last Symbol Heatmap (column labels on top, sums on bottom/right)
    ax = axes[1]
    mat = data["matrix"]
    ax.imshow(mat, cmap="YlGnBu", vmin=2.2, vmax=5.5, aspect="equal")
    for i in range(3):
        for j in range(3):
            val = mat[i, j]
            color = "white" if val >= 4.5 else "#0F172A"
            ax.text(j, i, f"{val}", ha="center", va="center",
                    fontsize=13.5, fontweight="bold", color=color)
    row_sums = mat.sum(axis=1)
    col_sums = mat.sum(axis=0)
    for i, s in enumerate(row_sums):
        ax.text(2.65, i, f"Σ={s}", ha="left", va="center", fontsize=8.9, fontweight="bold", color=NAVY)
    for j, s in enumerate(col_sums):
        ax.text(j, 2.68, f"Σ={s}", ha="center", va="top", fontsize=8.9, fontweight="bold", color=NAVY)

    ax.xaxis.tick_top()
    ax.xaxis.set_label_position("top")
    ax.set_xticks([0, 1, 2])
    ax.set_yticks([0, 1, 2])
    ax.set_xticklabels(["0", "1", "2"], fontweight="bold")
    ax.set_yticklabels(["0", "1", "2"], fontweight="bold")
    ax.set_xlim(-0.5, 3.22)
    ax.set_ylim(3.02, -0.5)
    ax.set_xlabel("Last Symbol $b$", labelpad=6)
    ax.set_ylabel("First Symbol $a$")
    ax.set_title("(b) Endpoint Matrix $M_{ab}$ (Total = 35)", pad=12)
    for spine in ax.spines.values():
        spine.set_visible(False)
    for x in (-0.5, 0.5, 1.5, 2.5):
        ax.plot([x, x], [-0.5, 2.5], color="white", lw=1.8)
        ax.plot([-0.5, 2.5], [x, x], color="white", lw=1.8)

    # Panel C: Conflict Graph Degree Distribution (extra headroom so legend sits in white space)
    ax = axes[2]
    all_degs = np.array(data["all_degs"])
    code_degs = np.array(data["code_degs"])
    bins = np.arange(70, 116, 2)
    ax.hist(all_degs, bins=bins, color="#94A3B8", alpha=0.55, edgecolor="white",
            label=f"All 729 words (μ = {all_degs.mean():.1f})", zorder=2)
    ax2 = ax.twinx()
    ax2.hist(code_degs, bins=bins, color=CORAL, alpha=0.80, edgecolor="white", width=1.35,
             label=f"Optimal 35 codewords (μ = {code_degs.mean():.1f})", zorder=3)
    ax.set_xlabel("Vertex Degree in Conflict Graph $G_6$")
    ax.set_ylabel("All 729 Vertices (Count)", color=SLATE)
    ax2.set_ylabel("Selected 35 Codewords (Count)", color=CORAL)
    ax2.tick_params(axis="y", colors=CORAL)
    ax.set_ylim(0, 148)
    ax2.set_ylim(0, 10.5)
    ax.set_title("(c) Conflict-Graph Degrees (33,834 Edges)")
    ax.grid(axis="y", linestyle=":", alpha=0.45, zorder=0)
    ax.spines["top"].set_visible(False)
    ax2.spines["top"].set_visible(False)
    h1, l1 = ax.get_legend_handles_labels()
    h2, l2 = ax2.get_legend_handles_labels()
    ax.legend(h1 + h2, l1 + l2, frameon=True, facecolor="white", edgecolor="#CBD5E1",
              fontsize=8.1, loc="upper left")

    plt.tight_layout(w_pad=2.1)
    for ext in ("png", "pdf"):
        fig.savefig(FIG_DIR / f"code35_analysis.{ext}", bbox_inches="tight")
    plt.close(fig)


def make_bounds_and_search():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(12.6, 4.5), gridspec_kw={"width_ratios": [1.08, 1.05]})

    # Panel A: Bounds on E_3(n, 3) for n = 1..8 (continuous curve from n=1..6!)
    ns = np.array([1, 2, 3, 4, 5, 6, 7, 8])
    lowers = np.array([1, 1, 3, 7, 15, 35, 83, 201])
    prev_uppers = np.array([1, 1, 3, 7, 15, 36, 108, 324])
    new_uppers = np.array([1, 1, 3, 7, 15, 35, 105, 315])

    ax1.fill_between(ns[5:], lowers[5:], prev_uppers[5:], color="#FECACA", alpha=0.42,
                     label="Prior upper-bound gap (Houghten / Yeung)")
    ax1.fill_between(ns[5:], lowers[5:], new_uppers[5:], color="#CCFBF1", alpha=0.58,
                     label="Remaining gap after this work")

    ax1.plot(ns[:6], lowers[:6], "o-", color=NAVY, lw=2.0, ms=6, label="Exact values ($n \\leq 6$)", zorder=4)
    ax1.plot(ns[5:], prev_uppers[5:], "s--", color=CORAL, lw=1.6, ms=5.5, label="Prior upper bound", zorder=4)
    ax1.plot(ns[5:], new_uppers[5:], "^-", color=TEAL, lw=2.1, ms=6.5, label="New upper bound (this work)", zorder=5)
    ax1.plot(ns[5:], lowers[5:], "o-", color=NAVY, lw=1.8, ms=5.5, label="Known lower bound ($n \\geq 7$)", zorder=5)

    ax1.scatter([6], [35], s=115, color=TEAL, edgecolor=NAVY, linewidth=1.6, zorder=6)
    ax1.annotate("Exact: $E_3(6,3)=35$\n(closed 35–36 gap)",
                 xy=(6, 35), xytext=(2.85, 62),
                 fontsize=8.6, fontweight="bold", color=TEAL,
                 bbox=dict(boxstyle="round,pad=0.32", fc=MINT_BG, ec=TEAL, lw=1.0),
                 arrowprops=dict(arrowstyle="->", color=TEAL, lw=1.3))
    ax1.annotate("108 → 105", xy=(7, 105), xytext=(5.55, 165),
                 fontsize=8.4, fontweight="bold", color=NAVY,
                 arrowprops=dict(arrowstyle="->", color=NAVY, lw=1.1))
    ax1.annotate("324 → 315", xy=(8, 315), xytext=(6.4, 440),
                 fontsize=8.4, fontweight="bold", color=NAVY,
                 arrowprops=dict(arrowstyle="->", color=NAVY, lw=1.1))

    ax1.set_yscale("log")
    ax1.set_xticks(ns)
    ax1.set_xlim(0.7, 8.35)
    ax1.set_ylim(0.72, 680)
    ax1.set_xlabel("Codeword Length $n$")
    ax1.set_ylabel("Maximum Code Size $E_3(n, 3)$ (log scale)")
    ax1.set_title("(a) Tightened Bounds for Fixed-Length Ternary Edit Codes")
    ax1.grid(True, which="major", linestyle=":", alpha=0.5)
    ax1.legend(frameon=True, facecolor="white", edgecolor="#CBD5E1", fontsize=7.6, loc="lower right")
    ax1.spines["top"].set_visible(False)
    ax1.spines["right"].set_visible(False)

    # Panel B: Length-5 Catalog Scale & Verification Coverage
    labels = ["k = 15\n(Pure Kernel)", "k = 14\n(Pure Kernel)", "k = 13\n(native_decide\n+ 2 C++ routes)",
              "k = 12\n(native_decide\n+ 3 C++ routes)"]
    counts = [78, 5628, 821520, 45325712]
    colors = [TEAL, TEAL, AMBER, CORAL]
    y_pos = np.arange(len(labels))

    bars = ax2.barh(y_pos, counts, color=colors, height=0.56, alpha=0.88, zorder=3)
    ax2.set_xscale("log")
    ax2.set_xlim(10, 4e10)
    ax2.set_yticks(y_pos)
    ax2.set_yticklabels(labels, fontsize=8.8)
    ax2.invert_yaxis()
    ax2.set_xlabel("Distinct Labeled Length-5 Suffix Codes (log scale)")
    ax2.set_title("(b) Exhaustive Length-5 Catalog & Proof Tiers (k = 16: 0)")
    ax2.grid(axis="x", which="major", linestyle=":", alpha=0.5, zorder=0)

    notes = [
        "78  (0 ext.)",
        "5,628  (45,900 leaves)",
        "821,520  (all proved exact)",
        "45,325,712  (146.7M edges)",
    ]
    for bar, note in zip(bars, notes):
        w_val = bar.get_width()
        ax2.text(w_val * 1.35, bar.get_y() + bar.get_height() / 2, note,
                 ha="left", va="center", fontsize=8.2, fontweight="bold", color="#1E293B")

    ax2.spines["top"].set_visible(False)
    ax2.spines["right"].set_visible(False)

    plt.tight_layout(w_pad=2.2)
    for ext in ("png", "pdf"):
        fig.savefig(FIG_DIR / f"bounds_and_search.{ext}", bbox_inches="tight")
    plt.close(fig)


def main():
    data = compute_exact_data()
    make_proof_architecture()
    make_code35_analysis(data)
    make_bounds_and_search()
    print("Generated figures in", FIG_DIR)


if __name__ == "__main__":
    main()
