# Exact Size of Optimal Length-6 Ternary Single-Edit-Correcting Codes: $E_3(6,3) = 35$

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24592314.svg)](https://doi.org/10.5281/zenodo.24592314)
[![Lean 4.14.0](https://img.shields.io/badge/Lean-4.14.0-blue.svg)](lean-toolchain)
[![License: MIT](https://img.shields.io/badge/License-MIT-green.svg)](LICENSE)
[![Verify CI](https://github.com/XiaTiaoQAQ/ternary-edit-code-6-3-lean/actions/workflows/verify.yml/badge.svg)](https://github.com/XiaTiaoQAQ/ternary-edit-code-6-3-lean/actions/workflows/verify.yml)

**English** | [简体中文](README.zh-CN.md)

**Author:** Yifan Wang ([`@XiaTiaoQAQ`](https://github.com/XiaTiaoQAQ))  
**Date:** November 27, 2026  
**Zenodo Archive:** [10.5281/zenodo.24592315](https://doi.org/10.5281/zenodo.24592315) (`v1.0.0`) · [10.5281/zenodo.24592314](https://doi.org/10.5281/zenodo.24592314) (all versions)  
**Papers:** [English Manuscript (PDF)](paper/ternary-edit-6-en.pdf) ([LaTeX](paper/ternary-edit-6-en.tex)) · [Chinese Manuscript (PDF)](paper/ternary-edit-6-zh.pdf) ([LaTeX](paper/ternary-edit-6-zh.tex))

---

## Main Result

Let $E_3(n, d)$ denote the maximum number of codewords in a **fixed-length** ternary code over $\{0, 1, 2\}^n$ with minimum unit-cost Levenshtein (edit) distance at least $d$ (each insertion, deletion, or substitution costs $1$).

In both Sheridan Houghten's benchmark table ([Brock University](https://www.cosc.brocku.ca/~shoughten/ternaryedit.html), 2005–2006) and Abraham Yeung's updated bounds table ([abrahamyeung.com/edit-codes](https://abrahamyeung.com/edit-codes/), updated November 16, 2026), the entry $E_3(6, 3)$ remained open as **35–36**.

This repository establishes the exact unrestricted value **$E_3(6, 3) = 35$** via a complete **Lean 4.14.0 formal proof** ($6{,}665$ checked modules; `0 sorry`; `0` custom axioms) cross-verified by **three independent C++17 exhaustive search engines**, and derives two tightened upper bounds at lengths $7$ and $8$:

| Parameter | Prior Public Bounds (Houghten / Yeung) | Proved Here (Lean 4.14.0) | Main Lean Theorem |
| :---: | :---: | :---: | :--- |
| **$E_3(6, 3)$** | `35–36` | **`35` (exact)** | [`six_edit_distance_optimum`](formal/optimality/SixOptimum.lean) |
| **$E_3(7, 3)$** | `83–108` | **`83–105`** | [`seven_edit_upper`](formal/optimality/SixOptimum.lean) |
| **$E_3(8, 3)$** | `201–324` | **`201–315`** | [`eight_edit_upper`](formal/optimality/SixOptimum.lean) |

> **No symmetry restriction:** The proof quantifies over all finite subsets of $\{0,1,2\}^6$ (all $3^6 = 729$ words, $33{,}834$ conflict edges) without assuming alphabet symmetry, cyclic invariance, or reversal invariance of the code.

---

## Proof Architecture & Visual Overview

![Formal Proof and Cross-Verification Architecture](figures/proof_architecture.png)

![Tightened Bounds and Length-5 Catalog Scale](figures/bounds_and_search.png)

---

## Optimal 35-Word Codebook

Found without symmetry constraints or warm starts using OR-Tools CP-SAT (`37.194 s`) over all $729$ Boolean variables ([`code35.txt`](code35.txt), SHA-256 `cfffc78bd132140c7a58f431f7f82e5499f9dcb66f52d5c105df9ee590298b53`):

```text
000000  000111  001012  002220  010221  011020  011101
012112  020022  021202  022011  022100  100202  101121
102010  110012  111110  111222  112021  112200  120220
121000  121211  122122  200021  201200  202101  202212
210102  211011  212120  220010  221112  222002  222221
```

- **Pure-kernel Lean verification ([`Code35.lean`](Code35.lean)):** `exists_code35` verifies distinctness, length $6$, and pairwise disjoint single-edit balls using kernel `decide` (axioms: `propext`, `Quot.sound`). `three_edits_attained` exhibits `000000` and `000111` at exact edit distance $3$.
- **Distance spectrum over all $\binom{35}{2} = 595$ unordered pairs:**
  - Levenshtein distance $d = 3, 4, 5, 6$: **270, 211, 89, 25**
  - Hamming distance $d = 3, 4, 5, 6$: **192, 218, 113, 72**

![Structural Analysis of the 35-Word Optimal Code](figures/code35_analysis.png)

---

## Summary of the Upper-Bound Proof ($E_3(6,3) \le 35$)

1. **Prefix shortening & length-5 classification:** Partitioning any length-$6$ code $\mathcal{C}$ by its first symbol into $T_0, T_1, T_2 \subseteq \{0,1,2\}^5$ produces valid length-$5$ single-edit-correcting codes. Lean proves $E_3(4,3) \le 7$ ([`formal/Case4.lean`](formal/Case4.lean)) and $E_3(5,3) \le 15$ ([`formal/Case5.lean`](formal/Case5.lean)) purely in the kernel. Two independent C++ generators agree record-for-record on all labeled length-$5$ code counts:
   - $k = 12$: **45,325,712** · $k = 13$: **821,520** · $k = 14$: **5,628** · $k = 15$: **78** · $k = 16$: **0**.
2. **Leading class $\ge 14$ (pure Lean kernel):** Lean verifies complete coverage and completion bounds for all $78$ size-$15$ and $5{,}628$ size-$14$ prefix classes ($45{,}900$ leaf certificates), unconditionally establishing $E_3(6,3) \le 39$ purely in the kernel ([`formal/FifteenUpper.lean`](formal/FifteenUpper.lean), [`formal/FourteenUpper.lean`](formal/FourteenUpper.lean)).
3. **Leading class $= 13$:** Lean proves exact validity, completeness, and uniqueness of the $821{,}520$-entry size-$13$ catalog ([`formal/optimality/CatalogThirteenExact.lean`](formal/optimality/CatalogThirteenExact.lean)) and refutes both $(13,13,10)$ and $(13,12,11)$ ([`formal/optimality/HighGlobal.lean`](formal/optimality/HighGlobal.lean)). Two independent C++ search routes (`prefix.cpp`, `cells.cpp`) confirm `0` extensions.
4. **Balanced case $(12, 12, 12)$:** By word reversal, all three suffix classes must also have size $12$, and every first-vs-last endpoint cell has size $\le 6$ ([`formal/BalancedCell.lean`](formal/BalancedCell.lean)).
   - **Lean formal proof:** proves all $406$ feasible $3\times 3$ count matrices are covered by $80$ representatives ([`AllMatrixCoverage.lean`](formal/optimality/AllMatrixCoverage.lean)) and refutes all $80$ representatives ($199{,}608$ root cell seeds; [`FastBankSem.lean`](formal/optimality/FastBankSem.lean), [`AllMatrixBounds.lean`](formal/optimality/AllMatrixBounds.lean)).
   - **Three independent C++ cross-checks (all returning `0` solutions):**
     1. Count-matrix cell search (`cells.cpp`): $45{,}265{,}510$ `(T_0, matrix)` completions ($1.87 \times 10^9$ nodes).
     2. Unreduced per-column enumeration (`columns.cpp`): all $45{,}325{,}712$ raw labeled $T_0$ entries across $8$ shards.
     3. Directed-graph closed $3$-walk verifier (`row_edges.cpp`, `row_triangles.cpp`): $45{,}325{,}712$ vertices, **$146{,}724{,}338$ verified directed edges**, **$0$ closed $3$-walks** (with the reduction `balanced_implies_row_triangle` proved in pure-kernel Lean in [`RowTriangles.lean`](formal/optimality/RowTriangles.lean)).

---

## Trust Boundary & Axiom Audit

Full axiom reports are archived in [`formal/optimality/proof-report.txt`](formal/optimality/proof-report.txt). Across all $6{,}665$ compiled modules (and $10{,}197$ generated `.lean` files), there are **`0` `sorry`**, **`0` custom axioms**, and **`0` `unsafe`/`extern`/`implemented_by`** declarations.

| Theorem / Scope | Computation Mechanism | Lean Axioms |
| :--- | :--- | :--- |
| `exists_code35`, `three_edits_attained` (`Code35.lean`) | Pure kernel `decide` | `propext`, `Quot.sound` |
| `length_five_upper`, `no_36_with_fourteen`, `balanced_implies_row_triangle` | Pure kernel `decide` | `propext`, `Quot.sound` |
| `six_edit_distance_optimum`, `seven_edit_upper`, `eight_edit_upper` | Kernel + `native_decide` on large finite checks | `propext`, `Classical.choice`, `Quot.sound`, `Lean.ofReduceBool` |
| `both_accept_witness` (`SearchControls.lean`, positive control) | `native_decide` | `propext`, `Lean.ofReduceBool` |

Because the size-$13$ and balanced-$12$ finite checks rely on `native_decide` (`Lean.ofReduceBool`), the formal upper bound trusts the Lean 4.14.0 native compiler (an `--interpreter` mode is provided in `formal/optimality/verify.py` to run without compiling the shared-library accelerator). The three independent C++17 search implementations share no search code with Lean and independently confirm the same refutation.

---

## Quick Verification & Full Reproduction

### Prerequisites
- **Lean 4.14.0** (pinned in [`lean-toolchain`](lean-toolchain)):
  ```bash
  elan toolchain install leanprover/lean4:v4.14.0
  ```
- **Python 3.10+** (standard library only; `ortools` only needed if re-running `research.py find`)
- **C/C++17 compiler** (`clang++` or `g++` supporting `unsigned __int128`)

### 1. Fast witness check (~15 seconds)
Verifies `code35.txt` matches `Code35.lean`, checks all $595$ pairwise Levenshtein distances via DP, and runs Lean 4.14.0 pure-kernel checking on `Code35.lean`:
```bash
python3 research.py verify --lean lean
```

### 2. Replay pure-kernel Lean base theorems (lengths 4, 5, fixed-12, $\ge 14$ classes)
```bash
python3 formal/verify.py --scope core --workers 6    # fast core (lengths 4, 5, fixed-12)
python3 formal/verify.py --scope all  --workers 6    # all pure-kernel theorems (up to E_3(6,3) <= 39)
```

### 3. Replay full Lean 4.14.0 optimality proof (`SixOptimum.lean`)
Builds and checks all $6{,}665$ modules (~2.1 GiB temp directory) and audits all `#print axioms` outputs:
```bash
python3 formal/optimality/verify.py --workers 8 --work-dir /tmp/ternary-optimality
```

### 4. Replay independent C++17 upper-bound proofs
```bash
# Routes 1 & 2: matrix-guided cell search + unreduced column enumeration (~99 min w/ 4 workers on Apple M5 Pro)
python3 research.py upper --method both --workers 8 --work-dir /tmp/ternary-replay

# Route 3: 146.7M-edge directed-graph closed 3-walk verification for balanced (12,12,12)
python3 search/row_graph.py --workers 4 --work-dir /tmp/ternary-row-graph --catalog /tmp/ternary-replay/suffix-12.binary
```

### 5. Regenerate figures
```bash
uv run --with matplotlib --with numpy python3 scripts/generate_figures.py
```

---

## Repository Structure

```text
├── Code35.lean                  # Pure-kernel Lean 4.14.0 certificate for the 35-word code
├── code35.txt                   # Explicit 35-word codebook (leading zeros preserved)
├── lean-toolchain               # leanprover/lean4:v4.14.0
├── research.py                  # Witness verifier, CP-SAT finder, and dual-route C++ driver
├── results.json                 # Detailed run metrics, SHA-256 hashes, and shard counts
├── replay-summary.json          # Clean-room dual-route C++ replay summary
├── formal/                      # Pure-kernel Lean base proofs (lengths 4, 5, ≥14, fixed-12, double-6)
│   ├── verify.py                # Replayer for pure-kernel Lean theorems
│   └── optimality/              # Full optimality Lean 4.14.0 proof (SixOptimum.lean, verify.py, proof-report.txt)
├── search/                      # Independent C++17 verifiers (suffixes, prefix, cells, columns, row_edges/triangles)
├── paper/                       # English & Chinese LaTeX manuscripts and compiled PDFs
├── figures/                     # Publication-grade figures (PNG & vector PDF)
└── scripts/generate_figures.py  # Reproducible figure generation script
```

---

## Provenance & Citation

This work was directed and audited by Yifan Wang (`XiaTiaoQAQ`), with proof engineering, Lean 4 formalization, C++ verification code, and manuscript preparation assisted by AI coding agents (OpenAI Codex and Antigravity). It is published openly as a reproducible formal and computational proof prior to formal peer review.

```bibtex
@software{wang2026ternaryedit63,
  author       = {Yifan Wang},
  title        = {Exact Size of Optimal Length-6 Ternary Single-Edit-Correcting Codes: $E_3(6,3) = 35$},
  year         = {2026},
  month        = nov,
  version      = {v1.0.0},
  publisher    = {Zenodo},
  doi          = {10.5281/zenodo.24592315},
  url          = {https://doi.org/10.5281/zenodo.24592315}
}
```
