# 长度 6 的三元单编辑纠错码精确值：$E_3(6,3) = 35$

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24592314.svg)](https://doi.org/10.5281/zenodo.24592314)
[![Lean 4.14.0](https://img.shields.io/badge/Lean-4.14.0-blue.svg)](lean-toolchain)
[![License: MIT](https://img.shields.io/badge/License-MIT-green.svg)](LICENSE)
[![Verify CI](https://github.com/XiaTiaoQAQ/ternary-edit-code-6-3-lean/actions/workflows/verify.yml/badge.svg)](https://github.com/XiaTiaoQAQ/ternary-edit-code-6-3-lean/actions/workflows/verify.yml)

[English](README.md) | **简体中文**

**作者：** 王逸凡（GitHub：[`@XiaTiaoQAQ`](https://github.com/XiaTiaoQAQ)）  
**日期：** 2026 年 11 月 27 日  
**Zenodo 永久存档：** [10.5281/zenodo.24592315](https://doi.org/10.5281/zenodo.24592315)（`v1.0.0`） · [10.5281/zenodo.24592314](https://doi.org/10.5281/zenodo.24592314)（所有版本）  
**研究论文：** [中文版 PDF](paper/ternary-edit-6-zh.pdf)（[LaTeX 源稿](paper/ternary-edit-6-zh.tex)） · [英文版 PDF](paper/ternary-edit-6-en.pdf)（[LaTeX 源稿](paper/ternary-edit-6-en.tex)）

---

## 核心结论

设 $E_3(n, d)$ 表示字母表 $\{0, 1, 2\}$ 上、**固定长度**为 $n$、任意两码字单位代价 Levenshtein 编辑距离（插入、删除、替换各计 1）至少为 $d$ 的最大码字数。

在 Sheridan Houghten 维护的经典码表（[Brock University](https://www.cosc.brocku.ca/~shoughten/ternaryedit.html)，2005–2006）以及 Abraham Yeung 更新的在线码表（[abrahamyeung.com/edit-codes](https://abrahamyeung.com/edit-codes/)，2026 年 11 月 16 日更新）中，$E_3(6, 3)$ 长期停留在区间 **35–36**。

本仓库在**不施加任何对称性假设**的条件下，给出 **$E_3(6, 3) = 35$** 的完整 **Lean 4.14.0 形式化证明**（共 6,665 个通过检查的模块，0 `sorry`，0 自定义公理），并辅以 **三套独立 C++17 穷举程序** 交叉复核，同时推出长度 7 与 8 的更紧上界：

| 参数 | 既有公开码表（Houghten / Yeung） | 本文证明（Lean 4.14.0） | 对应 Lean 主定理 |
| :---: | :---: | :---: | :--- |
| **$E_3(6, 3)$** | `35–36` | **`35`（精确值）** | [`six_edit_distance_optimum`](formal/optimality/SixOptimum.lean) |
| **$E_3(7, 3)$** | `83–108` | **`83–105`** | [`seven_edit_upper`](formal/optimality/SixOptimum.lean) |
| **$E_3(8, 3)$** | `201–324` | **`201–315`** | [`eight_edit_upper`](formal/optimality/SixOptimum.lean) |

---

## 证明架构与数据可视化

![完整形式化证明与交叉复核架构](figures/proof_architecture.png)

![定长三元单编辑码界推进与五位后缀码本规模](figures/bounds_and_search.png)

---

## 达到最优值的 35 词码本

在全部 729 个六位串（33,834 条冲突边）上无对称限制、无初始解地用 OR-Tools CP-SAT 求解得到（用时 37.194 秒，详见 [`code35.txt`](code35.txt)，SHA-256 `cfffc78bd132140c7a58f431f7f82e5499f9dcb66f52d5c105df9ee590298b53`）：

```text
000000  000111  001012  002220  010221  011020  011101
012112  020022  021202  022011  022100  100202  101121
102010  110012  111110  111222  112021  112200  120220
121000  121211  122122  200021  201200  202101  202212
210102  211011  212120  220010  221112  222002  222221
```

- **Lean 纯内核验证（[`Code35.lean`](Code35.lean)）：** `exists_code35` 通过内核 `decide` 验证 35 词互异、长度均为 6 且单编辑球两两不交（公理仅含 `propext`、`Quot.sound`）；`three_edits_attained` 给出 `000000` 与 `000111` 恰需 3 次编辑的显式路径。
- **全部 595 对无序词对距离分布：**
  - Levenshtein 编辑距离 $d = 3, 4, 5, 6$：**270, 211, 89, 25**
  - Hamming 距离 $d = 3, 4, 5, 6$：**192, 218, 113, 72**

![35 词最优码本结构与冲突图度数分析](figures/code35_analysis.png)

---

## 上界证明（排除 36 词）与信任边界

1. **按首符号缩短与五位完备分类**：Lean 纯内核证明 $E_3(4,3) \le 7$（[`formal/Case4.lean`](formal/Case4.lean)）与 $E_3(5,3) \le 15$（[`formal/Case5.lean`](formal/Case5.lean)）。两套独立枚举程序逐条核对得到全部带标号五位码本计数：$k=12$ 为 **45,325,712**、$k=13$ 为 **821,520**、$k=14$ 为 **5,628**、$k=15$ 为 **78**、$k=16$ 为 **0**。
2. **最大首类 $\ge 14$（Lean 纯内核）**：Lean 纯内核验证全部 78 份 15 词与 5,628 份 14 词首类及其 45,900 份叶证书，无条件将纯内核上界压至 39（[`formal/FifteenUpper.lean`](formal/FifteenUpper.lean)、[`formal/FourteenUpper.lean`](formal/FourteenUpper.lean)）。
3. **最大首类 $= 13$**：Lean 形式化证明 821,520 份五位 13 词清单的合法性、完备性与唯一性，并排除 $(13,13,10)$ 与 $(13,12,11)$（[`CatalogThirteenExact.lean`](formal/optimality/CatalogThirteenExact.lean)、[`HighGlobal.lean`](formal/optimality/HighGlobal.lean)），两套 C++ 搜索均独立返回 0 解。
4. **首尾均衡情形 $(12,12,12)$**：
   - **Lean 证明**：证明全部 406 张可行 $3\times 3$ 计数表由 80 张代表表覆盖，并形式化排除全部 80 张代表表（199,608 个初选格种子；[`AllMatrixCoverage.lean`](formal/optimality/AllMatrixCoverage.lean)、[`FastBankSem.lean`](formal/optimality/FastBankSem.lean)、[`AllMatrixBounds.lean`](formal/optimality/AllMatrixBounds.lean)）。
   - **三套独立 C++ 复核（全部 0 解）**：① 计数表按格补全（45,265,510 次检验）；② 全量 45,325,712 份无归约按列枚举（8 分片）；③ 有向图三步闭游走核验（45,325,712 顶点、**146,724,338** 条核验有向边、**0** 条闭游走，归约引理 [`RowTriangles.lean`](formal/optimality/RowTriangles.lean) 已过 Lean 纯内核）。

**信任范围披露：** 全部 6,665 个模块中含 `0 sorry`、`0` 自定义公理。35 词下界与 $\ge 14$ 分支采用纯内核 `decide`；13 词与均衡 12 词的大规模有限判定使用 `native_decide`，因此主定理 [`six_edit_distance_optimum`](formal/optimality/SixOptimum.lean) 依赖 `[propext, Classical.choice, Quot.sound, Lean.ofReduceBool]`（信任 Lean 4.14.0 原生编译器；详见 [`proof-report.txt`](formal/optimality/proof-report.txt)）。此外 [`SearchControls.lean`](formal/optimality/SearchControls.lean) 验证两套上界搜索均正确接受已知的 35 词码本作为正例。

---

## 快速验证与完整复现

```bash
# 安装固定版本 Lean 4.14.0
elan toolchain install leanprover/lean4:v4.14.0

# 1. 快速核验 35 词码本与 Lean 纯内核证书（约 15 秒）
python3 research.py verify --lean lean

# 2. 重放 Lean 纯内核基础定理（4 位、5 位、固定 12 词及 >=14 首类）
python3 formal/verify.py --scope core --workers 6
python3 formal/verify.py --scope all  --workers 6

# 3. 完整重建 Lean 4.14.0 最优性证明（6,665 个模块，约 2.1 GiB 临时空间）
python3 formal/optimality/verify.py --workers 8 --work-dir /tmp/ternary-optimality

# 4. 独立复现三套 C++17 穷举程序
python3 research.py upper --method both --workers 8 --work-dir /tmp/ternary-replay
python3 search/row_graph.py --workers 4 --work-dir /tmp/ternary-row-graph --catalog /tmp/ternary-replay/suffix-12.binary

# 5. 重新生成全部配图
uv run --with matplotlib --with numpy python3 scripts/generate_figures.py
```

---

## 致谢与 AI 辅助声明

本研究由王逸凡（`XiaTiaoQAQ`）主导并独立审校，过程中的选题筛选、Lean 4 形式化实现、C++ 独立复核与论文排版借助了 AI 编程助手（OpenAI Codex 与 Antigravity）。本仓库作为可完整复现的形式化与计算证明公开，尚未经同行评审。
