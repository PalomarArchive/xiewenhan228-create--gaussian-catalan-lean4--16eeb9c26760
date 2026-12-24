# The Generalized Signed Catalan Equation over $\mathbb{Z}[i]$ — Lean 4 Formalization & Exact Audit Suite

[![Lean 4](https://img.shields.io/badge/Lean_4-v4.37.1-blue)](https://github.com/leanprover/lean4)
[![Dependencies](https://img.shields.io/badge/External_Dependencies-Zero-brightgreen)](#one-command-reproduction)
[![Sorry](https://img.shields.io/badge/sorry-0-brightgreen)](#kernel-axiom-audit-print-axioms)
[![License: MIT](https://img.shields.io/badge/Code_License-MIT-green.svg)](LICENSE)
[![Manuscript: CC BY 4.0](https://img.shields.io/badge/Paper_License-CC_BY_4.0-lightgrey.svg)](paper/gaussian_catalan_atg.pdf)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25576215.svg)](https://doi.org/10.5281/zenodo.25576215)

- **Author**: Wenhan Xie (Independent Researcher, Langfang, Hebei, China, `xiewenhan228@gmail.com`, ORCID: `0009-0003-1037-3361`)
- **Toolchain**: `leanprover/lean4:v4.37.1` (`Lake 5.0.0`, 100% self-contained in core `Init`, zero Mathlib or third-party dependencies)
- **Repository**: `https://github.com/xiewenhan228-create/gaussian-catalan-lean4`
- **Zenodo DOI**: [`10.5281/zenodo.25576215`](https://doi.org/10.5281/zenodo.25576215)
- **Manuscript**: [`paper/gaussian_catalan_atg.pdf`](paper/gaussian_catalan_atg.pdf) (pure `pdfLaTeX` source in [`paper/main.tex`](paper/main.tex))
- **Multi-Kernel Replay Scope**: The recorded three-kernel replay (`Lean 4.37.1`, `con-ron`, and `nanoda`) verifies the nine selected `Comparator` proofs in `Solution.lean` (using only `[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero custom `axiom`), where the six infinite-family theorems are unconditional and the three global theorems retain `CoverXGaussianSpec` and `FiniteGaussianSearchSpec` as explicit hypotheses; `FiniteGaussianSearchSpec` is evaluated separately via compiled `native_decide` in `GaussianCatalan/VerifiedCertificates.lean`.

---

## Overview (English & 中文简介)

This repository contains the complete, dependency-free **`Lean 4` (`v4.37.1`) formalization** (`8,241` lines across `13` `.lean` files, zero `sorry` outside the standalone `Challenge.lean` contract, zero custom `axiom` declarations) and independent **Python exact integer audit suite** for the paper:

> **The Generalized Signed Catalan Equation over the Gaussian Integers: Complete Classification via Arithmetic Tensor Geometry and Lean 4 Formalization**

We study all nonzero solutions $\alpha, \beta \in \mathbb{Z}[i] \setminus \{0\}$ ($i^2 + 1 = 0$) to the generalized signed Catalan equation
$$\epsilon \alpha^m + \delta \beta^n = 1 \qquad (m, n \ge 2,\ \epsilon, \delta \in \{+1, -1\}).$$
Pandey and Balasubramanian (`arXiv:1112.2688`, 2011) classified the classical equation $x^m - y^n = 1$ over $\mathbb{Z}[i]$ when at least one exponent is even, without treating the **odd-odd high-exponent regime** ($m, n \ge 3$ both odd) or the signed generalization. Here we prove six unconditional infinite-family theorems in pure core Lean 4 and establish conditional global exclusion and classification theorems across all $m, n \ge 2$ and all signs under explicit height-bound (`CoverXGaussianSpec`) and finite-search (`FiniteGaussianSearchSpec`) hypotheses.

- **Unconditional Infinite-Family Core (`6` Challenge Theorems + Zero-Axiom Rational Audit)**: In pure core Lean 4 (`[propext, Classical.choice, Quot.sound]` only, with **zero external hypotheses**), we prove unconditionally: (1) complete absence of unit and mixed solutions for all $m, n \ge 2$ (`chal_lemma1_no_unit_or_mixed_solution`); (2) elimination of all even-even pairs $(2k, 2\ell)$ across all four sign combinations (`chal_thm_no_even_even_signed_catalan`); (3) elimination of all equal odd exponents $(2r+1, 2r+1) \ge 3$ (`chal_thm_no_equal_odd_signed_catalan`); (4) complete $\{2, 3\}$ classification (`16` signed solutions) via rational-slope chord projection and fraction-free Euler $2$-isogeny descent (`chal_prop_signed_2_3_gaussian`); (5) $\gamma_2^p - \gamma_1^p = 2 \iff (\gamma_1 = -1 \wedge \gamma_2 = 1)$ for all primes $p \ge 5$ (`chal_prop_same_odd_prime_diff_two`); and (6) impossibility of $\epsilon\alpha^3 + \delta\beta^p = 1$ whenever $3 \nmid \beta$ for primes $p \ge 5$ (`chal_prop_no_mixed_3_p_not_dvd3`), together with a **zero-axiom** 12-term rational Taylor interval audit of all five Cover-$X$ constants over $\mathbb{Q}(i)$ (`QRat.gaussian_atg_rational_audit_verified`).
- **Conditional Global Exclusion & Classification (`3` Global Challenge Theorems)**: In `Solution.lean` (`MainTheorems.lean`), our three global theorems retain both `CoverXGaussianSpec` and `FiniteGaussianSearchSpec` as explicit hypotheses, deriving under those explicit hypotheses: **Theorem 1.1** (`chal_theorem1_no_high_exponent_gaussian_catalan`: conditional exclusion of all nonzero solutions for $m, n \ge 3$ across all signs $\epsilon, \delta \in \{\pm 1\}$, covering the odd-odd regime not treated in `arXiv:1112.2688`), **Theorem 1.2** (`chal_theorem2_full_signed_gaussian_catalan`: conditional signed classification across all $m, n \ge 2$ into exact **`48` signed solutions**, comprising `16` unconditional elliptic $\{2, 3\}$ solutions and `32` ramified $\{2, 5\}$ solutions from $2 = -i(1+i)^2$), and **Corollary 1.3** (`chal_corollary1_classical_gaussian_catalan`: conditional classification of classical $\alpha^m - \beta^n = 1$ across all $m, n \ge 2$ into exact **`12` classical solutions**). Specifically, the two proposition-valued hypotheses retained in `Solution.lean` are:
  1. `CoverXGaussianSpec`, isolating the upstream December 14, 2026 Cover-$X$ spectral height inequality on $\mathbb{P}^1$ (`OpenAI`, *Absolute spectral height inequalities on the projective line*, Theorem 3.3, and *Beal's conjecture and primes of order three*, Sections 3–7) specialized to $\mathbb{Q}(i)$; and
  2. `FiniteGaussianSearchSpec`, specifying the four terminal bounded lattice boxes of Proposition 4.1. `FiniteGaussianSearchSpec` remains an explicit hypothesis in the three global theorems verified by the recorded three-kernel replay of `Solution.lean`; independent of that recorded replay, it is separately evaluated and discharged via compiled `by native_decide` execution in `GaussianCatalan/VerifiedCertificates.lean` (exporting `theorem1_from_ATG`, `theorem2_from_ATG`, and `corollary1_from_ATG` parameterized solely by `CoverXGaussianSpec`) so that `Solution.lean` remains free of `Lean.ofReduceBool`.

**中文摘要**：本仓库提供《高斯整数环上的广义卡塔兰方程：基于算术张量几何的完整分类与 Lean 4 形式化证明》的零外部依赖 `Lean 4 (v4.37.1)` 形式化工程（共 `13` 个 `.lean` 模块、`8,241` 行，零自定义公理）、英文论文 `pdfLaTeX` 源码与 PDF（`paper/`），以及独立 Python 精确大整数审计脚本（`verification/`）。记录在案的三内核回放（`Lean 4.37.1`、`con-ron` 与 `nanoda`）核验 `Comparator` 选定的 `Solution.lean` 中 `9` 条纯内核定理：其中 `6` 条无穷指数族定理在纯内核中无条件证毕（另有零公理有理对数区间压界）；`3` 条全局定理将谱高度界接口 `CoverXGaussianSpec` 与四大有限箱排除规格 `FiniteGaussianSearchSpec` 保留为显式前提假设，在此显式假设下导出全体 $m, n \ge 3$ 零解的条件排除结论（涵盖 Pandey 与 Balasubramanian 2011 年论文未处理的双奇指数情形）及全体 $m, n \ge 2$ 恰有 `48` 组带号解（经典方程 `12` 组解）的条件分类结论。独立于上述三内核回放之外，`GaussianCatalan/VerifiedCertificates.lean` 通过编译期 `native_decide` 单独求值消解 `FiniteGaussianSearchSpec`；作者本人（Wenhan Xie）亦独立于大模型辅助起草过程之外，对全稿所有部分完成了作者核验（author verification）与完整理解。

---

## Repository Structure & Lean 4 Module Map (`8,241` Lines)

| File / Directory | Lines | Mathematical & Verification Content |
|---|---:|---|
| `GaussianCatalan/Basic.lean` | 1,115 | Ring $\mathbb{Z}[i]$, norm $a^2 + b^2$ (`norm_ne_three`), 4-unit classification, centered Euclidean division, Bézout GCD, primality of $\pi_2 = 1+i$ and $3$, UFD coprime $k$-th power extraction, odd-power injectivity. |
| `GaussianCatalan/UnitsAndATGBound.lean` | 298 | **Lemma 2.1** (`lemma1_no_unit_or_mixed_solution`); **Proposition 2.2** zero-axiom 12-term rational Taylor audit (`QRat.gaussian_atg_rational_audit_verified`); `CoverXGaussianSpec`. |
| `GaussianCatalan/UnconditionalFamilies.lean` | 259 | **Propositions 3.1 & 3.2**: unconditional elimination of all even-even families $(2k, 2\ell)$ across all signs (`no_even_even_signed_catalan`) and all equal odd exponents $(2r+1, 2r+1) \ge 3$ (`no_equal_odd_signed_catalan`). |
| `GaussianCatalan/EllipticIsogeny.lean` | 1,812 | **Proposition 3.3**: unconditional fraction-free rational $2$-isogeny descent on $V^2 = U^3 \pm Z^6$ and rational-chord classification of $Y^2 = X^3 \pm 1$ in $\mathbb{Z}[i] \setminus \{0\}$ (`prop_signed_2_3_gaussian`). |
| `GaussianCatalan/PrimeBranches.lean` | 1,170 | **Proposition 3.4**: unconditional proofs of $\gamma_2^p - \gamma_1^p = 2 \iff (\gamma_1 = -1 \wedge \gamma_2 = 1)$ (`prop_same_odd_prime_diff_two`) and $\epsilon\alpha^3 + \delta\beta^p \ne 1$ for $3 \nmid \beta$ (`no_mixed_3_p_not_dvd3`) for all primes $p \ge 5$. |
| `GaussianCatalan/FiniteExhaustion.lean` | 2,330 | **Proposition 4.1**: 6-line root-bracket rejection certificate (`notNatPowCert_sound`), $O(q^2)$ bitset-verified $\mathbb{F}_{q^2}$ fifth-power `UInt64` masks ($q = 11, 19, 31$), and complete reductions of `{2, p}`, `{3, p}`, and `{p, q}` to `FiniteGaussianSearchSpec`. |
| `GaussianCatalan/MainTheorems.lean` | 377 | Pure-kernel assembly of **Theorem 1.1**, **Theorem 1.2**, and **Corollary 1.3** without `native_decide`. |
| `GaussianCatalan/VerifiedCertificates.lean` | 57 | Compiled `by native_decide` discharge of `FiniteGaussianSearchCert`, exporting `theorem1_from_ATG`, `theorem2_from_ATG`, and `corollary1_from_ATG`. |
| `Challenge.lean` / `Solution.lean` | 735 | Self-contained zero-local-import statement surface (`258` lines, `11,908` bytes `< 32 KiB`) and pure-kernel `Solution` proofs (`477` lines; `propext`, `Quot.sound`, `Classical.choice` only) matching `comparator.json` and `formalization.yaml`. |
| `GaussianCatalan.lean` / `Main.lean` / `AuditAxioms.lean` | 88 | Top-level barrel module, native finite-box certificate runner (`lake exe gaussiancatalan`), and `#print axioms` audit script. |
| `verification/` | — | Independent exact big-integer verification suite `verify_gaussian_catalan_complete.py`. |
| `paper/` | — | Pure `pdfLaTeX` manuscript `main.tex` and compiled `gaussian_catalan_atg.pdf`. |

---

## One-Command Reproduction

Requires only [`elan` / `Lean 4 v4.37.1`](https://lean-lang.org/install/) (automatically selected via `lean-toolchain`; zero external packages downloaded):

```bash
# 1. Compile all 8,241 lines of Lean 4 proofs and Challenge/Solution targets
lake build

# 2. Run the standalone compiled native finite-box certificate executable
lake exe gaussiancatalan

# 3. Audit the exact kernel axiom footprint of every main theorem
lake env lean AuditAxioms.lean

# 4. Run the independent Python exact big-integer cross-check
python verification/verify_gaussian_catalan_complete.py
```

---

## Kernel Axiom Audit (`#print axioms`)

- `GaussianCatalan.QRat.gaussian_atg_rational_audit_verified`: **depends on zero axioms** (`does not depend on any axioms`).
- All `9` Challenge theorems in `Solution.lean` (`chal_lemma1_no_unit_or_mixed_solution` through `chal_corollary1_classical_gaussian_catalan`) and all `*_from_spec` theorems in `MainTheorems.lean`: depend **solely** on Lean's three standard logical axioms `[propext, Classical.choice, Quot.sound]` (zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`, zero `sorryAx`).
- Specialized theorems `theorem1_from_ATG`, `theorem2_from_ATG`, `corollary1_from_ATG` in `VerifiedCertificates.lean`: invoke compiled `native_decide` evaluation to discharge `FiniteGaussianSearchCert`, leaving `CoverXGaussianSpec` as the sole mathematical hypothesis.

---

## Provenance & Scholarly Responsibility

Wenhan Xie conceived and directed this study, established and understood the complete mathematical classification framework, formal hypothesis interfaces, and deductive architecture across all sections and proof modules, and assumes full and sole scholarly responsibility for the entire contribution. During the preparation of this work, large language model assistance (`Google Gemini` via `OpenBot`) was used under direct human direction and supervision for drafting the dependency-free `Lean 4` formalization modules, the auxiliary Python exact integer audit suite, and manuscript drafting and language polishing. Through direct author verification performed independently of LLM-assisted drafting, all parts of this contribution, including all mathematical definitions, deductive arguments, explicit hypothesis specifications (`CoverXGaussianSpec` and `FiniteGaussianSearchSpec`), formal theorem statements, verification scripts, and manuscript text, have been checked and understood by the human author (Wenhan Xie). Separately, the recorded three-kernel mechanical replay (`Lean 4.37.1`, `con-ron`, and `nanoda`) verifies the nine selected `Comparator` proofs in `Solution.lean`, in which `CoverXGaussianSpec` and `FiniteGaussianSearchSpec` remain explicit hypotheses of the three global classification theorems; independent of that recorded replay, `GaussianCatalan/VerifiedCertificates.lean` evaluates and discharges `FiniteGaussianSearchSpec` via compiled `native_decide` execution (cross-checked by `lake exe gaussiancatalan` and the standalone Python exact-integer audit script).

---

## License & Citation

- **Lean 4 Code & Verification Scripts**: [MIT License](LICENSE).
- **Mathematical Manuscript (`paper/`)**: [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
- See [`CITATION.cff`](CITATION.cff) for machine-readable citation metadata.
