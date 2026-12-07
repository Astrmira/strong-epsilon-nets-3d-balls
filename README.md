# Strong ε-nets for three-dimensional balls

**Superlinear Strong ε-Nets for Three-Dimensional Euclidean Balls and Axis-Parallel Ellipses**

Wenxuan Xiao and Xu Cao, Astrmira Tech.

[Paper (PDF)](paper/main.pdf) · [LaTeX source](paper/main.tex) · [Lean theorem map](lean/README.md)

The paper proves that for bounded open balls in three dimensions the worst-case size of a strong ε-net is at least of order ε⁻¹ log log(1/ε). The normalized lower limit has coefficient at least one when natural logarithms are used. The same construction covers planar axis-parallel ellipses and rectangles. Whether three-dimensional balls require order ε⁻¹ log(1/ε) in the primal problem remains open.

## Reproduce the results

| Result | Source or command |
|---|---|
| Primal lower limit for all sufficiently small ε | [Final real-valued theorem](lean/analysis/EpsNetsAnalysis.lean) and [finite construction](lean/EpsNets3D/ProbabilisticLimInf.lean) |
| Six integer point configurations and their exact hitting numbers | [Core theorems](lean/EpsNets3D/MainTheorems.lean), [semantics over continuous balls](lean/EpsNets3D.lean), and the Lean audit below |
| Ball traces on all six samples and fractional matchings on the three largest | `python code/verify_certificates.py` |
| Rich-facet counting on cyclic four-polytopes and products of polygons | [Counting code](code/facet_pair_budget.py), exercised by the same Python command |

Run the Python command from the repository root with Python 3.11 or later. It uses only the standard library. The Lean hitting-number proofs retain 8, 18, 33, 301, 834 and 780 distinct ball traces in the six instances, respectively. The paper lists 19, 24, 36, 310, 843 and 838. The supplementary file [extra-balls.json](code/extra-balls.json) supplies the remaining 96 rational ball witnesses. Each entry gives the sorted sample indices and five integers (D, X, Y, Z, M). The center is (X/D, Y/D, Z/D) and the squared radius is M/D². The verifier tests every point against every open ball, rejects duplicate traces, and compares the ten weighted traces printed in the appendix against the 19-point certificate. This witnesses the reported number of distinct traces. The full hitting-number proofs and the asymptotic theorem are checked in Lean.

For the formal proofs, install Lean via elan and run the following from PowerShell at the repository root. The two Lake projects pin Lean 4.36.0 and the analysis project pins Mathlib. A first build needs access to the external dependencies. To fetch precompiled Mathlib dependencies before the audit, run `lake exe cache get` from `lean/analysis/` with the pinned toolchain.

```powershell
./lean/check.ps1
```

The audit covers 15 declarations in the core project and 28 in the analysis project. The [theorem map](lean/README.md) records which geometric assumptions are explicit. The paper also contains results outside this formalization.

To rebuild the paper, run `pdflatex main.tex` from `paper/` until cross-references settle. The bibliography is included in the source.
