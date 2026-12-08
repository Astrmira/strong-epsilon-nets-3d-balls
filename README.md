# Strong ε-nets for three-dimensional balls

**Superlinear Strong ε-Nets for Three-Dimensional Euclidean Balls and Axis-Parallel Ellipses**

[Xu Cao](mailto:x.cao@astrmira.com) (Astrmira Tech.), [Wenxuan Xiao](mailto:w.xiao@astrmira.com) (Astrmira Tech.), and [Wenrui Zhao](mailto:infinite-vector@outlook.com) (Shandong University).

[Paper (PDF)](paper/main.pdf) · [LaTeX source](paper/main.tex) · [Lean theorem map](lean/README.md)

The paper proves that for bounded open balls in three dimensions the worst-case size of a strong ε-net is at least of order ε⁻¹ log log(1/ε). The normalized lower limit has coefficient at least one when natural logarithms are used. The same construction covers planar axis-parallel ellipses and rectangles. Whether three-dimensional balls require order ε⁻¹ log(1/ε) in the primal problem remains open.

## Reproduce the results

| Result | Source or command |
|---|---|
| Primal lower limit for all sufficiently small ε | [Final real-valued theorem](lean/analysis/EpsNetsAnalysis.lean) and [finite construction](lean/EpsNets3D/ProbabilisticLimInf.lean) |
| Original seven integer point configurations and their exact hitting numbers | [Core theorems](lean/EpsNets3D/MainTheorems.lean), [semantics over continuous balls](lean/EpsNets3D.lean), and the Lean audit below |
| Exact three-point extremal hitting numbers on nine and ten points | [Separate Lean proof and build instructions](lean/critical/README.md) |
| Ball traces on all nine table samples, the eleven- and twelve-point lower bounds, and the fractional matchings | `python code/verify_certificates.py` |
| Rich-facet counting on cyclic four-polytopes and products of polygons | [Counting code](code/facet_pair_budget.py), exercised by the same Python command |

Run the Python command from the repository root with Python 3.11 or later. It uses only the standard library. The Lean hitting-number proofs retain 8, 18, 33, 48, 301, 834 and 780 distinct ball traces on samples of 6, 7, 8, 9, 19, 28 and 25 points, respectively. The paper lists 19, 24, 36, 48, 310, 843 and 838. The supplementary file [extra-balls.json](code/extra-balls.json) supplies the remaining 96 rational ball witnesses. Each entry gives the sorted sample indices and five integers (D, X, Y, Z, M). The center is (X/D, Y/D, Z/D) and the squared radius is M/D². The verifier tests every point against every open ball, rejects duplicate traces, and compares the ten weighted traces printed in the appendix against the 19-point certificate. It independently enumerates all affine sphere-parameter vertices with integer determinants and compares the resulting trace sets with the witnesses. In the 25-point sample it verifies the unique coplanar quadruple. Lean separately checks all 838 distinct six-point traces and slab confinement in [BallInventory.lean](lean/EpsNets3D/BallInventory.lean). The full hitting-number proofs and the asymptotic theorem are checked in Lean.

Wenrui Zhao constructed the extremal nine- and ten-point samples and formalized their certificates. The selected 36 and 54 rational balls, respectively, give an exact three-point trace inside every four-element subset. The universal upper bound then gives H₉ = 6 and H₁₀ = 7. Separated ten-point copies force at least 7t points at threshold ε = 3/(10t). The original nine-point sample has hitting number 5. The [supplementary data](code/finite-supplement.json) give lower bounds H₁₁ ≥ 7 and H₁₂ ≥ 8 and an exact fractional matching of value 19/4 on the empty boundary traces of the nineteen-point sample.

For the formal proofs, install Lean via elan and run the following from PowerShell at the repository root. The original two Lake projects pin Lean 4.36.0 and the analysis project pins Mathlib. A first build needs access to the external dependencies. To fetch precompiled Mathlib dependencies before the audit, run `lake exe cache get` from `lean/analysis/` with the pinned toolchain.

```powershell
./lean/check.ps1
```

The audit covers 19 declarations in the core project and 48 in the analysis project. The [theorem map](lean/README.md) records which geometric assumptions are explicit. [UniformSaddle.lean](lean/analysis/EpsNetsAnalysis/UniformSaddle.lean) proves the common positive rational scale for any finite boundary-avoiding real input and verifies rationality of the parameters on rational input.

To rebuild the paper, run `pdflatex main.tex` from `paper/` until cross-references settle. The bibliography is included in the source.
