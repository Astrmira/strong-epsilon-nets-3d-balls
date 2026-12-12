# Tight Bounds for Strong ε-Nets for Three-Dimensional Balls and Axis-Parallel Ellipses

[Xu Cao](mailto:x.cao@astrmira.com) (Astrmira Tech.), [Wenxuan Xiao](mailto:w.xiao@astrmira.com) (Astrmira Tech.), and [Wenrui Zhao](mailto:infinite-vector@outlook.com) (Shandong University)

[Paper (PDF)](paper/main.pdf) · [LaTeX source](paper/main.tex) · [Lean theorem map](lean/README.md) · [Exact finite checker](code/verify_grid.py)

A strong ε-net must choose its points from the input set. For three-dimensional Euclidean balls and planar axis-parallel ellipses, we prove that the worst-case minimum size has order **ε⁻¹ log(1/ε)**. The lower bound for balls answers [Problem 5 in Section 47.6 of the Handbook of Discrete and Computational Geometry](https://arxiv.org/pdf/1702.03676#page=21).

For any fixed δ > 0, all witness balls can contain the same point, be tangent to the same line, and have radii in (1 − δ, 1). Every data point lies on the cylinder 2z = y². The planar construction uses ellipses of horizontal semiaxis one with a common lower tangent and unrestricted vertical extent. The same encoding gives the tight bound for a two-parameter family of right triangles. The selected finite trace families have VC dimension two.

## Reproduce the results

- Run `./lean/check.ps1` with PowerShell and Lean 4.36.0 installed via elan. The [theorem map](lean/README.md) gives shell commands, the pinned Mathlib dependency and the precise quantifiers. The main theorem is [primal_tight_logarithmic](lean/analysis/EpsNetsAnalysis/TightBounds.lean).
- Run `python code/verify_grid.py` with Python 3.10 or later. This independent check constructs the depth-one through depth-three instances with rational arithmetic, verifies every incidence and nonincidence, and enumerates all subsets of the data to test the missed-query bound. The proof for arbitrary depth is in Lean.
- From `paper/`, run `pdflatex main.tex` until the references settle. The source includes the bibliography.

`SOURCE_REVISION` records the source commit or a SHA-256 fingerprint of the submission contents for a working snapshot.
