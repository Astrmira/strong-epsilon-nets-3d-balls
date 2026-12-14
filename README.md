# Tight Bounds for Strong ε-Nets for Three-Dimensional Balls and Axis-Parallel Ellipses

[Xu Cao](mailto:x.cao@astrmira.com) (Astrmira Tech.), [Wenxuan Xiao](mailto:w.xiao@astrmira.com) (Astrmira Tech.), and [Wenrui Zhao](mailto:infinite-vector@outlook.com) (Shandong University)

[Paper (PDF)](paper/main.pdf) · [LaTeX source](paper/main.tex) · [Lean theorem map](lean/README.md) · [Finite checks](code)

A strong ε-net selects points from a finite input set to hit every range containing at least an ε fraction of that set. For three-dimensional balls and planar axis-parallel ellipses, the worst-case minimum size has **leading constant one** with natural logarithms (Theorem 1.3).

$$
F(\varepsilon)=(1+o(1))\,\varepsilon^{-1}\ln(1/\varepsilon).
$$

The lower bound for balls answers [Problem 5 in Section 47.6 of the Handbook of Discrete and Computational Geometry](https://arxiv.org/pdf/1702.03676#page=21).

## The critical curve

Fix the number $N$ of input sites and require a hit on every range containing at least $r$ sites. Write $H(N,r)$ for the largest possible minimum net size and $R=N/r$. Theorem 1.4 gives the following uniform estimate as $R\to\infty$.

$$
H(N,r)=(1+o(1))\,N\left(1-\exp\left(-\frac{\ln R}{r}\right)\right).
$$

If $r/\ln R\to c$ with $0<c<\infty$, the fraction of sites needed tends to $1-e^{-1/c}$. At $c=1$ this is about **63.2%**. For any fixed compact interval of positive ratios, one can choose a single set of $N$ sites before seeing $r$ that attains the asymptotic bound throughout the interval. The net itself may depend on $r$.

Both results hold even for open unit balls containing the origin and for open ellipses in the positive quadrant tangent to both coordinate axes. Sections 7–10 give the upper bounds, the two switching estimates, their geometric realization and the limiting arguments.

## Explicit finite bounds

Theorems 1.1–1.2 use a separate dyadic construction. For every $0<\varepsilon\le1/2$ it gives the lower bound $\log_2(1/\varepsilon)/(9\varepsilon)$. The balls may contain a common point, be tangent to a common line and have radii in $(1-\delta,1)$ for any fixed $\delta>0$, with the sites on the cylinder $2z=y^2$. The planar construction uses horizontal semiaxis one and a common lower tangent. It also yields the tight order for two families of right triangles. The selected finite traces have VC dimension two. The leading constant under these joint restrictions remains a separate question.

## Reproduce the results

- Run `./lean/check.ps1` with PowerShell and Lean 4.36.0 via elan. Start with [StrongProfile.lean](lean/analysis/EpsNetsAnalysis/StrongProfile.lean) for the asymptotic theorems and [TightBounds.lean](lean/analysis/EpsNetsAnalysis/TightBounds.lean) for the explicit finite bounds. The [theorem map](lean/README.md) includes shell commands and the axiom audit.
- With Python 3.10 or later run `python code/verify_grid.py` for the dyadic grid and `python code/verify_switches.py` for the permutation tables. Both use only the standard library. They check exact finite instances independently of Lean.
- From `paper/` run `tectonic main.tex` or repeat `pdflatex main.tex` until references settle. The bibliography and the critical curve are in the source.

[SOURCE_REVISION](SOURCE_REVISION) identifies the [source revision of the general proof](https://github.com/Astrmira/geometric-algorithms-and-complexity/tree/b87ff824925dd040a6890b055b86ab6da91c9cc23f3645f325f28fe579481d40) used for the switching estimates and imported Lean modules. This repository includes the four-dimensional specialization, its proof dependencies and the two finite checkers. No second checkout is required.
