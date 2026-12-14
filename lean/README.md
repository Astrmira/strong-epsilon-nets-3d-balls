# Strong ε-nets for three-dimensional balls and axis-parallel ellipses

Install Lean 4.36.0 via elan. The project pins Mathlib in `analysis/lake-manifest.json`. Run `./check.ps1` in PowerShell from this directory. The first build needs network access. To fetch the Mathlib cache first, run `lake exe cache get` under `analysis/`. On systems without PowerShell, the corresponding commands from this directory are

```sh
lake build
cd analysis
lake build
lake env lean checks/Axioms.lean
```

The PowerShell script also checks that every listed declaration reports its axioms and rejects dependencies outside `propext`, `Classical.choice` and `Quot.sound`. The text of [the audit](analysis/checks/Axioms.lean) is the list of declarations.

## Theorems 1.3 and 1.4

Start with [StrongProfile](analysis/EpsNetsAnalysis/StrongProfile.lean) in the namespace `EpsNets3D.StrongProfile`. Here `log` is the natural logarithm. The four declarations `balls`, `ellipses`, `unit_balls` and `tangent_ellipses` each prove `Sharp Q ∧ Window Q`. The first two use the original open-range predicates from [ContinuousRanges](EpsNets3D/ContinuousRanges.lean). The last two use open unit balls containing the origin and open ellipses in the positive quadrant tangent to both coordinate axes.

| Statement | Formal entry point |
|---|---|
| $F(1/R)/(R\ln R)\to1$ | `leading_limit balls.1`, and likewise for the other families. The upper and lower bounds in `Sharp` ensure that the extended-real supremum is finite for all large $R$. |
| Lower bound for ranges with strictly more than the threshold count | `strict_lower balls.1` produces a nonempty finite witness for every sufficiently large real $R$ at each requested accuracy. |
| Uniform relative estimate for $H(N,r)$ | `Sharp` gives both inequalities for every $N,r>0$ with $N/r$ above a common cutoff. The term `target N r` is $N(1-\exp(-\ln(N/r)/r))$. The extremum [H](analysis/EpsNetsAnalysis/Transversals/Alteration.lean) uses exactly $N$ sites and includes traces of size $r$. |
| Critical fraction $1-e^{-1/c}$ | `critical_limit balls.1` accepts any sequences with $N/r\to\infty$ and $r/\ln(N/r)\to c>0$. |
| Simultaneous lower and upper bounds | `balls.2` gives `Window`. For any accuracy and fixed positive compact interval, the choice of the sample of size $N$ precedes the universal quantifier over $r$. The minimum net may change with $r$. |

### Proof dependencies

The [family interface](analysis/EpsNetsAnalysis/Transversals/Profile/Family.lean) combines a halfspace lift and a realization of the switching tables. The parameter is the dimension of the lift. `coefficient_one` specializes [threshold_profile and common_sample](analysis/EpsNetsAnalysis/Transversals/Profile/Threshold.lean) at dimension four. The explicit map `triple` identifies the three indexed real coordinates used for the unit balls with the triples in the original open-ball predicate. `open_iff` verifies the test on each point.

| Paper | Lean modules under `analysis/EpsNetsAnalysis/Transversals` |
|---|---|
| Section 7. Shallow traces and upper bounds | [Shallow/Lifts](analysis/EpsNetsAnalysis/Transversals/Shallow/Lifts.lean), [Profile/Upper](analysis/EpsNetsAnalysis/Transversals/Profile/Upper.lean), [Profile/Limit](analysis/EpsNetsAnalysis/Transversals/Profile/Limit.lean) |
| Section 8. Table estimates | [Mix/Moments](analysis/EpsNetsAnalysis/Transversals/Mix/Moments.lean), [Mix/AllInputs](analysis/EpsNetsAnalysis/Transversals/Mix/AllInputs.lean), [Mix/Dense](analysis/EpsNetsAnalysis/Transversals/Mix/Dense.lean), [Mix/Sparse](analysis/EpsNetsAnalysis/Transversals/Mix/Sparse.lean) |
| Section 9. Geometric realization | [Sphere/Tables](analysis/EpsNetsAnalysis/Transversals/Sphere/Tables.lean), [Wire/Oval](analysis/EpsNetsAnalysis/Transversals/Wire/Oval.lean). Lean uses the general geometric construction. The paper also supplies a direct rational realization in three and two dimensions, checked on finite tables in [verify_switches.py](../code/verify_switches.py). |
| Section 10. Limits and common sample | [Sample/Mesh](analysis/EpsNetsAnalysis/Transversals/Sample/Mesh.lean), [Sample/Critical](analysis/EpsNetsAnalysis/Transversals/Sample/Critical.lean), [Sample/Lower](analysis/EpsNetsAnalysis/Transversals/Sample/Lower.lean) |

## Theorems 1.1 and 1.2

All names below lie in `EpsNets3D`. Start with [TightBounds](analysis/EpsNetsAnalysis/TightBounds.lean). The theorem `primal_tight_logarithmic` uses a supremum over nonempty finite data sets and the non-strict heaviness threshold. It gives lower and upper coefficients 1/9 and 24576 for the base-two logarithm, for every real 0 < ε ≤ 1/2. The six families are the two triangle families, general and fixed-horizontal-semiaxis ellipses, and general and restricted balls. The choice of the finite set may depend on ε. The common-line ball construction and the fixed-horizontal-semiaxis ellipse construction have different hypotheses from the two restricted asymptotic results above.

| Mathematical step | Lean declarations |
|---|---|
| Geometric ranges and choice of points from the input | [ContinuousRanges](EpsNets3D/ContinuousRanges.lean), [NetDefinitions](analysis/EpsNetsAnalysis/NetDefinitions.lean) |
| Dyadic rows, avoiding paths, injectivity and choice of depth | [BinaryGrid](analysis/EpsNetsAnalysis/BinaryGrid.lean) · `paths_cover`, `Represents.bound`, `choose_depth` |
| VC dimension exactly two for the selected finite traces | [BinaryVC](analysis/EpsNetsAnalysis/BinaryVC.lean) · `Represents.vc_two` |
| Coordinate scales and separation | [BinaryScales](analysis/EpsNetsAnalysis/BinaryScales.lean), [BinaryMargins](analysis/EpsNetsAnalysis/BinaryMargins.lean) · `margins` |
| Triangle and ellipse traces | [BinaryPlanar](analysis/EpsNetsAnalysis/BinaryPlanar.lean) · `triangle_iff`, `ellipse_signs`, `ellipse_iff` |
| Lift, tangency, common interior point and radius interval | [BinaryBalls](analysis/EpsNetsAnalysis/BinaryBalls.lean) · `cap_identity`, `cap_restricted`, `tangent_unique`, `ball_signs` |
| Finite lower bounds even with strict heaviness | [BinaryPrimal](analysis/EpsNetsAnalysis/BinaryPrimal.lean) · `BinaryGrid.primal_logarithmic` |
| Explicit dyadic parameters | [BinaryBits](analysis/EpsNetsAnalysis/BinaryBits.lean), [RationalWitness](analysis/EpsNetsAnalysis/RationalWitness.lean) · `planar_bits`, `fine_safe`, `rational_grid`, `rational_hard` |
| Finite VC upper bound | [SamplePairs](analysis/EpsNetsAnalysis/SamplePairs.lean), [SampleSwaps](analysis/EpsNetsAnalysis/SampleSwaps.lean), [SampleUpper](analysis/EpsNetsAnalysis/SampleUpper.lean), [TraceDimension](analysis/EpsNetsAnalysis/TraceDimension.lean), [GrowthGeometry](analysis/EpsNetsAnalysis/GrowthGeometry.lean) |

The symbol `BinaryGrid.v` denotes the reciprocal of the vertical semiaxis. The two scale parameters named `t` and `l` in the lift correspond to the paper's τ and λ. The cylinder condition applies to the lower-bound sample. The formalized rational budget concerns squared radii. The Lean proof includes a finite double-sampling argument for the upper bound. No numerical examples are used as hypotheses.
