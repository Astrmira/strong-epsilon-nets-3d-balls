# Strong ε-nets for three-dimensional balls and axis-parallel ellipses

Install Lean 4.36.0 via elan. The project pins Mathlib in `analysis/lake-manifest.json`. Run `./check.ps1` in PowerShell from this directory. The first build needs network access. To fetch the Mathlib cache first, run `lake exe cache get` under `analysis/`. On systems without PowerShell, the corresponding commands from this directory are

```sh
lake build
cd analysis
lake build
lake env lean checks/Axioms.lean
```

The PowerShell script also checks that every listed declaration reports its axioms and rejects dependencies outside `propext`, `Classical.choice` and `Quot.sound`. The text of [the audit](analysis/checks/Axioms.lean) is the list of declarations.

## Reading the proof

All names below lie in `EpsNets3D`. Start with [TightBounds](analysis/EpsNetsAnalysis/TightBounds.lean). The theorem `primal_tight_logarithmic` uses a supremum over nonempty finite data sets and the non-strict heaviness threshold. It gives lower and upper coefficients 1/9 and 24576 for the base-two logarithm, for every real 0 < ε ≤ 1/2. The six families are the two triangle families, general and tangent ellipses, and general and restricted balls. The choice of the finite set may depend on ε.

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
