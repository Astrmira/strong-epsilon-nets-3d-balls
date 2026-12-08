# Critical three-point ball traces

Wenrui Zhao constructed the nine- and ten-point witnesses and formalized their hitting-number certificates in HuaKongLean. The accompanying modules and dependency manifest are taken from the author's verification package. The entry point below selects the critical three-point theorem.

From this directory, run `lake exe cache get`, `lake build`, then `lake env lean HuaKongLean.lean` with the pinned toolchain. The final command prints the axiom dependencies of the critical theorem and the anchored-ellipse obstruction in Section 7.1. The critical theorem is `critical_three_ball_proof`. The specification is in `HuaKongLean/Campaigns/Ball3DEpsNet/Challenge.lean`. The build is separate from the 67-declaration audit of the two original paper projects.

The paper's separated-copy corollary has a direct proof in Section 5.2. The additional eleven- and twelve-point lower bounds and the fractional matching for the nineteen-point empty-sphere family can be checked with the accompanying Python verifier.
