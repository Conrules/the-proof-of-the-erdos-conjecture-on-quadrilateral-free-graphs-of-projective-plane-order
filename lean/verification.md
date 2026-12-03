# Lean verification

The release sources were rebuilt in an empty output directory with Lean 4.33.1. The build used locally cached Mathlib artifacts for the revision pinned in lakefile.toml.

The build checked all twelve modules under ErdosC4, the library entry point and Audit.lean. The audit confirms the exact statements of the upper bound and prime-power equality and checks their conjunction. Its axiom output for each statement and proof contains only propext, Classical.choice and Quot.sound.

| Formal declaration | Assertion |
| --- | --- |
| ErdosC4.erdosUpper | Upper bound for every integer order at least two |
| ErdosC4.erdosEquality | Equality at every prime-power order |
| ErdosC4.erdos_projective_plane_order | Both assertions of Theorem 1.1 |

The audit also verifies the manuscript's four numerical cases. The respective extremal edge counts for 57, 91, 133 and 183 vertices are 224, 450, 792 and 1274.

[Audit source](Audit.lean) · [Main theorem](ErdosC4/Main.lean)

