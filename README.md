# The Proof of the Erdős Conjecture on Quadrilateral-Free Graphs of Projective-Plane Order

Chengshuo Qiao, Zhijun Lu, Qirui Ying

[Revised manuscript (PDF)](paper.pdf) · [Editable LaTeX](paper.tex) · [Lean theorem](lean/ErdosC4/Main.lean) · [Lean audit](lean/Audit.lean) · [Verification record](lean/verification.md)

The PDF is the authors’ signed revision. The LaTeX was reconstructed from that revision. It includes the two diagrams as editable TikZ drawings. Page breaks and typography may differ in a new build.

## Build the paper

From the repository root, run the following command to compile the LaTeX into build/paper.pdf.

~~~sh
latexmk -pdf -interaction=nonstopmode -halt-on-error -outdir=build paper.tex
~~~

The SHA-256 of the original revised manuscript is
`5ad3392adf862907acc93943f48f69c4233386fec42376c9e164a6304a91cade`.

## Build and verify the Lean formalization

The Lake project in [lean/](lean/) uses [Lean 4.33.1](lean/lean-toolchain) and pins Mathlib to commit `0df444a360eaa60ab8c11dca51a86af692955474`.

~~~sh
cd lean
lake exe cache get
lake build
lake env lean Audit.lean
~~~

The theorem `ErdosC4.erdos_projective_plane_order` formalizes the two assertions of Theorem 1.1. The upper bound holds for every integer order q ≥ 2, and equality holds for every prime power \(q\). Here a quadrilateral means an ordinary four-cycle subgraph. The audit checks these statements against independent formulations, rejects axioms other than `propext`, `Classical.choice` and `Quot.sound`, and verifies the four stated examples at orders 7, 9, 11 and 13. [Formal theorem statements](lean/ErdosC4/Contract.lean)

