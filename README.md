# EFX and Pareto Optimality for Personalized Bivalued Goods

**Vladimir Davidiuk and Artur Ignatiev**

Every agent assigns at most two strictly positive values to individual goods. The two numbers may differ across agents, and the sets of goods they value highly may overlap arbitrarily. For any finite nonempty set of agents and any finite set of indivisible goods, there is a complete allocation that is both EFX and Pareto optimal.

[Read the paper (PDF)](paper/main.pdf) · [LaTeX source](paper/main.tex)

Compile `main.tex` in `paper/` with pdfLaTeX twice to resolve cross-references. The bibliography is included in `references.tex`.

## What Lean checks

The main theorem is [`PB.personal_bivalued_goods`](PBLean.lean#L865-L868). The matrix `u : I → G → ℝ` has a low and high value for each row, with neither value required to occur. The conclusion supplies a total assignment `A : G → I`. In particular, goods cannot be discarded.

- **EFX:** no agent strictly prefers another agent's bundle after removing any one good from that bundle.
- **PO:** no other integral assignment makes every agent weakly better off and at least one strictly better off.

See [the definitions](PBLean.lean#L785-L793). Lean proves existence, not fractional efficiency or the running time of the algorithm. The formal proof maximizes a score over feasible partial assignments. The paper instead uses a bounded integer potential to count transfers.

## Checking the proof

Install [elan](https://github.com/leanprover/elan), then run these commands from the repository root. The toolchain is Lean 4.19.0. The manifest pins mathlib and its dependencies.

```sh
lake exe cache get
lake env lean -DwarningAsError=true PBLean.lean
```

For a smaller download, or if macOS cannot launch the compiled cache helper, use this in place of the first command:

```sh
lake env lean --run .lake/packages/mathlib/Cache/Main.lean get $(awk '/^import / {print $2}' PBLean.lean)
```

The final lines print the theorem type and its axioms: `propext`, `Classical.choice`, and `Quot.sound`.

## Reading the source

1. [Comparison of utilities](PBLean.lean#L61) proves that the cap on low goods preserves weak and strict improvements relative to the assigned bundle.
2. [Paths](PBLean.lean#L91) and [price bounds](PBLean.lean#L191) propagate restrictions among agents who value the same goods highly.
3. [Preparation and advance](PBLean.lean#L347) identify the next agent. [Activation and donation](PBLean.lean#L443) handle a blocked agent.
4. [Existence of a full configuration](PBLean.lean#L590) and [completion](PBLean.lean#L712) account for every good.
5. [Fairness and efficiency](PBLean.lean#L814) and [row normalization](PBLean.lean#L865) give the final theorem.
