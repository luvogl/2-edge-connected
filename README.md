# 2-edge-connected

[Bounded-weights paper](bounded-weights-paper.tex) · [Lean statements](Challenge/Challenge.lean) · [Mathematical model](Challenge/Model.lean)

The comparator targets every numbered theorem, lemma, corollary, and claim in the paper. It also includes the three-vertex example and the two alternative LP benchmarks. The docstring above each target gives its LaTeX label.

## Build the statements

From the repository root, with Elan installed, run

```sh
lake exe cache get
lake build Challenge
```

The project pins Lean 4.36.0 and the Mathlib revision in the Lake manifest. The expected `sorry` warnings mark the reference theorem bodies. The shared model defines multigraphs using distinct edge labels, fractional points over the reals, and binary encodings for algorithms on rational inputs. Polynomial running times refer to deterministic stack Turing machines. In the two approximation theorems the machine is chosen after the weight-ratio bound and before the graph.

## Check a proof submission

Proofs live in topic modules under [`Solution/`](Solution/), and [Solution.lean](Solution.lean) re-exports the submitted theorems. Use the fully qualified names and signatures from [the challenge](Challenge/Challenge.lean) when adding a proof. Import `Model` for the definitions and add a public import to `Solution.lean` when introducing a module with a comparator target.

The rounding oracle composes the packing and path constructions. Normalization transfers its purchase to the original graph, and the surplus algorithm compares the tree with backups against the tree with a parity join. [Rounding modules](Solution/Rounding/) · [Normalization modules](Solution/Normalization/) · [Surplus modules](Solution/Surplus/)

The exact LP solver in `Solution/Optimization/ExactLP` is adapted from the forest-augmentation formalization at revision `ff10561`. `Solution/Optimization/RootedPurchase.lean` connects it to the bounded-weights graph and machine encodings. [Forest-augmentation source](https://github.com/luvogl/forest-augmentation/tree/ff10561706a394e266b0d1bc5c13cb05380eca3c)

```sh
lake build Solution
lake comparator
```

On macOS, for locally trusted code, run `lake comparator --inadvisably-no-sandbox`. The default Linux command uses Bubblewrap. A successful comparison checks all targets listed in [comparator.json](comparator.json) and permits only `propext`, `Quot.sound`, and `Classical.choice`. [Lake comparator documentation](https://lean-lang.org/doc/reference/latest/Build-Tools-and-Distribution/Lake/)
