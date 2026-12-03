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

Add the proofs to [Solution.lean](Solution.lean), importing `Model`. Use the fully qualified theorem names and signatures from [the challenge](Challenge/Challenge.lean). The submission entry point starts empty.

```sh
lake build Solution
lake comparator
```

On macOS, for locally trusted code, run `lake comparator --inadvisably-no-sandbox`. The default Linux command uses Bubblewrap. A successful comparison checks all targets listed in [comparator.json](comparator.json) and permits only `propext`, `Quot.sound`, and `Classical.choice`. [Lake comparator documentation](https://lean-lang.org/doc/reference/latest/Build-Tools-and-Distribution/Lake/)
