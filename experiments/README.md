# Small exact experiments

`small_graphs.py` supplies exact cut checks and exhaustive spanning-tree-pair enumeration
for graphs with 2-7 vertices and at most 14 distinct original edges. It uses Python's
`Fraction` and no external solver. Complexity is exponential; it is an inspection helper,
not an implementation of the source note's polynomial-time algorithms.

Preserve edge IDs, graph inputs, cost/coordinate fractions, seeds, and exact commands.
Verify all assumptions before calling an instance a counterexample. Finite search can
refute a precisely stated universal claim but cannot prove one by absence of examples.
