# Test the cheap-tree extension

Search a deliberately bounded family of small loopless multigraphs with nonnegative
rational costs and a specified feasible x in [0,1/2] union {1}. Focus on points with
L > 0, 0 < f <= L/10, and at least one bridge in (V,F). The 1/10 threshold is an
explicit experimental cutoff, not a hypothesis imported from the note. Investigate
whether this family contains points with no underlying-edge-disjoint tree pair
of total cost <= 2L.

The unrestricted extension is already false for a unit-valued triangle (a fixture
in the project tests); rediscovering that does not address the small-unit-cost regime.
No tree-pair theorem for this residual family is asserted by the note. Preserve
original edge IDs. Verify all cut inequalities exactly and compute/explain the minimum
cost tree pair by exhaustive enumeration only on suitably small graphs. Infeasibility
of the LP or violation of the coordinate restriction disqualifies a proposed example.

Use a deterministic, finite search with stated limits and seed, without installing a
solver. The project provides tiny exact helpers in `experiments/small_graphs.py`.
Save the search script and, if found, a compact instance and independently checkable
certificate. An obstruction to the cheap-tree route is not a counterexample to a
sub-two approximation theorem. If no obstruction is found, state the search bounds.
