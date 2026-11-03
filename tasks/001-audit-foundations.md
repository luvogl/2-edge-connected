# Audit the pruning foundation

Audit C05 (`lem:pruning`) and its use of C04 (`thm:HN`) in the source note.
Focus on termination/base cases of decomposition at two-edge cuts, coincident ports,
virtual edges, lifting/gluing, which original edges may be charged in full, and the
polynomial construction claim. Check small multigraph edge cases when useful.

The cited external paper has not been retrieved or verified by this scaffold. If you
cannot inspect the precise theorem with available tools, keep that dependency explicitly
conditional. Distinguish an actual flaw, an omitted case, and an incomplete explanation.

Deliver a step-by-step audit in `proofs/pruning-audit.md` and a structured final report.
Name the first unsupported step, or explain the checks supporting each step. Do not
attempt to solve the general sub-two problem in this task.
