# Audit the pruning foundation

Use the current handoff to identify what is already settled and choose the next unresolved
question within this assignment. Outside a harness job, use the handoff selected by
`runs/latest-handoff.json`, falling back to the tracked `handoffs/latest.json` seed.

Audit C05 (`lem:pruning`) and its use of C04 (`thm:HN`) in the source note.
Focus on termination/base cases of decomposition at two-edge cuts, coincident ports,
virtual edges, lifting/gluing, which original edges may be charged in full, and the
polynomial construction claim. Check small multigraph edge cases when useful.

The previous round retrieved Haddadan–Newman and checked the applicability of its
Theorem 1.1, including parallel inputs and single-use outputs; it did not reconstruct
the full published proof. Start from the supplied `.harness-input/prior-handoff.json` and its preserved foundation
and verifier evidence. Focus on the remaining virtual-edge bookkeeping and boundary-case
review; keep any source dependency you cannot inspect explicitly conditional. Distinguish an actual flaw, an omitted case, and an incomplete explanation.

Deliver a step-by-step audit in `proofs/pruning-audit.md` and a structured final report.
Name the first unsupported step, or explain the checks supporting each step. Do not
attempt to solve the general sub-two problem in this task.
