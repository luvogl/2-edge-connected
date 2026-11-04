# Test new repair targets against the preserved obstructions

Use the current handoff to identify what is already settled and choose the next unresolved
question within this assignment. Outside a harness job, use the handoff selected by
`runs/latest-handoff.json`, falling back to the tracked `handoffs/latest.json` seed.

Start from the supplied `.harness-input/prior-handoff.json` and its portable evidence. The previous round already
found a small-unit-cost, LP-optimal cheap-tree-pair obstruction and the stronger failure
of a universal 2L+C*f bound. Preserve those as regression cases; do not spend the new
round rediscovering the same extension failure. This does not refute O01.

Choose one concrete new target posted by branching-repair or external-coverage: the
larger double-star repair bound, or cost-bounded compatible selection on a tree quotient.
State the tested inequality and exact hypotheses before searching. If peers have not
posted yet, investigate a two-center, five-leaf double-star extension of the fixed
six-block certificate. Do not assume the old fixed-skeleton proof extends.

Use a deterministic finite search with explicit limits and seed, nonnegative rational
costs, original edge IDs, and exact cut checks. Respect the mixed-coordinate restriction.
Use installed tools only. Save a compact instance, script and independently checkable
certificate for a failure; if none appears, state the finite search bounds. Register a
small assertion-bearing reproduction check in the final report.
