# Unit-edge bridges in the residual regime

Use the current handoff to identify what is already settled and choose the next unresolved
question within this assignment. Outside a harness job, use the handoff selected by
`runs/latest-handoff.json`, falling back to the tracked `handoffs/latest.json` seed.

Start from the prior path and supplied-pairing candidates in the supplied `.harness-input/prior-handoff.json`. Focus on cycle groupings when no qualifying partner matching exists. Keep the old path result as an input with its explicit hypotheses, rather than repeating its discovery.

Study feasible x in [0,1/2] union {1} whose unit-edge graph has bridges. Use the
source's contraction argument and 2L-f baseline as conditional ingredients, with
their hypotheses recorded, and identify exactly why they do not settle this case.

Propose one precise intermediate lemma involving unit-edge bridges, residual cut
requirements after contraction, or fractional repair cost. Explain which quantified
condition would produce a constant below two, what cost is paid, and whether that
condition is established or merely conjectured. Do not assume a cheap underlying-edge-
disjoint tree pair exists. Do not replace it with an arc-disjoint branching pair.

Save a focused argument or obstruction in `proofs/unit-bridge-structure.md`. Return a
conditional result and explicit gaps rather than an unsupported general theorem.
