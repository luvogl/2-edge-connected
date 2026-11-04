# Research state

This is the manually maintained snapshot of the November 3 findings. The current
automatic handoff, selected by `runs/latest-handoff.json` and supplied to workers as
`.harness-input/prior-handoff.json`, carries subsequent results and next questions.
Completion updates that local handoff without promoting the ledger or rewriting this file.

Imported on 2026-11-03 from the user's October 2026 working note
`notes/2ECSS_Special_Cases_Proofs.tex`. The note is preserved byte-for-byte, with a SHA-256
record in `notes/source-provenance.json`. The imported ledger remains source-reported. Agent audits from completed rounds are summarized below and still require human review.

## Reported special cases

All rows refer to a specified feasible bounded cut-LP point x and L=c^T x.
These are statements reported in the source, with audit status **not started**.

| Condition | Reported cost guarantee | Claim / source label |
| --- | --- | --- |
| Every x_e <= 1/2 | (7/4)L | C03 / thm:halfbounded |
| Every x_e in {0,1/2,1} | (7/4)L | C07 / cor:halfintegral |
| Every positive x_e >= 4/9 | (63/32)L | C08 / cor:four-ninths |
| x_e in [0,1/2] union {1}; (V,F) bridgeless | f+(7/4)(L-f) <= (7/4)L | C11 / cor:unit-bridgeless |
| f >= delta_0 L for a fixed delta_0 > 0 | (2-delta_0)L | C10 / cor:expensive-unit |
| Two underlying-edge-disjoint spanning trees of total cost <= 2L | (39/20)L | C14 / thm:two-tree-195 |

The note's 2L-f baseline (C09) and substantial-unit-cost consequence do not need the
special coordinate restriction. The two-tree theorem also allows arbitrary feasible
coordinates. Source prerequisites and labels are indexed in the claim ledger.

## Uncovered regime

The note explicitly does not prove a constant below two for all feasible
x_e in [0,1/2] union {1}. Its stated boundary includes the regime where:

- Unit-edge cost is small relative to L.
- Unit-edge components contain bridges.
- Substantial fractional LP cost has coordinates below 1/2.
- No underlying-edge-disjoint tree pair has total cost at most 2L.

This describes a gap in the current approach; the scaffold asserts neither that this
regime is empty nor that it contains a counterexample to any approximation guarantee.
Arc-disjoint rooted arborescences cannot substitute for the required undirected tree pair.

## Original first-round priorities

1. Audit the two-edge-cut pruning proof (C05), including the exact external uniform-cover
   statement (C04); report unverified source hypotheses rather than assuming them.
2. Search small exact instances for obstructions to the cheap-tree-pair extension,
   explicitly distinguishing that extension from the open approximation objective.
3. Analyze the structure of unit-edge bridges and propose one precisely stated repair
   lemma or a concrete obstruction in the residual regime.

## Completed round and next-round handoff

Round `20261103T154220Z-36390831` completed eight exploration jobs, eight discussion
jobs, a verifier, and a coordinator. Its findings are recorded in `handoffs/latest.json`,
with exact assumptions, scoped refutations, unresolved gaps, and evidence hashes.
Review status: **human review pending**. O01 remains open. This state update records
agent-reported findings; it does not independently certify them or promote the ledger.

Candidate results include repaired pruning boundary cases, the unit-capacitated branching
argument, path/star repair, and a 4/3 certificate for the fixed six-block double-star
skeleton {01,02,03,14,15}. The latter is not a result for arbitrary trees. External
coverage results characterize lifting compatibility and give a restricted two-component
cost bound; general affordable compatible rounding remains open.

The cheap-tree-pair extension fails even at an LP-optimal point with small positive
unit-edge cost. This refutes that route, not the sub-two approximation objective.
Other scoped failures include arbitrary quotient lifting, incidence-only tests,
selected-only repair credit, automatic pairing, and extended half-integrality.
The branching-repair quotient bound was corrected to require surviving coordinates
at most 1/2; retain that hypothesis in every use.

Next work should prioritize larger double-star skeletons, cost-bounded compatible
rounding on a tree quotient, and cycle groupings when partner matching fails. Review
pruning virtual-edge bookkeeping, the fixed-matrix certificate's completeness, and
exact external theorem citations before promoting any candidate. The previous verifier
did not rerun every large experiment; successful completion is not complete verification.

The portable bundle is at `runs/20261103T154220Z-36390831/bundle/`; it preserves all
18 completed job workspaces, reports and patches, plus the board evidence. Its manifest
hash is pinned in the handoff. It is a local evidence artifact, not part of Git history.
This bundle is the tracked starting handoff. An active automatic handoff takes precedence.
When moving machines, restore the active pointer, its handoff and its referenced bundle
at the same relative paths. The harness verifies their hashes before any model jobs start.
