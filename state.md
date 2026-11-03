# Initial research state

Imported on 2026-11-03 from the user's October 2026 working note
`notes/2ECSS_Special_Cases_Proofs.tex`. The note is preserved byte-for-byte, with a SHA-256
record in `notes/source-provenance.json`. This scaffold has not audited the mathematics.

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

## First round

1. Audit the two-edge-cut pruning proof (C05), including the exact external uniform-cover
   statement (C04); report unverified source hypotheses rather than assuming them.
2. Search small exact instances for obstructions to the cheap-tree-pair extension,
   explicitly distinguishing that extension from the open approximation objective.
3. Analyze the structure of unit-edge bridges and propose one precisely stated repair
   lemma or a concrete obstruction in the residual regime.

No research round has been run. Agent reports will be saved separately, reviewed, and
then used for an explicit update of this file.
