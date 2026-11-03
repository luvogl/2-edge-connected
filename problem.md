# Weighted 2-edge-connected spanning subgraph research

Let G=(V,E) be a loopless undirected graph, allowing distinct parallel original edges.
Costs c_e are nonnegative rational numbers; an original edge can be bought at most once.
Find H subseteq E with at least two selected edges across every nontrivial cut.

The bounded cut relaxation is

\[
x(\delta(U))\ge 2\quad(\varnothing\ne U\subsetneq V),\qquad 0\le x_e\le1.
\]

For a specified feasible x, let L=c^T x, F={e:x_e=1}, f=c(F), and
D_x=(V,supp x). If x is optimal, L is the LP optimum. K(D) denotes edges that belong
to cuts of cardinality two in D. Bridgeless components may include isolated vertices.

The supplied working note develops six special cases; see `state.md` and
`claims/ledger.json`. The initial research direction is to understand the residual regime
for x_e in [0,1/2] union {1}, and whether an additional structural or repair lemma yields
a uniform factor strictly below two. This is an open objective, not an imported result.

Before extending the arguments, audit their foundations and the hypotheses of the cited
external results. Any proposed counterexample must identify the exact statement it
refutes and satisfy that statement's assumptions. Counterexamples to a proof strategy
must not be described as refuting an approximation theorem.
