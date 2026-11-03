"""Exact exhaustive helpers for tiny graphs, not a polynomial-time 2ECSS solver."""
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations


@dataclass(frozen=True)
class Edge:
    id: str
    u: int
    v: int
    cost: Fraction
    x: Fraction


def validate_instance(n: int, edges: list[Edge]) -> None:
    if type(n) is not int or not 2 <= n <= 7 or len(edges) > 14:
        raise ValueError("Exhaustive helpers are limited to 2-7 vertices and at most 14 original edges")
    if len({e.id for e in edges}) != len(edges):
        raise ValueError("Original edge IDs must be unique")
    for edge in edges:
        if not isinstance(edge.cost, Fraction) or not isinstance(edge.x, Fraction):
            raise ValueError("Costs and coordinates must be exact Fraction values")
        if not (0 <= edge.u < n and 0 <= edge.v < n) or edge.u == edge.v:
            raise ValueError("Invalid endpoint or loop")
        if edge.cost < 0 or not 0 <= edge.x <= 1:
            raise ValueError("Invalid cost or coordinate")


def cut_shores(n: int):
    """One shore per nontrivial cut, always containing vertex zero."""
    for mask in range(1, (1 << n) - 1, 2):
        yield frozenset(v for v in range(n) if mask & (1 << v))


def crosses(edge: Edge, shore) -> bool:
    return (edge.u in shore) != (edge.v in shore)


def feasible_point(n: int, edges: list[Edge]) -> bool:
    validate_instance(n, edges)
    return all(sum((e.x for e in edges if crosses(e, shore)), Fraction(0)) >= 2 for shore in cut_shores(n))


def is_two_edge_connected(n: int, edges: list[Edge]) -> bool:
    validate_instance(n, edges)
    return all(sum(crosses(e, shore) for e in edges) >= 2 for shore in cut_shores(n))


def spanning_trees(n: int, edges: list[Edge]):
    validate_instance(n, edges)
    for choice in combinations(range(len(edges)), n - 1):
        parent = list(range(n))

        def find(v):
            while parent[v] != v:
                v = parent[v]
            return v

        for index in choice:
            edge = edges[index]
            a, b = find(edge.u), find(edge.v)
            if a == b:
                break
            parent[a] = b
        else:
            # n-1 acyclic edges on n vertices form a spanning tree.
            yield frozenset(choice)


def minimum_disjoint_tree_pair(n: int, edges: list[Edge]):
    """Return (exact cost, first IDs, second IDs), or None when no pair exists."""
    trees = list(spanning_trees(n, edges))
    best = None
    for first_index, first in enumerate(trees):
        for second in trees[first_index + 1:]:
            if first.isdisjoint(second):
                cost = sum((edges[i].cost for i in first | second), Fraction(0))
                if best is None or cost < best[0]:
                    best = (cost, tuple(edges[i].id for i in sorted(first)), tuple(edges[i].id for i in sorted(second)))
    return best
