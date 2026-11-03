from fractions import Fraction as F
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from experiments.small_graphs import Edge, cut_shores, feasible_point, is_two_edge_connected, minimum_disjoint_tree_pair
from tools.check_project import check


class ProjectTests(unittest.TestCase):
    def test_source_and_claim_index(self):
        check(Path(__file__).resolve().parents[1])

    def test_parallel_edges_remain_distinct(self):
        edges = [Edge("a", 0, 1, F(2), F(1)), Edge("b", 0, 1, F(3), F(1))]
        self.assertTrue(feasible_point(2, edges))
        self.assertTrue(is_two_edge_connected(2, edges))
        pair = minimum_disjoint_tree_pair(2, edges)
        self.assertEqual(pair[0], 5)
        self.assertEqual(set(pair[1] + pair[2]), {"a", "b"})

    def test_fractional_triangle_with_parallel_edges(self):
        edges = [Edge(f"{u}-{v}-{k}", u, v, F(1), F(1, 2))
                 for u, v in ((0, 1), (1, 2), (0, 2)) for k in range(2)]
        self.assertTrue(feasible_point(3, edges))
        pair = minimum_disjoint_tree_pair(3, edges)
        self.assertEqual(pair[0], 4)
        self.assertFalse(set(pair[1]) & set(pair[2]))

    def test_unit_triangle_has_no_disjoint_tree_pair(self):
        edges = [Edge(str(i), u, v, F(1), F(1)) for i, (u, v) in enumerate(((0, 1), (1, 2), (0, 2)))]
        self.assertTrue(feasible_point(3, edges))
        self.assertTrue(is_two_edge_connected(3, edges))
        self.assertIsNone(minimum_disjoint_tree_pair(3, edges))

    def test_infeasible_point_and_duplicate_purchase_rejected(self):
        edge = Edge("a", 0, 1, F(1), F(1))
        self.assertFalse(feasible_point(2, [edge]))
        self.assertFalse(is_two_edge_connected(2, [edge]))
        with self.assertRaisesRegex(ValueError, "unique"):
            feasible_point(2, [edge, edge])

    def test_exact_arithmetic_and_search_limits(self):
        edges = [Edge(str(i), 0, 1, F(1, 3), F(2, 3)) for i in range(3)]
        self.assertTrue(feasible_point(2, edges))
        self.assertEqual(minimum_disjoint_tree_pair(2, edges)[0], F(2, 3))
        with self.assertRaises(ValueError):
            feasible_point(8, edges)
        with self.assertRaisesRegex(ValueError, "exact"):
            feasible_point(2, [Edge("float", 0, 1, 0.5, F(1))])

    def test_cut_enumeration_has_one_representative_per_pair(self):
        shores = list(cut_shores(4))
        self.assertEqual(len(shores), 7)
        self.assertTrue(all(0 in shore and len(shore) < 4 for shore in shores))


if __name__ == "__main__":
    unittest.main()
