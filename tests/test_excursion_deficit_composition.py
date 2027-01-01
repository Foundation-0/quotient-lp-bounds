"""Tests for studies/excursion_deficit_composition/verify_excursion_deficit.py."""

import importlib.util
import unittest
from fractions import Fraction as Q
from pathlib import Path

PATH = (Path(__file__).resolve().parent.parent / "studies" / "excursion_deficit_composition"
        / "verify_excursion_deficit.py")
SPEC = importlib.util.spec_from_file_location("verify_excursion_deficit", PATH)
V = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(V)


class DipSystem(unittest.TestCase):
    def test_report_numbers(self):
        report, _ = V.dip_report()
        self.assertEqual([s["states"] for s in report["systems"]], [32, 302, 3002])
        self.assertEqual({s["inequalities"] for s in report["systems"]}, {25})
        self.assertEqual(report["primal"], "-1/2")
        self.assertEqual(report["dual"], "-1/2")
        self.assertEqual([r["feasible"] for r in report["horizons"]], [True] * 5 + [False] * 3)

    def test_no_ordinary_potential(self):
        dist, cycle = V.least_to(V.DIP, V.endpoints(V.DIP))
        self.assertIsNone(dist)
        self.assertEqual(cycle, [("D", Q(-1, 4), "D")])

    def test_class_count_is_not_a_cycle_length_bound(self):
        self.assertEqual(len(V.endpoints(V.DIP)), 6)
        self.assertEqual(V.shortest_refuting_length(V.DIP, 5), 8)

    def test_potential_checker_rejects_every_lowered_tight_vertex(self):
        phi, _ = V.solve(V.DIP, 2, ["G"])
        tight = {f[0] for f in V.lift(V.DIP, 2) if phi[f[2]] == phi[f[0]] + f[1]}
        self.assertTrue(tight)
        for v in sorted(tight):
            bad = dict(phi)
            bad[v] -= Q(1, 1000)
            with self.assertRaises(V.CheckFailed):
                V.check_potential(V.DIP, 2, ["G"], bad)


class Triangle(unittest.TestCase):
    def test_cycle_and_multipliers(self):
        report, cycle = V.triangle_report()
        self.assertFalse(report["feasible"])
        self.assertEqual(report["combined_right_side"], "-1")
        self.assertEqual(sorted(cycle), sorted(V.TRIANGLE))

    def test_cycle_checker_rejects_wrong_cycles(self):
        _, cycle = V.triangle_report()
        for bad in ([], cycle[:2], cycle[::-1]):
            with self.assertRaises(V.CheckFailed):
                V.check_refuting_cycle(V.TRIANGLE, 2, bad)
        with self.assertRaises(V.CheckFailed):
            V.check_refuting_cycle(V.TRIANGLE, 1, cycle)


class Remaining(unittest.TestCase):
    def test_tight_length_family(self):
        self.assertEqual([r["shortest_refuting_cycle"] for r in V.length_report()],
                         list(range(2, 10)))

    def test_random_instances_with_a_second_seed(self):
        report = V.random_report(500, 7)
        self.assertGreater(report["infeasible"], 0)
        self.assertGreater(report["zero_gap"], 0)

    def test_unbounded_example(self):
        self.assertEqual(V.unbounded_report()["largest_run_checked"], 64)


if __name__ == "__main__":
    unittest.main()
