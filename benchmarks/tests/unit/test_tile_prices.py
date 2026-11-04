import unittest

from benchmarks.studies.core.range_planning.tiles import prices


class TilePrices(unittest.TestCase):
    def test_worst_relative_time_uses_only_matching_training_edges(self):
        def row(group, rows, columns, two, four):
            return {"group": group, "rows": rows, "cols": columns, "element": 4,
                    "ns_per_point": {"2": [two], "4": [four]}}

        rates = prices([row("train", 16, 16, 10, 20), row("train", 24, 20, 300, 100),
                        row("train", 13, 16, 60, 20), row("test", 16, 16, 1, 90)])
        self.assertEqual(rates[(4, 2, "full")], 3072)
        self.assertEqual(rates[(4, 4, "full")], 2048)
        self.assertEqual(rates[(4, 4, "row")], 1024)
