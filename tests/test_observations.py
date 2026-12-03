from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from core.tools.observations import InvalidInput, first_difference, load_case, run_case, save_case


class ObservationTests(unittest.TestCase):
    def test_reduce_without_changing_failure(self):
        def compare(options, data):
            if not data.startswith(b"\xff"):
                raise InvalidInput("missing header")
            count = options["count"]
            expected = {"cursor": count, "channels": [0.0]}
            actual = {"cursor": count if b"A" in data else 0,
                      "channels": [-0.0 if b"B" in data else 0.0]}
            return first_difference(expected, actual)

        data = b"\xffA1234B5678"
        options = {"count": 5}
        with TemporaryDirectory() as tmp:
            out = Path(tmp) / "small"
            save_case(tmp, "test", options, data, compare(options, data))
            result = run_case(tmp, "test", compare, reduce=out)
            self.assertEqual(load_case(out).data, b"\xffAB")
            self.assertEqual(result["first_difference"]["path"], ["channels", 0])
            self.assertEqual(run_case(out, "test", compare)["first_difference"], result["first_difference"])
            self.assertEqual(load_case(tmp).data, data)
