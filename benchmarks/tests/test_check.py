import contextlib
import io
from pathlib import Path
import platform
import subprocess
import tempfile
import unittest

from benchmarks.catalog import Case
from benchmarks.measure import check


class GroupedNativeChecks(unittest.TestCase):
    def test_shape_state_and_failures_are_isolated(self):
        native = Path(__file__).resolve().parents[1] / "native"
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            workload = root / "workload.cpp"
            workload.write_text("""
#include "bench.hpp"
#include <csignal>
#include <iostream>
static int visits;
bench::Sample bench::exercise(void *symbol, const Settings &s) {
    require(visits++ == int(s.calls), "inherited fixture state");
    if (s.shape == "broken") throw std::runtime_error("refusal witness");
    if (s.shape == "signal") std::raise(SIGTERM);
    if (s.shape == "unexpected output") std::cout << "fixture diagnostic" << std::endl;
    auto op = reinterpret_cast<int (*)(int)>(symbol);
    return {1, std::uint64_t(op(s.shape == "wrong" ? 7 : 12))};
}
""")
            provider = root / "provider.c"
            provider.write_text("int same(int x) { return x; }\nint changed(int x) { return x + (x == 7); }\n")
            driver, library = root / "driver", root / "provider"
            darwin = platform.system() == "Darwin"
            subprocess.run(["clang++", "-std=c++17", "-I", native, native / "driver.cpp", workload,
                            *([] if darwin else ["-ldl"]), "-o", driver], check=True)
            subprocess.run(["clang", "-dynamiclib" if darwin else "-shared", "-fPIC", provider,
                            "-o", library], check=True)
            arms = {arm: {"library": library, "symbol": "changed" if arm == "cpp" else "same"}
                    for arm in ("before", "after", "cpp", "rust")}
            products = {"stateful": {"driver": driver, "arms": arms, "batch_checks": True, "stream_samples": True}}
            cases = [Case(shape, "stateful", shape, "call", 1, 1)
                     for shape in ("first shape", "broken", "signal", "wrong", "last shape")]
            with contextlib.redirect_stdout(io.StringIO()):
                passed, failures = check(cases, products, 71, 1)
            self.assertEqual(passed, {"first shape": 12, "last shape": 12})
            self.assertIn("calls 0: refusal witness", failures["broken"])
            self.assertIn("signal", failures["signal"])
            self.assertIn("one-call checksums differ", failures["wrong"])
            self.assertIn("'cpp': 8", failures["wrong"])
            cases = [Case(shape, "stateful", shape, "call", 1, 1) for shape in ("first", "unexpected output", "last")]
            with contextlib.redirect_stdout(io.StringIO()):
                passed, failures = check(cases, products, 71, 1)
            self.assertEqual(passed, {"first": 12, "last": 12})
            self.assertEqual(set(failures), {"unexpected output"})
