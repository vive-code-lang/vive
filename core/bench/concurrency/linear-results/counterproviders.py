# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Exercise native join recovery, failed provider effects, and three dishonest grants."""
import argparse
import json
from pathlib import Path
import resource
import signal
import subprocess

HERE = Path(__file__).resolve().parent


def compare(core, products, cc, ndebug):
    units = [products / (name + ".c") for name in
             ["pair", "absence", "rejected_spawn", "reuse", "joined_unobserved"]]
    executable = products / "counterprovider"
    flags = ["-DNDEBUG"] if ndebug else []
    wrap = [f"-Wl,--wrap={name}" for name in ("pthread_join", "pwrite", "fstat", "close")]
    subprocess.run([cc, *flags, "-O3", "-flto", "-std=c11", "-pthread", "-I", core / "runtime",
                    "-include", HERE / "provider.h", *units, HERE / "counterprovider.c",
                    *wrap, "-o", executable], check=True)
    # Status, output, workers, joins, created, transferred, closed, fd0 valid,
    # fd0 content, a still-live unjoined worker in /proc, actual join attempts/successes.
    expected = {
        "honest": [1, 4602, 2, 2, 2, 2, 2, 0, 0, 0, 2, 2],
        "early":  [0, 151, 2, 1, 1, 1, 1, 0, 0, 1, 1, 1],
        "joined": [0, 151, 1, 1, 1, 0, 0, 1, 123, 0, 1, 1],
        "zero":   [0, 151, 2, 2, 2, 1, 1, 1, 123, 0, 2, 2],
        "observed-join": [0, 151, 2, 2, 2, 2, 2, 0, 0, 0, 3, 2],
        "recovery-join": [1, 123, 1, 1, 1, 1, 1, 0, 0, 0, 2, 1],
    }
    results = {}
    for label, wanted in expected.items():
        child = subprocess.Popen([executable, label], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        stdout, stderr = child.communicate(timeout=45)
        assert child.returncode == 0, (label, stderr)
        line, events = stdout.splitlines()
        observed = list(map(int, line.split()))
        assert observed == wanted, (label, observed, wanted)
        results[label] = {"pid": child.pid, "observed": observed, "events": events.strip()}
    # The fixture terminates on unexpected OS errors before publishing a false success.
    resource.setrlimit(resource.RLIMIT_CORE, (0, resource.getrlimit(resource.RLIMIT_CORE)[1]))
    for name, prefix, check in [
        ("pwrite", [1, 0, 0, 0, 0], "written == sizeof j->value"),
        ("fstat", [1, 0, 0, 0, 0], "status == 0"),
        ("close", [1, 1, 1, 1, 0], "status == 0"),
    ]:
        child = subprocess.Popen([executable, name], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        stdout, stderr = child.communicate(timeout=45)
        lines = stderr.splitlines()
        assert child.returncode == -signal.SIGABRT and not stdout, (name, child.returncode, stdout, stderr)
        assert lines[0] == " ".join(map(str, ["inject", name, 0, *prefix])) and check in lines[1], stderr
        results[name] = {"pid": child.pid, "returncode": child.returncode, "stderr": lines}
    (products / "counterproviders.json").write_text(json.dumps(results, indent=2) + "\n")
    print("Two join refusals recovered, three failed effects stopped, and three dishonest grants distinguished")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("products", type=Path)
    parser.add_argument("--core", type=Path, default=HERE.parents[2])
    parser.add_argument("--cc", default="cc")
    parser.add_argument("--ndebug", action="store_true")
    opts = parser.parse_args()
    compare(opts.core.resolve(), opts.products.resolve(), opts.cc, opts.ndebug)
