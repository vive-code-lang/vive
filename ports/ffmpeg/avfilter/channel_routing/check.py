"""Compare public FFmpeg commands and channel routing's frame ownership against stock."""
import argparse
from pathlib import Path
import subprocess
import tempfile

from avfilter.linked_tests import linked_tests
from . import join_check, map_check, merge_check, split_check

HERE = Path(__file__).resolve().parent


def native_checks(build, destination, selected):
    cases = ("split_frames", "join_buffers", "merge_custody") if selected else ("split_frames", "join_buffers")
    sources = [HERE / (name + ".c") for name in cases]
    for test in linked_tests(build, destination, sources):
        result = subprocess.run([test])
        # Stock 8.1.1 drops a later AVBufferRef after an aliased input plane.
        if not selected and test.name == "join_buffers" and result.returncode == 2:
            print("Stock join reproduced the missing AVBufferRef (exit 2)")
        else:
            result.check_returncode()


def check(stock, candidate):
    map_check.check(stock, candidate)
    split_check.check(stock, candidate)
    join_check.compare(stock, candidate)
    merge_check.matrix(stock, candidate)
    with tempfile.TemporaryDirectory() as scratch:
        for exe in (stock, candidate):
            native_checks(exe.parent, Path(scratch), exe == candidate)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("candidate", type=Path)
    args = parser.parse_args()
    check(args.stock.resolve(), args.candidate.resolve())
