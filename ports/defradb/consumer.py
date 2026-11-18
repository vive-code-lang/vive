"""Rebuild the REST server's point planner and exercise its public C API."""

import argparse
import json
from pathlib import Path
import subprocess
import time

from ports.defradb.tests.integration import point_plan

HERE = Path(__file__).resolve().parent


def main(argv=None):
    from ports.defradb.natural_rest_server.point_provider import build

    parser = argparse.ArgumentParser(prog="./dev consumer defradb", description=__doc__)
    parser.add_argument("package", choices=["plan"])
    parser.add_argument("--core", type=Path, default=HERE.parents[1] / "core",
                        help="Core checkout with a built nativeC")
    point_plan.add_arguments(parser)
    args = parser.parse_args(argv)
    try:
        start = time.perf_counter_ns()
        probe = HERE / "tests/integration/point_plan.c"
        build(args.core.resolve(), args.build.resolve(), probe=probe)
        built = time.perf_counter_ns()
        report = point_plan.run(args)
    except (OSError, ValueError, subprocess.SubprocessError) as error:
        parser.error(str(error))
    report.update(build_ns=built - start, check_ns=time.perf_counter_ns() - built)
    print(json.dumps(report, indent=2))
    return int(not report["qualified"])
