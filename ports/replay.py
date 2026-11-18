"""Replay a captured public consumer input against supplied builds."""
import argparse
import json
from pathlib import Path
import subprocess
import sys

if not __package__:
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from ports.observations import Replay, load_case
from ports.defradb.tests.integration import point_plan


def _runner(adapter: str) -> Replay:
    if adapter == point_plan.ADAPTER:
        return point_plan.replay
    ffmpeg = str(Path(__file__).resolve().parent / "ffmpeg")
    if ffmpeg not in sys.path:
        sys.path.insert(0, ffmpeg)
    from upstream.packages import find_package
    observer = find_package(adapter).observer
    if observer is None:
        raise ValueError(f"{adapter} has no registered replay")
    return observer.replay


def replay(case, stock, build, *, reduce=None):
    captured = load_case(case)
    return _runner(captured.adapter)(stock, build, captured, reduce=reduce)


def main(argv=None):
    parser = argparse.ArgumentParser(prog="./dev replay", description=__doc__)
    parser.add_argument("case", type=Path, help="directory containing case.json")
    parser.add_argument("--stock", type=Path, help="reference build (required for stock comparisons)")
    parser.add_argument("--build", type=Path, required=True, help="candidate build")
    parser.add_argument("--reduce", type=Path, metavar="OUT", help="write a reduced case to a separate directory")
    args = parser.parse_args(argv)
    try:
        report = replay(args.case, args.stock, args.build, reduce=args.reduce)
    except (KeyError, ValueError, TypeError, RuntimeError, OSError, subprocess.SubprocessError) as exc:
        parser.error(str(exc))
    print(json.dumps(report, indent=2))
    return int(args.reduce is None and report["first_difference"] is not None)


if __name__ == "__main__":
    raise SystemExit(main())
