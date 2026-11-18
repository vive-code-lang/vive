"""Replay a captured public consumer input against supplied builds."""
import argparse
import importlib
import json
from pathlib import Path
import subprocess
import sys

if not __package__:
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from ports.observations import load_case


ADAPTERS = {
    "vorbis": "ports.ffmpeg.vorbis.check",
    "defradb-point-plan": "ports.defradb.tests.integration.point_plan",
    "aac-encoder-twoloop": "ports.ffmpeg.aac.encoder.twoloop.tests.search",
}


def replay(case, stock, build, *, reduce=None):
    captured = load_case(case)
    if captured.adapter not in ADAPTERS:
        raise ValueError(f"unknown public consumer {captured.adapter!r}")
    runner = importlib.import_module(ADAPTERS[captured.adapter])
    return runner.replay(stock, build, captured, reduce=reduce)


def main(argv=None):
    parser = argparse.ArgumentParser(prog="./dev replay", description=__doc__,
                                     epilog="Adapters: " + ", ".join(ADAPTERS))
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
