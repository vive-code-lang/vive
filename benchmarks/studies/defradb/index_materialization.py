"""Build a persistent index on 65 stored documents and verify it after reopening."""
import argparse
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT))
from benchmarks.studies.defradb.rust76_apps import add_build_options, prepare
from benchmarks.studies.defradb.storage import index_materialization


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    add_build_options(parser)
    parser.add_argument("--original", type=Path, help="use a supplied Rust76 CLI")
    parser.add_argument("--candidate", type=Path, help="also run a supplied substituted Rust76 CLI")
    parser.add_argument("--samples", type=int, default=3, help="independent closed-store copies per program")
    parser.add_argument("--artifacts", type=Path, help="retain server logs and report.json here")
    args = parser.parse_args()
    if args.samples < 1:
        parser.error("--samples must be positive")
    if args.candidate and not args.original:
        parser.error("--candidate requires --original")
    if args.original:
        build, setup = None, "supplied programs"
    else:
        args.cache = args.cache.resolve()
        programs, build, setup = prepare(args)
        args.original, args.candidate = programs["original"], programs["candidate"]
    report = {"study": "defradb-index-materialization", "setup": setup, "build": build}
    with TemporaryDirectory() as temporary:
        out = args.artifacts.resolve() if args.artifacts else Path(temporary)
        out.mkdir(parents=True, exist_ok=True)
        if not args.prepare_only:
            report["result"] = index_materialization(out, args)
        text = json.dumps(report, indent=2) + "\n"
        if args.artifacts:
            (out / "report.json").write_text(text)
        print(text, end="")


if __name__ == "__main__":
    main()
