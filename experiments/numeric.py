"""Command-line interface for the independent numeric research compiler."""
import argparse
import json
from pathlib import Path
import sys

from compiler import Diagnostic, build, compile_source, run


def execute(args):
    if args.command == "build":
        return build(args.source, args.target, args.profile, args.output, args.exports, args.unwind_tables)
    if args.command == "run":
        return run(args.source, args.input, args.entry, args.profile)
    functions = compile_source(Path(args.source).read_text())
    inference = getattr(functions, "manifest", None)
    if args.command == "api":
        return inference or {
            "scope": "arithmetic subset",
            "functions": [
                {"name": f["name"], "public": f.get("public", False),
                 "parameters": f["params"], "result": f["result"]} for f in functions
            ],
        }
    result = {"ok": True, "functions": [f["name"] for f in functions if not f.get("internal")],
              "scope": "numeric-domain subset" if inference else "arithmetic subset only"}
    if inference:
        result["inference"] = inference
    return result


def main(argv):
    parser = argparse.ArgumentParser(prog="vive numeric", description=__doc__)
    parser.add_argument("--version", action="version", version="vive 0.2.0-research (arithmetic + numeric-domain subsets)")
    sub = parser.add_subparsers(dest="command", required=True)
    for command in ("check", "api", "build", "run"):
        child = sub.add_parser(command)
        child.add_argument("source")
        child.add_argument("--json", action="store_true")
        if command in ("build", "run"):
            child.add_argument("--profile", choices=("dev", "size", "speed"), default="size")
        if command == "build":
            child.add_argument("--target", choices=("native", "wasm"), default="native")
            child.add_argument("-o", "--output")
            child.add_argument("--export", dest="exports", action="append",
                               help="keep only this external entry (repeat for several roots)")
            child.add_argument("--unwind-tables", choices=("keep", "omit"), default="keep")
        if command == "run":
            child.add_argument("--input", type=int, default=10)
            child.add_argument("--entry", default="kernel")
    args = parser.parse_args(argv)
    try:
        print(json.dumps(execute(args), indent=2))
        return 0
    except Diagnostic as error:
        diagnostic = error.as_dict()
    except (OSError, ValueError) as error:
        diagnostic = {"code": "T000", "message": str(error)}
    print(json.dumps({"ok": False, "diagnostic": diagnostic}), file=sys.stderr)
    return 1
