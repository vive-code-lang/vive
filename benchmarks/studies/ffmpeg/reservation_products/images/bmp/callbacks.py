#!/usr/bin/env python3
"""Count registered BMP callbacks and their palette/row helpers on the original media."""
import argparse
from functools import lru_cache
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
FFMPEG = HERE.parents[2]
ROOT = FFMPEG.parents[2]
sys.path.insert(0, str(FFMPEG))
from model import cache_path
from reservation_products.guest import execute, instructions, service_work
from reservation_products.images.bmp.driver import program
from reservation_products.images.download import fetch

CALLBACK = {"parse": "bmp_parse", "decode": "bmp_decode_frame", "encode": "bmp_encode_frame"}
ABSENT = {("numbers", "parse"), ("small", "decode"), ("rle8", "encode")}
HELPERS = ("vive_bmp_encode_palette", "vive_bmp_encode_rows")
FFMPEG_PIN = "239f2c733de417201d7ad3b3b8b0d9b63285b2b1"


def profile_counts(profile, gate, callback):
    lines = profile.read_text().splitlines()
    if "events: Ir" not in lines:
        raise ValueError(f"unexpected Callgrind event in {profile}")
    total = int(next(line.split()[1] for line in lines if line.startswith("summary:")))
    if gate == "absent":
        if total or "totals: 0" not in lines:
            raise ValueError(f"the missing BMP symbol collected instructions in {profile}")
    elif not total or total != instructions(profile):
        raise ValueError(f"the registered BMP callback did not collect a positive instruction count in {profile}")

    # Callgrind prints the inclusive callee charge on the first cost line following calls=.
    # Only the other cost lines in the named function contribute to its exclusive instruction count.
    own = dict.fromkeys(HELPERS, 0)
    function, edge = None, False
    for line in lines:
        if line.startswith("positions:"):
            columns = len(line.split()) - 1
        elif line.startswith("fn="):
            function, edge = line[3:], False
        elif line.startswith("calls="):
            edge = True
        elif line and line[0] in "*+-0123456789":
            if not edge and function in own:
                own[function] += int(line.split()[columns])
            edge = False
    calls, _ = service_work(profile, (callback, *HELPERS))
    return {"ir": total, "calls": calls[callback], "helper_calls": {name: calls[name] for name in HELPERS},
            "exclusive_ir": own}


@lru_cache
def symbols(binary):
    output = subprocess.check_output(["nm", "-n", binary], text=True)
    return {parts[2]: parts[0] for line in output.splitlines() if len(parts := line.split()) == 3}


def historical_inputs(work):
    if (work / "cases.json").is_file():
        return json.loads((work / "cases.json").read_text())
    return {c["key"]: {"width": c["width"], "height": c["height"], "format": c["fmt"], "roles": c["roles"],
                       "repeats": {"bmp": c["frames"], "raw": c.get("raw_frames")}}
            for c in json.loads((work / "inputs.json").read_text())}


def builds(args):
    if args.retained:
        return args.retained / "programs", args.retained / "work", args.golden or args.retained / "golden"
    base = args.cache / "historical/reservation-products/bmp"
    role = "baseline" if args.family == "r23" else "padded-external"
    if not (base / args.origin / role / "ffmpeg").is_file():
        archive = fetch(args.cache / "n8.1.1.tar.gz", f"https://codeload.github.com/FFmpeg/FFmpeg/tar.gz/{FFMPEG_PIN}")
        argv = [sys.executable, FFMPEG / "reservation_products/prepare.py", "build", "bmp",
                "--arm", args.origin, "--cache", args.cache, "--archive", archive, "--cc", args.cc,
                "--jobs", str(args.jobs)]
        if args.origin == "official":
            official = fetch(args.cache / "ffmpeg-8.1.1.tar.xz", "https://ffmpeg.org/releases/ffmpeg-8.1.1.tar.xz")
            argv.extend(["--tool", "official-archive=" + str(official)])
        subprocess.run(argv, check=True)
    return base / args.origin, base / "inputs", args.golden


def selection(args, cases):
    if args.family == "r23":
        pairs = [(key, role) for key, case in cases.items() for role in case["roles"]]
        default = ABSENT
        arms = ("stock", "external", "local")
    else:
        pairs = [(key, "encode") for key in ("rle4", "rle8", "small")]
        default = {("rle4", "encode")}
        arms = ("stock", "baseline", "mapped", "padded")
        if not args.retained:
            arms += ("mapped-external", "padded-external")
    selected = set(tuple(value.split("/")) for value in args.case) if args.case else set(pairs) if args.full else default
    if not selected <= set(pairs) or not set(args.arm) <= set(arms):
        raise ValueError("unknown BMP input/role or registration")
    return [pair for pair in pairs if pair in selected], args.arm or arms


def measure(args, directory):
    products, work, golden = builds(args)
    cases = historical_inputs(work)
    pairs, arms = selection(args, cases)
    result = []
    for key, role in pairs:
        case = cases[key]
        kind = "raw" if role == "encode" else "bmp"
        repeats = case["repeats"][kind] if args.full else 1
        source = work / (key + ("-stream." if args.full else ".") + kind)
        target = directory / (key + "-" + role)
        target.mkdir(parents=True, exist_ok=True)
        stock = target / "stock.out"
        tool = "ffprobe" if role == "parse" else "ffmpeg"
        execute(program(products / "stock" / tool, case, role, source), stock, target / "stock.stderr")
        expected = stock.read_bytes()
        if golden:
            original = (golden / (key + "-" + role + ".out")).read_bytes()
            if expected != (original if args.full else original[:len(expected)]):
                raise ValueError(f"the complete stock {key}/{role} output differs from the retained original")
        for arm in arms:
            name = "baseline" if arm == "local" and not args.retained else arm
            folder = args.stock_symbols if arm == "stock" and args.stock_symbols else products / name
            argv = program(folder / tool, case, role, source)
            if arm == "stock" and (folder / (argv[0].name + "_g")).is_file():
                argv[0] = folder / (argv[0].name + "_g")
            callback = CALLBACK[role]
            table = symbols(argv[0])
            if callback not in table:
                raise ValueError(f"{argv[0]} lacks the measured symbol {callback}. Supply the original --stock-symbols directory for stripped stock programs.")
            negative = (key, role) in (ABSENT if args.family == "r23" else {("rle8", "encode")})
            gates = ("registered", "absent") if arm == "stock" and negative else ("registered",)
            for gate in gates:
                symbol = callback if gate == "registered" else "bmp_counter_absent"
                if gate == "absent" and symbol in table:
                    raise ValueError(f"{symbol} unexpectedly exists in {argv[0]}")
                stem = target / (arm + "-" + gate)
                profile = stem.with_suffix(".callgrind")
                options = [args.valgrind, "--tool=callgrind", "--collect-atstart=no", "--collect-systime=no",
                           "--toggle-collect=" + symbol, "--dump-instr=yes", "--compress-strings=no",
                           "--compress-pos=no", "--cache-sim=no", "--branch-sim=no",
                           "--callgrind-out-file=" + str(profile), "--log-file=" + str(stem.with_suffix(".log"))]
                observed = stem.with_suffix(".out")
                execute([*options, *argv], observed, stem.with_suffix(".stderr"))
                if observed.read_bytes() != expected:
                    raise ValueError(f"{key}/{role}/{arm}/{gate} differs from the complete stock output")
                observed.unlink()
                counts = profile_counts(profile, gate, callback)
                result.append({"input": key, "role": role, "arm": arm, "gate": gate, "symbol": symbol,
                               "symbol_address": table.get(symbol), "input_repetitions": repeats,
                               "output_bytes": len(expected), "original_output_checked": bool(golden), **counts})
    return result


def regrade(folder):
    rows = json.loads((folder / "rows.json").read_text())
    for row in rows:
        stem = "-".join(row[key] for key in ("input", "role", "arm", "gate"))
        observed = profile_counts(folder / (stem + ".callgrind"), row["gate"], CALLBACK[row["role"]])
        if row["ir"] != observed["ir"]:
            raise ValueError(f"{stem} differs from its recorded original count")
        row.update(observed)
        row.pop("argv", None)
        row.pop("program", None)
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("family", choices=("r23", "r24"))
    parser.add_argument("--cache", type=Path, default=os.environ.get("VIVE_FFMPEG_CACHE"))
    parser.add_argument("--origin", choices=("git", "official"), default="git")
    parser.add_argument("--retained", type=Path, help="Original reservation directory containing programs, work and golden")
    parser.add_argument("--stock-symbols", type=Path, help="Original symbolized stock FFmpeg and FFprobe directory")
    parser.add_argument("--golden", type=Path, help="Independently preserved original complete outputs")
    parser.add_argument("--traces", type=Path, action="append", help="Regrade an original callback profile directory with rows.json")
    parser.add_argument("--full", action="store_true", help="Use all original cases and original 4, 12 or 256 input repetitions")
    parser.add_argument("--case", action="append", default=[], metavar="INPUT/ROLE")
    parser.add_argument("--arm", action="append", default=[])
    parser.add_argument("--artifacts", type=Path)
    parser.add_argument("--cpu", type=int)
    parser.add_argument("--cc", default="clang-18")
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--valgrind", default="valgrind")
    args = parser.parse_args()
    args.cache = cache_path(args.cache)
    if args.cpu is not None:
        os.sched_setaffinity(0, {args.cpu})
    with tempfile.TemporaryDirectory(prefix="vive-bmp-callbacks-") as temp:
        directory = (args.artifacts or Path(temp)).resolve()
        directory.mkdir(parents=True, exist_ok=True)
        if args.traces:
            rows = []
            for folder in args.traces:
                group = folder.parent.name if folder.name == "instructions" else folder.name
                rows.extend({**row, "trace_group": group} for row in regrade(folder))
        else:
            rows = measure(args, directory)
        report = {"family": args.family, "origin": "original traces" if args.traces else "retained products" if args.retained else args.origin,
                  "denominator": "original streams" if args.full or args.traces else "one copy of each input",
                  "rows": rows}
        output = json.dumps(report, indent=2) + "\n"
        if args.artifacts:
            (directory / "counts.json").write_text(output)
        print(output, end="")


if __name__ == "__main__":
    main()
