"""Measure the prepared string operations and the complete octet-key collection history."""
from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import gzip
import json
import os
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from prepare import AFTER, BEFORE, ROOT, product

SELECTED = {"operations": "real-utf8-octets-append-cost",
            "alignment": "real-utf8-octets-append-alignments", "map": "octet-map-cost-r3"}


def write_report(path, result):
    raw = (json.dumps(result, separators=(",", ":")) + "\n").encode()
    if path.suffix == ".gz":
        raw = gzip.compress(raw, mtime=0)
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(raw)


def count(path):
    with path.open(errors="replace") as stream:
        for line in stream:
            if line.startswith("totals:"):
                ir = int(line.split()[1])
                if ir <= 0:
                    raise ValueError(f"The marked operation collected no instructions in {path}")
                return ir
    raise ValueError(f"No collected instruction total in {path}")


def quick_inputs(panel):
    inputs = panel["inputs"]
    if panel["kind"] == "map":
        return [next(row for row in inputs if row["case"] == "ascending-16")]
    if panel["kind"] == "alignment":
        return [next(row for row in inputs if row["args"][2:4] == [3, 5])]
    names = ["scalar-2048-grow", "reserve-grows"]
    return [next(row for row in inputs if row["args"][0] == 4096 and row["args"][5] == 0),
            *(row for row in inputs if row["case"] in names)]


def actors(panel, args):
    source = panel["source"]
    historical = panel["issuer"]
    selected = []
    if args.cohort in ("all", "historical"):
        selected.extend([("historical", "vive", source, historical),
                         ("rust", "rust", source, historical), ("clang++", "cpp", source, historical)])
    if args.cohort == "clang++":
        selected.append(("clang++", "cpp", source, historical))
    if args.cohort in ("all", "frozen"):
        selected.extend([("before", "vive", source, BEFORE), ("after", "vive", source, AFTER)])
    if args.cohort == "shipping":
        selected.extend([("shipping-before", "vive", BEFORE, BEFORE), ("shipping-after", "vive", AFTER, AFTER),
                         ("shipping-rust", "rust", AFTER, AFTER), ("shipping-clang++", "cpp", AFTER, AFTER)])
    return [(name, role, revision, issuer, product(args.repo, args.cache, revision, issuer, panel["kind"]))
            for name, role, revision, issuer in selected]


def observe(job):
    panel, row, actor, output, cpp_binding = job
    name, role, source, issuer, directory = actor
    is_map = panel["kind"] == "map"
    exe = directory / (role if is_map else ("cpp" if role == "cpp" else "run"))
    args = [] if is_map else ["rust" if role == "rust" else "vive"]
    args.extend(map(str, row["args"]))
    if not is_map and role != "cpp" and (directory / "verify").is_file():
        verified = subprocess.check_output([directory / "verify", *args], text=True).rstrip("\n")
        if verified != row["frame"]:
            raise ValueError(f"Complete byte and guard check differs for {panel['name']}/{row['case']}")
    label = row["case"] if is_map else f"{row['args'][0]}-{row['case']}"
    relative = Path(panel["name"]) / name / (label + ".callgrind")
    trace = output / relative
    trace.parent.mkdir(parents=True, exist_ok=True)
    environment = None
    if role == "cpp":
        environment = dict(os.environ)
        if cpp_binding == "eager":
            environment["LD_BIND_NOW"] = "1"
        else:
            environment.pop("LD_BIND_NOW", None)
    process = subprocess.run(["valgrind", "--tool=callgrind", "--instr-atstart=no",
                              "--callgrind-out-file=" + str(trace), str(exe), *args],
                             capture_output=True, text=True, check=True,
                             env=environment)
    frame = process.stdout.rstrip("\n")
    expected = row["frame"]
    result = {"panel": panel["name"], "case": row["case"], "args": row["args"],
              "actor": name, "source": source, "issuer": issuer, "guest_ir": count(trace),
              "complete_frame_equal": frame == expected, "profile_file": str(relative)}
    if role == "cpp":
        result["clangxx_dynamic_binding"] = cpp_binding
    if role == "cpp" and not is_map:
        # The original digest starts from 33*length+capacity, then folds the
        # whole output and its poisoned suffix. Compare that same byte fold
        # after accounting for the independently observed C++ capacity.
        sample, digest = map(int, frame.split())
        old_sample, old_digest = map(int, expected.split())
        n, requested, prefix, first, stop, op, argument = row["args"]
        appended = stop - first if op == 0 else len(chr(argument).encode("utf-8")) if op == 1 else 0
        length = prefix + appended
        modulus = 1 << 64
        shift = pow(257, prefix + n + 16, modulus)
        if digest != (old_digest + (sample - old_sample) * shift) % modulus:
            raise ValueError(f"Clang++ output differs for {panel['name']}/{row['case']}")
        result["requested_initial_capacity"] = requested
        result["final_public_capacities"] = {"clang++": sample - 33 * length, "rust": old_sample - 33 * length}
        result["capacity_delta_vs_rust"] = sample - old_sample
        result["observed_frame"] = frame
    elif frame != expected:
        raise ValueError(f"{name} output differs for {panel['name']}/{row['case']}")
    result["complete_bytes_and_guard_match"] = True
    if name in ("historical", "rust"):
        result["original_ir"] = row["counts"][role]
        result["original_published"] = row["published"][role]
    return result


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("kind", choices=SELECTED)
    parser.add_argument("--repo", type=Path, default=ROOT)
    parser.add_argument("--cache", type=Path, default=Path(os.environ.get("VIVE_OCTET_IR_CACHE",
                                                                         ROOT / ".research-cache/benchmarks/octet-ir")))
    parser.add_argument("--earlier", action="store_true", help="three earlier range/scalar append source panels")
    parser.add_argument("--cpp-binding", choices=["eager", "lazy"], default="eager",
                        help="resolve the supplemental libstdc++ symbols before the measured call")
    parser.add_argument("--panel", help="one historical source panel by its recorded directory name")
    parser.add_argument("--all", action="store_true", help="all source panels and all registered input arguments")
    parser.add_argument("--cohort", choices=["all", "historical", "frozen", "shipping", "clang++"], default="all",
                        help="historical products and independent controls, fixed-source compiler pair, or shipping libraries")
    parser.add_argument("--jobs", type=int, default=1, help="independent Callgrind children")
    parser.add_argument("--raw-dir", type=Path, help="fresh directory for the raw profiles")
    parser.add_argument("--out", type=Path, help="retain the observations as JSON or JSON.gz")
    args = parser.parse_args()
    started = time.perf_counter()
    if args.earlier and args.kind != "operations":
        parser.error("the earlier source panels are ordinary append operations")
    with gzip.open(HERE / ("earlier.json.gz" if args.earlier else "original.json.gz"), "rt") as stream:
        history = [panel for panel in json.load(stream) if panel["kind"] == args.kind]
    if args.panel or not args.all or args.cohort == "shipping":
        selected = args.panel or ("typed-string-append-cost" if args.earlier else SELECTED[args.kind])
        history = [next(panel for panel in history if panel["name"] == selected)]
    jobs = []
    with tempfile.TemporaryDirectory() as temp:
        output = args.raw_dir or Path(temp)
        if args.raw_dir:
            args.raw_dir.mkdir(parents=True)
        for panel in history:
            inputs = panel["inputs"] if args.all else quick_inputs(panel)
            programs = actors(panel, args)
            jobs.extend((panel, row, actor, output, args.cpp_binding) for row in inputs for actor in programs)
        with ThreadPoolExecutor(args.jobs) as pool:
            observations = list(pool.map(observe, jobs))
    result = {"study": args.kind, "cohort": args.cohort, "all_inputs": args.all,
              "panels": [panel["name"] for panel in history], "normal_command": sys.argv[1:],
              "observations": observations, "wall_seconds_including_setup": time.perf_counter() - started}
    if args.out:
        write_report(args.out, result)
    else:
        print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
