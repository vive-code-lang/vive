"""Run upstream FATE on configured FFmpeg builds and compare their original verdicts."""
import argparse
from collections import Counter
import csv
import json
from pathlib import Path
import re
import shlex
import subprocess


HERE = Path(__file__).resolve().parent
SUITES = ("software", "local", "external", "hardware")


def launch(command, build, log):
    with log.open("w") as output:
        return subprocess.run(command, cwd=build, stdout=output,
                              stderr=subprocess.STDOUT).returncode


def catalog(command, build, log, samples):
    code = launch([*command, "-s", "SAMPLES=" + str(samples), "fate-list", "fate-vive-hardware-list"],
                  build, log)
    lines = log.read_text(errors="replace").splitlines()
    hardware = next((set(line.split()[1:]) for line in lines if line.startswith("FATE_HARDWARE ")), None)
    if code or hardware is None:
        raise RuntimeError(f"FATE catalog exited {code} in {build}. See {log}")
    names = {line for line in lines if re.fullmatch(r"fate-[^\s]+", line)}
    return {"software": names - hardware, "hardware": hardware}


def snapshots(directory):
    return {path: path.stat().st_mtime_ns for path in directory.glob("*.rep")}


def cases_missing_references(log, missing):
    targets = set()
    for line in log.splitlines():
        if "/tests/fate-run.sh " not in line:
            continue
        script, target, _, _, _, _, _, ref, *_ = shlex.split(line)
        expected = Path(ref) if ref else Path(script).parent / "ref/fate" / target.removeprefix("fate-")
        if expected in missing:
            targets.add(target)
    return targets


def outcomes(build, out, selected, before, groups, samples):
    directory = build / "tests/data/fate"
    statuses = {}
    log = (out / "make.log").read_text(errors="replace")
    missing_refs = re.findall(r"^reference file '(.+)' not found$", log, re.MULTILINE)
    missing_cases = cases_missing_references(log, set(map(Path, missing_refs))) if missing_refs else set()
    errors = [line for line in log.splitlines()
              if re.match(r"(?:g?make)(?:\[\d+\])?: \*\*\*", line)]
    for group, names in groups.items():
        for name in names:
            state = "not-selected"
            if name in selected:
                state = "no-result"
                label = name.removeprefix("fate-")
                report = directory / (label + ".rep")
                if report.is_file() and report.stat().st_mtime_ns != before.get(report):
                    subject, code, _ = report.read_text().split(":", 2)
                    if subject != label:
                        raise ValueError(f"{report} reports {subject!r} instead of {label!r}")
                    state = "pass" if code == "0" else "fail:" + code
                    if code != "0":
                        err = directory / (label + ".err")
                        diagnostic = err.read_text(errors="replace") if err.exists() else ""
                        if name in missing_cases:
                            state = "missing-reference"
                        elif (samples and str(samples) in diagnostic
                              and "No such file or directory" in diagnostic):
                            state = "missing-sample"
            statuses[name] = (group, state)
    return statuses, missing_refs, errors


def run(build, out, args):
    out.mkdir(parents=True, exist_ok=True)
    command = [args.make, "--no-print-directory", "-f", "Makefile", "-f", str(HERE / "catalog.mak"),
               "GEN=no", "IGNORE_TESTS=", "REPORT=standard"]
    local = catalog(command, build, out / "catalog-local.log", "")
    # The upstream catalog is conditional on SAMPLES being set. Some API tests
    # do not use FATE_EXTERN, and some external lists also contain local tests.
    full = catalog(command, build, out / "catalog-full.log", args.samples or build)
    groups = {"local": local["software"], "external": full["software"] - local["software"],
              "hardware": full["hardware"]}
    available = set.union(*groups.values())
    if args.target:
        selected = set(args.target) & available
        if (selected & groups["external"]) and not args.samples:
            raise ValueError("external FATE targets need --samples")
    else:
        selected_groups = [args.suite]
        if args.suite == "software":
            selected_groups = ["local", "external"] if args.samples else ["local"]
        selected = set().union(*(groups[group] for group in selected_groups))
    goals = ["fate-hw" if args.suite == "hardware" else "fate"]
    if args.target or args.suite == "external":
        goals = sorted(selected)
    sample_root = args.samples if args.target or args.suite != "local" else None
    command.append("SAMPLES=" + str(sample_root or ""))
    before = snapshots(build / "tests/data/fate")
    if args.jobs:
        command.append(f"-j{args.jobs}")
    log = out / "make.log"
    if selected:
        code = launch([*command, "-k", "V=1", *goals], build, log)
    else:
        code = None
        log.write_text("")
    statuses, refs, errors = outcomes(build, out, selected, before, groups, args.samples)
    for name in set(args.target) - available:
        statuses[name] = ("unconfigured", "not-configured")
    banner = subprocess.run([build / "ffmpeg", "-version"], capture_output=True,
                            text=True, check=True).stdout.splitlines()[:2]
    result = {"build": str(build), "ffmpeg": banner, "samples": str(sample_root) if sample_root else None,
              "suite": args.suite, "make_exit": code, "selected": len(selected),
              "catalog": {group: len(names) for group, names in groups.items()},
              "outcomes": dict(Counter(state for _, state in statuses.values())),
              "missing_references": refs, "make_errors": errors}
    (out / "summary.json").write_text(json.dumps(result, indent=2) + "\n")
    return result, statuses


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stock", type=Path, help="configured stock build directory")
    parser.add_argument("--vive", type=Path, help="configured Surface-backed build directory")
    parser.add_argument("--out", required=True, type=Path, help="directory for receipts and logs")
    parser.add_argument("--samples", type=Path, help="one external sample directory for both builds")
    parser.add_argument("--suite", choices=SUITES, default="software")
    parser.add_argument("--target", action="append", default=[], help="run a named target instead of the suite")
    parser.add_argument("--make", default="make")
    parser.add_argument("-j", "--jobs", type=int)
    args = parser.parse_args()
    builds = {name: path.resolve() for name in ("stock", "vive") if (path := getattr(args, name))}
    if not builds:
        parser.error("supply at least one of --stock and --vive")
    if args.samples:
        args.samples = args.samples.resolve()
        if not args.samples.is_dir():
            parser.error(f"sample directory does not exist: {args.samples}")
    if args.suite == "external" and not args.samples:
        parser.error("--suite external needs --samples")
    summaries, rows = {}, {}
    for name, build in builds.items():
        summaries[name], rows[name] = run(build, args.out / name, args)
    targets = sorted(set().union(*rows.values()))
    changed = 0
    with (args.out / "targets.tsv").open("w", newline="") as fp:
        writer = csv.writer(fp, delimiter="\t", lineterminator="\n")
        writer.writerow(["target", "suite", *builds])
        for target in targets:
            entries = [results[target] for results in rows.values() if target in results]
            states = [result.get(target, ("", "not-configured"))[1] for result in rows.values()]
            changed += len(set(states)) > 1
            writer.writerow([target, entries[0][0], *states])
    print(json.dumps({"builds": summaries, "different_outcomes": changed}, indent=2))
    return int(bool(changed or any(r["make_exit"] != 0
                                   or r["outcomes"].keys() - {"pass", "not-selected"}
                                   for r in summaries.values())))


if __name__ == "__main__":
    raise SystemExit(main())
