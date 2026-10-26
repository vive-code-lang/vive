"""Run the frozen black-box encoder oracle on paired builds and count the authored sources."""
import argparse
import json
from importlib.metadata import version
import os
from pathlib import Path
import platform
import subprocess
import sys

import tiktoken

FIRST = "a01d94d9d766c55cda64d548fb5f11acea07612d"
PORT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(PORT))
from source_cost import counter


def read(path):
    return json.loads(path.read_text())


def source(revision, file):
    return subprocess.check_output(["git", "show", f"{revision}:ports/ffmpeg/{file}"]).decode()


def tokens(app, candidate_rev, name):
    encodings = [tiktoken.get_encoding(n) for n in ("o200k_base", "cl100k_base")]
    c = source(candidate_rev, "authoring/encode/" + name)
    declarations = c[c.index("bool ve_input_open("):c.index("\n\nstruct Encode") + 1]
    rows = {name: c, "C native prototypes (also in the whole file)": declarations,
            "encode/driver.vive": source(app, "encode/driver.vive"), "encode/codec.vive": source(app, "encode/codec.vive")}
    counted = {key: counter(encodings, key, [text]) for key, text in rows.items()}
    return {"tiktoken": version("tiktoken"), "rows": counted, "vive_total": {
        e.name: counted["encode/driver.vive"][e.name] + counted["encode/codec.vive"][e.name] for e in encodings},
        "scope": "Entire authored files including comments. Separate files are tokenized separately. "
                 "The native-prototype subset is descriptive and already included in the C total. "
                 "Excludes generated C, prompts, tools, reasoning, retries and billed tokens."}


def differences(a, b, path=()):
    if a == b:
        return
    if isinstance(a, dict) and isinstance(b, dict) and a.keys() == b.keys():
        for name in a:
            yield from differences(a[name], b[name], (*path, name))
    elif isinstance(a, list) and isinstance(b, list) and len(a) == len(b):
        for i, (x, y) in enumerate(zip(a, b)):
            yield from differences(x, y, (*path, i))
    else:
        yield {"path": list(path), "vive": a, "c": b}


def run_oracle(check, stock, pair, result_dir, variant, sanitize):
    suffix = "-sanitized" if sanitize else ""
    public, diagnostic = [pair / (arm + suffix) / variant / "vive-ffmpeg" for arm in ("public", "diagnostic")]
    if not public.is_file() or not diagnostic.is_file():
        return {"status": "unbuilt"}
    if sanitize:
        for exe in (public, diagnostic):
            imports = subprocess.check_output(["nm", "-u", exe.parent / "encode_mpeg4.o"])
            assert b"asan_init" in imports and b"ubsan_handle_" in imports, exe
    directory = result_dir / (variant + suffix)
    directory.mkdir()
    report, log = directory / "oracle.json", directory / "oracle.log"
    command = [sys.executable, check, "--stock-build", stock, "--public", public, "--diagnostic", diagnostic,
               "--work", directory / "fixtures", "--report", report]
    env = dict(os.environ)
    if sanitize:
        # Some fixtures expect nonzero exits. Keep sanitizer findings visible even on those paths.
        env["ASAN_OPTIONS"] = f"halt_on_error=1:log_path={directory / 'asan'}"
        env["UBSAN_OPTIONS"] = f"halt_on_error=1:print_stacktrace=1:log_path={directory / 'ubsan'}"
    with log.open("wb") as output:
        p = subprocess.run(command, stdout=output, stderr=subprocess.STDOUT, env=env)
    findings = [f.name for prefix in ("asan", "ubsan") for f in directory.glob(prefix + ".*")]
    entry = {"status": "passed" if p.returncode == 0 and not findings else "failed",
             "exit": p.returncode, "log": str(log.relative_to(result_dir))}
    if sanitize:
        entry["sanitizer_reports"] = sorted(findings)
    if p.returncode:
        diagnostic = log.read_text(errors="replace").strip().splitlines()
        entry["error"] = diagnostic[-1][:2000] if diagnostic else "(no diagnostic)"
    else:
        outcome = read(report)
        entry["report"] = str(report.relative_to(result_dir))
        entry["sections"] = {k: len(v) for k, v in outcome.items() if isinstance(v, dict) and k not in
                             ("stock_version", "columns")}
    return entry


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--source-revision", required=True, help="immutable application source used by the paired builds")
    p.add_argument("--compiler-revision", required=True)
    p.add_argument("--checker-revision", required=True)
    p.add_argument("--checker-root", required=True, type=Path)
    p.add_argument("--candidate-revision", default=FIRST)
    p.add_argument("--candidate-name", default="first.c")
    p.add_argument("--stock-build", type=Path, required=True)
    p.add_argument("--library-receipt", type=Path, required=True)
    p.add_argument("--builds", type=Path, required=True, help="directory of the four paired build_control.py arms")
    p.add_argument("--out", type=Path, required=True, help="new result directory; fixtures and failed logs are kept")
    args = p.parse_args()
    pair, output = args.builds.resolve(), args.out.resolve()
    check = args.checker_root.resolve() / "ports/ffmpeg/encode/check.py"
    assert check.read_text() == source(args.checker_revision, "encode/check.py")
    candidate = source(args.candidate_revision, "authoring/encode/" + args.candidate_name)
    receipt = read(args.library_receipt)
    output.mkdir(parents=True, exist_ok=False)
    summary = {"source_revision": args.source_revision, "compiler_revision": args.compiler_revision,
               "checker_revision": args.checker_revision, "first_submission_revision": FIRST,
               "candidate_revision": args.candidate_revision, "candidate_name": args.candidate_name,
               "library_build": {k: receipt[k] for k in ("ffmpeg_revision", "vive_revision", "profile", "cc")},
               "system": platform.system(), "architecture": platform.machine(),
               "authoring_tokens": tokens(args.source_revision, args.candidate_revision, args.candidate_name), "builds": {}, "grades": {}}
    stock_banner = subprocess.check_output([args.stock_build / "ffmpeg", "-version"], text=True)
    assert stock_banner.startswith("ffmpeg version 8.1.1 ") and "--enable-libvive-" not in stock_banner
    for arm in ("public", "diagnostic", "public-sanitized", "diagnostic-sanitized"):
        record = read(pair / arm / "build.json")
        frozen = pair / arm / "c/encode_mpeg4.c"
        if frozen.exists():
            assert frozen.read_text() == candidate, arm
        if all(v["exit"] == 0 for v in record["builds"].values()):
            assert record["compiler_argv_lists_identical"] and not record["differing_shared_files"] and record["scheduler_objects_differ"]
        summary["builds"][arm] = record
    for sanitized in (False, True):
        mode = "asan_ubsan" if sanitized else "ordinary"
        outcomes = summary["grades"][mode] = {}
        for variant in ("vive", "c"):
            outcomes[variant] = run_oracle(check, args.stock_build.resolve(), pair, output, variant, sanitized)
        if all(record["status"] == "passed" for record in outcomes.values()):
            delta = list(differences(read(output / outcomes["vive"]["report"]), read(output / outcomes["c"]["report"])))
            (output / (mode + "-differences.json")).write_text(json.dumps(delta, indent=2) + "\n")
            outcomes["compared_oracle_reports"] = {"differences": len(delta), "detail": mode + "-differences.json"}
    (output / "grade.json").write_text(json.dumps(summary, indent=2) + "\n")
    for mode, row in summary["grades"].items():
        print(f"{mode}: Vive {row['vive']['status']}, C {row['c']['status']}")
    print(output / "grade.json")
    if any(summary["grades"][m][v]["status"] != "passed" for m in summary["grades"] for v in ("vive", "c")):
        raise SystemExit(1)


if __name__ == "__main__":
    main()
