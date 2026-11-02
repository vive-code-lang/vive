"""Measure the original transcode, remux and encoder resource-form exports."""
import argparse
import json
import os
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile
from time import perf_counter_ns
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
from benchmarks.tokenizer import load_tokenizer, select_environment
from benchmarks.studies.ffmpeg.prepare import stage_snapshot
from benchmarks.studies.ffmpeg.export_artifacts.compiler import tools
from benchmarks.studies.ffmpeg.export_artifacts.run import compile_object, emit

FORMS = "ports/ffmpeg/authoring/resource-forms"
LOWER = "ports/ffmpeg/results/transcode/ergonomics/research/lower.py"
CONTROLS = "9f6f6f588"
ENCODE = "ff30a219e"
RESOURCE_COMPILER = "7e197016083eb22b794435c5b4e8b0676f7a4a2e"
ENCODER_COMPILER = "4f0088599786dac617866c53603416c915ac46da"
CORE_INPUTS = [
    "core/FrontendMain.lean", "core/NativeMain.lean", "core/Vive", "core/runtime",
    "core/std/structural_keys.vive", "core/lakefile.toml", "core/lean-toolchain",
]
WORKLOADS = {
    "transcode": ("ec916ed56dcd8faad5920516d78eea90596f03a7", "transcode", "media"),
    "remux_initial": ("d08ce8e508cfd9a633b548417531835abe648a08", "remux", "mux"),
    "remux_clock": ("74636dab173f0f99b17c879a3445967cecf1b11b", "remux", "mux"),
}
# Arguments to the original apply_forms: bindings, projections, inline controls, additive controls.
FORMS_BY_NAME = {
    "base": (False, False, False, False),
    "ordinary": (False, False, False, True),
    "inline": (False, False, True, True),
    "bindings": (True, False, False, False),
    "projection": (False, True, False, False),
    "both": (True, True, False, False),
}


def stage(args, label, revision, files):
    files = subprocess.check_output(
        ["git", "-C", args.repo, "ls-tree", "-r", "--name-only", revision, "--", *files], text=True,
    ).splitlines()
    record = {"revision": revision, "files": files}
    return stage_snapshot(args.repo, args.cache, label, revision, record, with_ffmpeg=False)


def issuer(args, revision):
    supplied = args.encode_bin_dir if revision == ENCODER_COMPILER else args.forms_bin_dir
    if supplied:
        return supplied.resolve()
    source = stage(args, "core-" + revision[:9], revision, CORE_INPUTS)
    return tools(source, args.lake, ("nativeC", "vive"))


def resource_arms(args, name, work, bins):
    revision, entry, module = WORKLOADS[name]
    controls = stage(args, "resource-form-controls", CONTROLS,
                     [f"{FORMS}/replay-tools/study.py", f"{FORMS}/results.json", LOWER])
    program = stage(args, name, revision,
                    [f"ports/ffmpeg/{entry}/driver.vive", f"ports/ffmpeg/{entry}/{module}.vive"])
    source = program / "ports/ffmpeg" / entry
    original = (source / (module + ".vive")).read_text()
    expected = json.loads((controls / FORMS / "results.json").read_text())["workloads"][name]["variants"]
    with patch.dict(os.environ, {"VIVE_STUDY_REPO": str(controls)}):
        experiment = runpy.run_path(str(controls / FORMS / "replay-tools/study.py"))

    rows = []
    reference = {}
    for variant, options in FORMS_BY_NAME.items():
        directory = work / variant
        directory.mkdir(parents=True, exist_ok=True)
        driver = directory / "driver.vive"
        provider = directory / (module + ".vive")
        driver.write_bytes((source / driver.name).read_bytes())
        authored, _ = experiment["apply_forms"](original, *options)
        provider.write_text(experiment["language"].lower(authored))
        emitted = emit(bins / "nativeC", driver, entry, provider)
        (directory / "driver.c").write_bytes(emitted)
        common = work / "object-input.c"
        common.write_bytes(emitted)
        values = {"C_bytes": len(emitted)}
        files = {"C": emitted}
        for profile, label in (("normal", "normal"), ("san", "sanitized")):
            obj = directory / (label + ".o")
            compile_object(args.cc, bins.parents[2], common, obj, profile)
            files[label] = obj.read_bytes()
            values[label + "_object_bytes"] = len(files[label])
        if variant == "base":
            reference = files
        values.update({label + "_eq": data == reference[label] for label, data in files.items()})
        old = expected[variant]
        expected_values = {
            "C_bytes": old["C_bytes"], "C_eq": old["C_eq"],
            "normal_object_bytes": old["objects"]["normal"]["bytes"],
            "sanitized_object_bytes": old["objects"]["sanitized"]["bytes"],
            "normal_eq": old["normal_eq"], "sanitized_eq": old["sanitized_eq"],
        }
        rows.append({"workload": name, "variant": variant, "values": values,
                     "original": expected_values,
                     "matches": {key: values[key] == value for key, value in expected_values.items()}})
    return rows


def encoder_sizes(result):
    return {"C_bytes": result["generated_c_bytes"], "C_eq": result["generated_c_byte_identical"],
            "normal_object_bytes": result["object_byte_identical"]["optimized"],
            "sanitized_object_bytes": result["object_byte_identical"]["sanitized"]}


def encoder(args, work, bins):
    controls = stage(args, "encoder-forms", ENCODE, [f"{FORMS}/encode/replay.py", f"{FORMS}/encode/results.json"])
    directory = controls / FORMS / "encode"
    original = json.loads((directory / "results.json").read_text())["qualification"]
    measure = runpy.run_path(str(directory / "replay.py"))["measure"]
    observed = measure(args.repo, work, bins, args.cc)["qualification"]
    values, expected = encoder_sizes(observed), encoder_sizes(original)
    return [{"workload": "encode", "variant": "baseline-and-expanded", "values": values,
             "original": expected, "matches": {key: values[key] == value for key, value in expected.items()}}]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=ROOT)
    parser.add_argument("--cache", type=Path, default=ROOT / ".research-cache/benchmarks/ffmpeg-resource-forms")
    parser.add_argument("--workload", choices=(*WORKLOADS, "encode"), default="transcode")
    parser.add_argument("--all", action="store_true")
    parser.add_argument("--forms-bin-dir", type=Path)
    parser.add_argument("--encode-bin-dir", type=Path)
    parser.add_argument("--lake", default="lake")
    parser.add_argument("--cc", default=os.environ.get("CC", "cc"))
    parser.add_argument("--artifacts", type=Path)
    parser.add_argument("--tokenizer-env", type=Path, default=os.environ.get("VIVE_BENCH_TOKEN_ENV"))
    args = parser.parse_args()
    select_environment(args.tokenizer_env)
    load_tokenizer()
    names = [*WORKLOADS, "encode"] if args.all else [args.workload]
    compilers = {rev: issuer(args, rev) for rev in dict.fromkeys(
        ENCODER_COMPILER if name == "encode" else RESOURCE_COMPILER for name in names)}
    with tempfile.TemporaryDirectory(prefix="vive-resource-forms-") as temp:
        work = args.artifacts.resolve() if args.artifacts else Path(temp)
        work.mkdir(parents=True, exist_ok=True)
        start = perf_counter_ns()
        rows = []
        for name in names:
            if name == "encode":
                rows.extend(encoder(args, work / name, compilers[ENCODER_COMPILER]))
            else:
                rows.extend(resource_arms(args, name, work / name, compilers[RESOURCE_COMPILER]))
        report = {"study": "ffmpeg-exports-resource-forms", "cc": subprocess.check_output(
            [args.cc, "--version"], text=True).splitlines()[0], "elapsed_ns": perf_counter_ns() - start, "rows": rows}
        if not all(row["matches"]["C_bytes"] and row["matches"]["C_eq"] for row in rows):
            raise SystemExit("resource-form C export differs from its recorded source experiment")
        output = json.dumps(report, indent=2) + "\n"
        if args.artifacts:
            (work / "report.json").write_text(output)
        print(output, end="")


if __name__ == "__main__":
    main()
