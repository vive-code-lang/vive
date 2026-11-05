"""Run direct raw-leaf controls before any owner-loop comparison.

No Source/manual Core client is executed here. Expectations are independently
authored literals in adapter-cases.json, never inferred from either adapter.
Every command is recorded before launch; first failures survive. The driver
retires only its own finished C products, leaving reports and sources intact.
"""
from importlib import import_module
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT))
adapter = import_module("surface.authoring.count-resource.adapters")
run_process = import_module("surface.tests.cross_layer.processes").run_process
LEGACY = ROOT / "surface/tests/resources/count-iteration"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", required=True, type=Path)
    parser.add_argument("--lake", required=True, type=Path)
    parser.add_argument("--cc", default="clang")
    args = parser.parse_args()
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=False)
    cc = shutil.which(args.cc)
    require(cc is not None, "C compiler unavailable")
    cases = json.loads((HERE / "adapter-cases.json").read_text())
    fault_mapping = json.loads((HERE / "adapter-fault-mapping.json").read_text())
    revision = subprocess.check_output(["git", "rev-parse", "HEAD"],
                                       cwd=ROOT, text=True).strip()
    paths = [HERE / name for name in (
        "adapters.py", "observer.c", "adapter-probe.c", "adapter-probe.vive.inc",
        "adapter-cases.json", "adapter-fault-mapping.json", "qualify_adapters.py")]
    paths += [LEGACY / name for name in ("reference.py", "observer.c", "preserved/provider.vive")]
    paths += [ROOT / "surface/tests/results/Reference.lean",
              ROOT / "surface/tests/cross_layer/processes.py"]
    inputs = {str(p.relative_to(ROOT)): p.read_text() for p in paths}
    for name, text in inputs.items():
        frozen = subprocess.check_output(["git", "show", revision + ":" + name], cwd=ROOT)
        require(frozen == text.encode(), "uncommitted qualification input: " + name)
    build_source = "a603557438004418a81ffba1eeaae8262180434d"
    changed = subprocess.check_output(["git", "diff", "--name-only", build_source,
        "--", "core"], cwd=ROOT, text=True).splitlines()
    require(changed == ["core/spec/SPEC.html", "core/spec/SPEC.md"],
            "Core changes beyond reviewed editorial specs; rebuild/review tools")
    report = dict(format="count-resource-cost-adapter-qualification-1", status="running",
        source_revision=revision, actual_core_tools_built_from=build_source,
        reviewed_core_difference=changed, inputs=inputs, commands=[], observations=[],
        retirements=[], failures=[], language_client_executed=False, counts_executed=False)
    owned = []

    def save():
        tmp = out / "report.tmp"
        tmp.write_text(json.dumps(report, indent=2) + "\n")
        tmp.replace(out / "report.json")

    def run(label, argv, *, env=None, cwd=ROOT, refusal=None, expected=None):
        require(all((ROOT / p).read_text() == text for p, text in inputs.items()),
                "qualification input changed during campaign")
        require(subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT,
                    text=True).strip() == revision, "HEAD changed during campaign")
        row = dict(label=label, argv=list(map(str, argv)), cwd=str(cwd),
                   environment=env or {}, outcome="attempted")
        if expected is not None:
            row["expected"] = expected
        report["commands"].append(row); save()
        try:
            result = run_process(row["argv"], cwd=cwd, timeout=180,
                                 env={**os.environ, **(env or {})})
        except BaseException as error:
            row.update(outcome="exception", error=str(error),
                       stdout=getattr(error, "stdout", "") or "",
                       stderr=getattr(error, "stderr", "") or "")
            save()
            raise
        row.update(outcome="completed", returncode=result.returncode,
                   stdout=result.stdout, stderr=result.stderr); save()
        if refusal is not None:
            require(result.returncode != 0 and refusal in result.stderr,
                    "missing expected adapter-profile refusal: " + label)
        else:
            require(result.returncode == 0 and not result.stderr, "failed command: " + label)
        return result.stdout

    save()
    try:
        run("cc-version", [cc, "--version"])
        run("lean-version", [args.lake, "env", "lean", "--version"], cwd=ROOT / "core")
        for name, defines in [("none", []), ("preheader", ["-DVIVE_OBSERVER_PREHEADER"]),
                              ("m1", ["-DVIVE_OBSERVER_M1"]),
                              ("report-m1", ["-DVIVE_OBSERVER_REPORT", "-DVIVE_OBSERVER_M1"]),
                              ("report-preheader", ["-DVIVE_OBSERVER_REPORT", "-DVIVE_OBSERVER_PREHEADER"]),
                              ("preheader-m1", ["-DVIVE_OBSERVER_PREHEADER", "-DVIVE_OBSERVER_M1"]),
                              ("all", ["-DVIVE_OBSERVER_REPORT", "-DVIVE_OBSERVER_PREHEADER", "-DVIVE_OBSERVER_M1"])]:
            run("refuse-profile-" + name, [cc, "-std=c11", "-fsyntax-only", *defines,
                HERE / "observer.c"], refusal="cost-close-payload-v1 requires only VIVE_OBSERVER_REPORT")
        for profile, observer in [("legacy", LEGACY / "observer.c"),
                                  ("cost-close-payload-v1", HERE / "observer.c")]:
            for mode, flags in [("O0", ["-O0"]), ("O2", ["-O2"]),
                                ("san", ["-O1", "-g", "-fsanitize=address,undefined",
                                         "-fno-sanitize-recover=all", "-fno-omit-frame-pointer"])]:
                binary = out / (profile + "-" + mode)
                identity = dict(path=binary, device=None, inode=None)
                owned.append(identity)
                try:
                    run(profile + "-build-" + mode, [cc, "-std=c11", "-Wall", "-Wextra", "-Werror",
                        "-DVIVE_OBSERVER_REPORT", *flags, observer, HERE / "adapter-probe.c", "-o", binary])
                finally:
                    if binary.exists() and not binary.is_symlink():
                        stat = binary.stat()
                        identity.update(device=stat.st_dev, inode=stat.st_ino)
                for case in cases["cases"]:
                    actual = json.loads(run(profile + "-" + mode + "-" + case["id"],
                        [binary, *map(str, case["native_argv"])], env={
                            "ASAN_OPTIONS": "detect_leaks=1:halt_on_error=1:abort_on_error=1",
                            "UBSAN_OPTIONS": "halt_on_error=1:print_stacktrace=1"} if mode == "san" else None))
                    expected = case["expected_native"][profile]
                    require(actual == expected, "native literal mismatch: " + case["id"])
                    report["observations"].append(dict(backend="native", profile=profile,
                        mode=mode, case=case["id"], actual=actual)); save()
        provider = (LEGACY / "preserved/provider.vive").read_text()
        probe = (HERE / "adapter-probe.vive.inc").read_text()
        for profile in ("legacy", "cost-close-payload-v1"):
            for case in cases["cases"]:
                transformed = (adapter._legacy.transform_provider(provider, case["provider"], family="vloop")
                    if profile == "legacy" else adapter.transform_provider(provider, case["provider"]))
                source = out / (profile + "-" + case["id"] + ".vive")
                source.write_text(transformed + "\n" + probe)
                report.setdefault("scripted_sources", {})[source.name] = source.read_text(); save()
                label = profile + "-" + case["id"]
                run(label + "-admit", [ROOT / "core/.lake/build/bin/vive", "check", source])
                run(label + "-snapshot", [ROOT / "core/.lake/build/bin/declarations", "--snapshot", source])
                actual = json.loads(run(label + "-Reference", [args.lake, "env", "lean", "--run",
                    ROOT / "surface/tests/results/Reference.lean", source, "close_probe", "-"], cwd=ROOT / "core"))
                require(actual == case["expected_Reference"][profile], "Reference literal mismatch: " + label)
                report["observations"].append(dict(backend="Reference", profile=profile,
                    case=case["id"], actual=actual)); save()
                if case["id"] == "close-success1":
                    lines = source.read_text().splitlines()
                    require(lines[40].startswith("private proc raw_close ") and
                            lines[55].strip() == "fault" and
                            lines[58].strip() == "set data " + ("0" if profile == "legacy" else "1"),
                            "scripted source no longer has the independently reviewed fault mapping")
                    expected_fault = dict(fault_mapping["expected_Reference_template"])
                    expected_fault["fault"] = expected_fault["fault"].replace("<scripted_source>", str(source))
                    fault = json.loads(run(label + "-fake-close", [args.lake, "env", "lean", "--run",
                        ROOT / "surface/tests/results/Reference.lean", source, "fake_close", "-"],
                        cwd=ROOT / "core", expected=expected_fault))
                    require(fault == expected_fault, "invalid logical state differs from the exact raw_close fault")
                    report["observations"].append(dict(backend="Reference", profile=profile,
                        case="fake-close", actual=fault)); save()
        report["status"] = "raw-controls-matched-awaiting-retirement"
    except BaseException as error:
        report["status"] = "failed-direct-raw-leaf-controls"
        report["failures"].append(dict(type=type(error).__name__, message=str(error)))
        save(); raise
    finally:
        # run_process has returned or terminated its process group before here.
        for identity in owned:
            path = identity["path"]
            try:
                if path.exists():
                    require(path.parent == out and not path.is_symlink(), "unexpected output path")
                    stat = path.stat()
                    require((stat.st_dev, stat.st_ino) == (identity["device"], identity["inode"]),
                            "owned output identity changed; retaining: " + str(path))
                    receipt = dict(path=str(path), logical_bytes=stat.st_size,
                                   allocated_bytes=stat.st_blocks * 512, device=stat.st_dev, inode=stat.st_ino)
                    report["retirements"].append(receipt); save()
                    path.unlink()
                    receipt["absent_after"] = not path.exists(); save()
            except BaseException as error:
                report["status"] = "failed-direct-raw-leaf-controls"
                report["failures"].append(dict(stage="retirement", type=type(error).__name__,
                                               message=str(error)))
                save()
                raise
        save()
    report["status"] = "passed-direct-raw-leaf-controls"
    save()
    print(json.dumps(dict(status=report["status"], commands=len(report["commands"]),
                         observations=len(report["observations"]))))


if __name__ == "__main__":
    main()
