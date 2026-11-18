"""Run the upstream FATE cases configured for one decoder and retain every verdict."""
import json
import subprocess

from upstream.fate.run import outcomes, snapshots


def run_fate(build, directory, samples, jobs, codec):
    out = directory / (build.name + "-fate")
    out.mkdir(exist_ok=True)
    command = ["make", "--no-print-directory", "SAMPLES=" + str(samples),
               "THREADS=4", "THREAD_TYPE=frame", "LARGE_TESTS=yes", "GEN=no", "REPORT=standard"]
    # Ask make for the configured prerequisites, so a missing report cannot
    # disappear from the qualification when a command aborts before its TEST line.
    catalog = subprocess.run([*command, "-qp", "fate-" + codec], cwd=build, capture_output=True, text=True)
    if catalog.returncode not in (0, 1):
        raise RuntimeError(f"make could not enumerate {codec.upper()} tests in {build}: {catalog.stderr}")
    targets = {name for line in catalog.stdout.splitlines() if line.startswith("fate-" + codec + ":")
               for name in line.split()[1:] if name.startswith("fate-")}
    if not targets:
        raise RuntimeError(f"no {codec.upper()} FATE targets configured in {build}")
    before = snapshots(build / "tests/data/fate")
    with (out / "make.log").open("w") as log:
        rc = subprocess.run([*command, "-k", f"-j{jobs}", "fate-" + codec], cwd=build,
                            stdout=log, stderr=subprocess.STDOUT).returncode
    rows, refs, errors = outcomes(build, out, targets, before, {codec: targets}, samples)
    verdicts = {name: result for name, (_, result) in sorted(rows.items())}
    failed = {name: result for name, result in verdicts.items() if result != "pass"}
    result = {"exit": rc, "tests": len(targets), "verdicts": verdicts,
                                "missing_references": refs, "make_errors": errors}
    (out / "results.json").write_text(json.dumps(result, indent=2) + "\n")
    if rc or failed:
        raise RuntimeError(f"{codec.upper()} FATE exited {rc} with {len(failed)} missing or failing cases. See {out}")
    return targets
