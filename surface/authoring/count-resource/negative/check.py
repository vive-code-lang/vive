"""Check frozen negative controls; policy behavior is a separate required gate."""
from importlib import import_module
import argparse
import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
run_process = import_module("surface.tests.cross_layer.processes").run_process


def require(value, message):
    if not value:
        raise ValueError(message)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", required=True, type=Path)
    args = parser.parse_args()
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=False)
    revision = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
    files = {str(p.relative_to(ROOT)): p.read_text() for p in HERE.rglob("*")
             if p.is_file() and p.suffix in (".py", ".json", ".vive", ".md")}
    for path, text in files.items():
        require(subprocess.check_output(["git", "show", revision + ":" + path], cwd=ROOT) == text.encode(),
                "uncommitted negative input: " + path)
    report = dict(format="owner-count-negative-admission-1", status="running",
        source_revision=revision, actual_Core_tools_built_from="a603557438004418a81ffba1eeaae8262180434d",
        inputs=files, commands=[], refusals=[], admitted_policies=[], ABI_rejections=[], failures=[],
        behavior_executed=False, native_executed=False, counts_executed=False)

    def save():
        p = out / "report.tmp"
        p.write_text(json.dumps(report, indent=2) + "\n")
        p.replace(out / "report.json")

    def run(label, argv, refusal=None):
        require(subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip() == revision,
                "HEAD changed during admission checks")
        require(all((ROOT / p).read_text() == text for p, text in files.items()), "frozen input changed")
        row = dict(label=label, argv=list(map(str, argv)), outcome="attempted")
        report["commands"].append(row); save()
        try:
            result = run_process(row["argv"], cwd=ROOT / "core", timeout=180)
        except BaseException as error:
            row.update(outcome="exception", message=str(error), stdout=getattr(error, "stdout", "") or "",
                       stderr=getattr(error, "stderr", "") or ""); save(); raise
        row.update(outcome="completed", returncode=result.returncode, stdout=result.stdout, stderr=result.stderr)
        save()
        if refusal is None:
            require(result.returncode == 0 and not result.stderr, "failed positive admission: " + label)
        else:
            require(result.returncode == 1 and not result.stdout and refusal in result.stderr,
                    "missing obligation-specific refusal: " + label)
        return result.stdout

    save()
    try:
        changed = subprocess.check_output(["git", "diff", "--name-only",
            report["actual_Core_tools_built_from"], "--", "core"], cwd=ROOT, text=True).splitlines()
        require(changed == ["core/spec/SPEC.html", "core/spec/SPEC.md"], "unreviewed Core change")
        report["reviewed_Core_difference"] = changed; save()
        policies = json.loads((HERE / "policy.json").read_text())["cases"]
        refusals = json.loads((HERE / "refusals.json").read_text())["cases"]
        require(len(policies) == len(refusals) == 6, "changed negative control inventory")
        for case in policies:
            run(case["id"], [ROOT / "core/.lake/build/bin/vive", "check", ROOT / case["path"]])
            report["admitted_policies"].append(case["id"]); save()
        for case in refusals:
            run(case["id"], [ROOT / "core/.lake/build/bin/vive", "check", ROOT / case["path"]],
                refusal=case["expected_diagnostic_fragment"])
            report["refusals"].append(dict(id=case["id"], obligation=case["expected_class"])); save()
        case = json.loads((HERE / "abi.json").read_text())
        run("ABI-counterfeit-admit", [ROOT / "core/.lake/build/bin/vive", "check", ROOT / case["path"]])
        snapshot = json.loads(run("ABI-counterfeit-snapshot", [ROOT / "core/.lake/build/bin/declarations",
            "--snapshot", ROOT / case["path"]]))
        expected = ([dict(ty=dict(kind="word"), entry=True, ok=True, err=True)] * 3 +
                    [dict(ty=dict(kind="word"), entry=False, ok=True, err=False)] * 3)
        for entry in case["public_entries"]:
            subjects = [p for p in snapshot["interface"]["procedures"] if p["name"] == entry]
            require(len(subjects) == 1, "missing counterfeit public entry")
            actual = [{k: f[k] for k in ("ty", "entry", "ok", "err")} for f in subjects[0]["formals"]]
            require(actual != expected and actual[:3] == expected[:3] and len(actual) == 6 and
                    actual[3] == dict(ty=dict(kind="word"), entry=False, ok=True, err=True) and
                    actual[4:] == expected[4:], "counterfeit did not isolate its selected ABI violation")
            report["ABI_rejections"].append(dict(entry=entry, actual=actual, required=expected)); save()
        report["status"] = "passed-negative-admission-controls-policy-behavior-unrun"
    except BaseException as error:
        report["status"] = "failed-negative-admission-controls"
        report["failures"].append(dict(type=type(error).__name__, message=str(error))); save(); raise
    save()
    print(json.dumps(dict(status=report["status"], commands=len(report["commands"]))))


if __name__ == "__main__":
    main()
