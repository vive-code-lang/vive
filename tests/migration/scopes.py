"""Replay the independent draft worker outcomes through the typed runner."""
import json
from pathlib import Path
import subprocess

from scripts.migrate491.build import REVISION, ROOT
from scripts.migrate491.driver import main


def packets(base):
    for path in sorted(base.glob("*/CASES.json")):
        data = json.loads(path.read_text())
        if "source" in data:
            for variant in data.get("variants", [data]):
                yield path.parent / variant["source"], data.get("cases", data.get("main_cases"))

    pair = base / "scalar-pair"
    ordered = json.loads((pair / "ORDERED.json").read_text())
    yield pair / ordered["source"], [ordered["case"]]

    mixed = base / "result-workers/mixed"
    rows = json.loads((mixed / "cases.json").read_text())
    yield mixed / "source.vive", [
        dict(id=key, entry=name, inputs=args, expected=dict(native_ok=n is not None, words=[0, n]))
        for name, cases in rows.items() for key, args, n in cases
    ]


def inputs(case):
    if "root" in case:
        yield "span:" + ",".join(map(str, case["root"]))
    data = case.get("bytes", case.get("bytes_before"))
    if data is not None:
        yield "hex:" + bytes(data).hex()
    for value in case.get("semantic_inputs", case["inputs"]):
        yield str(value).lower()


def replay(work: Path, draft, vive):
    folder = "surface/tests/concurrency"
    archive = subprocess.check_output(["git", "archive", REVISION, folder], cwd=ROOT)
    subprocess.run(["tar", "-xf", "-"], input=archive, cwd=work, check=True)
    count = 0
    for path, cases in packets(work / folder):
        if main(["--write", str(path)], draft=draft, vive=vive):
            raise RuntimeError(f"{path} needs migration review")
        for case in cases:
            call = subprocess.run([vive, "run", path, "--entry", case.get("entry", "run"),
                                   "--inputs", *inputs(case)], text=True, capture_output=True)
            count += 1
            context = (path, case["id"], call.stdout, call.stderr)
            if case["id"] in ("raw-input-contract-refusal-before-launch", "raw-public-word-refusal-precedes-prelude"):
                assert call.returncode == 2 and json.loads(call.stderr)["diagnostic"]["code"] == "S_INPUT", context
                continue
            assert call.returncode == 0, context
            got = json.loads(call.stdout)
            want = case["expected"]
            if want["native_ok"]:
                tag, *payload = want["words"]
                assert got["status"] == "ok" and got["result"] == {"tag": ("Ok", "Err")[tag], "payload": payload}, context
            else:
                assert got["status"] == "err" and got["result"] is None, context
            if "final_bytes" in want:
                assert got["mutableBytes"] == [want["final_bytes"]], context
    print(f"Replayed {count} independent scoped worker cases through migration.")
