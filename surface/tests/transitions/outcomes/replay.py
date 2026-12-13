"""Run the cursor protocol with scripted Reference replies and the independent native observer."""
from collections import defaultdict
import json
import os
from pathlib import Path
import tempfile

from core.tests.integration.reference_cases import Call, check_calls
from surface.tests.owned_wrapper_cases import CORE, reference, run

HERE = Path(__file__).resolve().parent
RETAINED = HERE.parent / "retained"
PROVIDER = CORE / "design/protocol-obligations/regolith/cursor.vive"
SOURCE = HERE / "program.vive"
CONFIG = ("begin_refused", "open_refused", "close_code", "force_close_refused", "release_refused", "abort_refused")


def suites():
    base = json.loads((HERE / "cases.json").read_text())["cases"]
    extra = json.loads((RETAINED / "cases.json").read_text())["additional_cases"]
    checks = json.loads((RETAINED / "guard-cases.json").read_text())["cases"]
    return {"observe": base, "retain": base + extra, "checked": checks}


def model(config):
    begin, opened, code, refuse, release, abort = config
    close = f"set why {code}\n  return err"
    if not refuse:
        close = "eq outcome 0 else failed\n  return ok\nfailed:\n  " + close
    body = {
        "rg_begin": "return err" if begin else "set t key\n  return ok",
        "rg_open": "return err" if opened else "add h t 100\n  return ok",
        "rg_close": close,
        "rg_release": "drop h\n  return " + ("err" if release else "ok"),
        "rg_abort": "drop t\n  return " + ("err" if abort else "ok"),
        "rg_commit": "return err",
    }
    for line in PROVIDER.read_text().splitlines():
        if line.startswith("extern c proc "):
            name, tail = line.removeprefix("extern c proc ").split(" = ")
            target, fields = tail.split(" ", 1)
            yield f"proc {name} {fields}\n  {body[target]}\nend"
        else:
            yield line


def scripts(work):
    client = work / "client.vive"
    client.write_text(SOURCE.read_text().replace(os.path.relpath(PROVIDER, HERE), "cursor.vive"))
    groups = defaultdict(list)
    for entry, cases in suites().items():
        for case in cases:
            config = tuple(case["provider"][key] for key in CONFIG)
            expected = case["expected"]
            groups[config].append((entry, dict(id=case["id"], inputs=case["inputs"], expected=dict(
                native_ok=expected["status"] == "returned", words=expected["words"], reference_elements_held=0))))
    for config, batch in groups.items():
        (work / "cursor.vive").write_text("\n".join(model(config)) + "\n")
        yield client, batch


def check_scripts():
    with tempfile.TemporaryDirectory() as directory:
        for source, batch in scripts(Path(directory)):
            calls = [Call(entry, tuple(row["inputs"]), row["expected"]["words"] or None) for entry, row in batch]
            check_calls(source, calls, CORE)


def native(work, flags):
    for entry, cases in suites().items():
        source = work / "worker.c"
        source.write_text(run(CORE / ".lake/build/bin/nativeC", "export", SOURCE, entry,
                              "vive_transition", "--trust-foreign-module", PROVIDER))
        client = work / "observe"
        run(os.environ.get("CC", "cc"), "-std=c11", *flags, "-I", CORE / "runtime",
            source, HERE / "observer.c", "-o", client)
        for case in cases:
            settings = [int(case["provider"][key]) for key in CONFIG]
            result = json.loads(run(client, *case["inputs"], *settings))
            assert result == case["expected"], (case, result)


def main():
    with tempfile.TemporaryDirectory() as output:
        work = Path(output)
        for source, batch in scripts(work):
            reference(work, batch, source)
        print("Matched fifty Reference outcomes with no held elements.")
        for flags in (["-O0"], ["-O2"], ["-O1", "-fsanitize=address,undefined", "-fno-sanitize-recover=all"]):
            native(work, flags)
            print(f"Matched fifty cursor outcomes and event histories at {' '.join(flags)}.")


if __name__ == "__main__":
    main()
