#!/usr/bin/env python3
"""Replay host captures through the generated Rust binding and its raw C entry."""
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from indexed.runtime import observer

HERE = Path(__file__).resolve().parent
TOOLS = HERE.parents[3] / "core/tools/rust_host.py"


def units():
    for folder, accessor in ((HERE, "accessor.vive"), (HERE / "indexed", "source-accessors.vive")):
        cases = json.loads((folder / "CASES.json").read_text())
        for entry, declaration in cases["entries"].items():
            static = [r for r in cases["behaviors"] if r["entry"] == entry]
            changing = [r for r in cases["native_only_effect_controls"] if r["entry"] == entry]
            yield folder / "candidate.vive", entry, static + changing, True
            yield folder / "direct-core.vive", declaration["core"], static + changing, True
            # Accessors repeat selection, so only their static values agree.
            yield folder / accessor, entry, static, False


def check(out):
    programs = list(units())
    args = [item for i, (path, entry, _, _) in enumerate(programs)
            for item in (path, entry, out / f"u{i}.rs")]
    subprocess.run([TOOLS, "export-many", "--lib-dir", out, *args], check=True)
    code, calls, histories = [], [], []
    for i, (path, entry, rows, trace) in enumerate(programs):
        module, probe = observer((out / f"u{i}.rs").read_text(), rows, entry)
        name = f"observed{i}.rs"
        (out / name).write_text(module)
        code.append(f"mod u{i} {{\n" + probe.replace("@MODULE@", name) + "\n}")
        calls.append(f"for n in 0..{len(rows)} {{ u{i}::probe(n) }}")
        histories.extend((path, row, trace) for row in rows)

    driver, binary = out / "probe.rs", out / "probe"
    driver.write_text("\n".join([*code, "fn main() {", *calls, "}"]))
    subprocess.run([TOOLS, "rustc", "--edition=2021", "-Copt-level=2", driver, "-o", binary],
                   check=True, env={**os.environ, "VIVE_RUST_LIB_DIR": str(out)})
    lines = subprocess.check_output([binary], text=True).splitlines()
    for (path, row, trace), line in zip(histories, lines, strict=True):
        actual = json.loads(line)
        value = row["expected"]["value"]
        expected = {
            "safe": {"ok": value is not None, "value": value},
            "raw": {"ok": value is not None, "word": value or 0},
            "unchanged_projected_input": True,
        }
        if trace:
            expected["safe_trace"] = expected["raw_trace"] = row["expected_capture_trace"]
        if {key: actual[key] for key in expected} != expected:
            raise AssertionError((path, row["id"], actual, expected))
    print(f"Passed {len(histories)} safe and raw calls across {len(programs)} exports.")


if __name__ == "__main__":
    with TemporaryDirectory() as tmp:
        check(Path(tmp))
