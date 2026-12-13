"""Replay borrowed numeric inputs through Reference and the Rust host callbacks."""
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

from surface.tests.numeric.exports import CORE, NUMERIC

NATIVE = CORE / ".lake/build/bin/nativeC"
REFERENCE = NUMERIC.parent / "host-ordering/HostReference.lean"


def groups():
    for folder in ("bitwise", "division", "shifts", "full-word"):
        packet = json.loads((NUMERIC / folder / "CASES.json").read_text())
        if "captured_cleanup" in packet:
            data = packet["captured_cleanup"]
            leaf = {"value": 0, "ready": False}
            for row in data["rows"]:
                row["entry"], row["inputs"] = data["entry"], [row["n"]]
                row["host"] = {"rows": [leaf] if row["rows_nonempty"] else [], "mirrors": [], "child": leaf}
        else:
            data = packet["host_composition"]
        yield NUMERIC / folder / data["source"], data["rows"]


def reference(row):
    def word(value):
        return dict(kind="word", value=int(value))

    def record(name, fields):
        return dict(kind="record", name=name, fields=fields)

    def leaf(name, item):
        return record(name, [word(item["value"]), dict(kind="boolean", value=item["ready"])])

    host = row["host"]
    fields = [dict(kind="slice", items=[leaf(name, item) for item in host[field]])
              for name, field in (("Row", "rows"), ("Twin", "mirrors"))]
    store = record("Store", [*fields, leaf("Row", host["child"])])
    return dict(id=row["id"], procedure=row["entry"], inputs=[store, word(row["inputs"][0])])


def rust_call(symbol, row):
    def leaf(item):
        return f'Leaf({int(item["value"])}, {str(item["ready"]).lower()})'

    host = row["host"]
    fields = [f"{key}: vec![{', '.join(map(leaf, host[key]))}]" for key in ("rows", "mirrors")]
    fields.append("child: " + leaf(host["child"]))
    store = "Store { " + ", ".join(fields) + " }"
    return f'observe({symbol}::evaluate::<Store>(&{store}, {int(row["inputs"][0])}));'


class BorrowedWords(unittest.TestCase):
    def test_reference(self):
        with tempfile.TemporaryDirectory() as tmp:
            tape = Path(tmp) / "inputs.json"
            for source, rows in groups():
                tape.write_text(json.dumps([reference(r) for r in rows]))
                actual = json.loads(subprocess.check_output(
                    [os.environ.get("LAKE", "lake"), "env", "lean", "--run", REFERENCE, source, tape],
                    cwd=CORE))
                for row, out in zip(rows, actual, strict=True):
                    with self.subTest(group=source.parent.name, case=row["id"]):
                        value = row["expected"].get("value")
                        words = [] if value is None else [int(value)]
                        self.assertEqual((out["id"], out["ok"], out["words"], out["fault"]),
                                         (row["id"], bool(words), words, None))
                        self.assertEqual(out["elements_held"], 0)

    def test_host_reads(self):
        with tempfile.TemporaryDirectory() as tmp:
            work = Path(tmp)
            imports, calls, links, cases = [], [], [], []
            for source, rows in groups():
                group = source.parent.name.replace("-", "_")
                symbols = {r["entry"]: "vive_" + group + "_" + r["entry"] for r in rows}
                exports = [item for pair in symbols.items() for item in pair]
                subprocess.run([NATIVE, "bind-rust", source, work, *exports], check=True)
                for symbol in symbols.values():
                    obj = work / (symbol + ".o")
                    subprocess.run([os.environ.get("CC", "cc"), "-std=c11", "-O2", "-I", CORE / "runtime",
                                    "-c", work / (symbol + ".c"), "-o", obj], check=True)
                    links.extend(["-C", f"link-arg={obj}"])
                    imports.append(f"observer!({symbol});")
                calls.extend(rust_call(symbols[r["entry"]], r) for r in rows)
                cases.extend(rows)
            driver = work / "observer.rs"
            driver.write_text("\n".join([(NUMERIC / "trace.rs").read_text(), *imports,
                                          "fn main() {", *calls, "}"]))
            exe = work / "observer"
            subprocess.run([os.environ.get("RUSTC", "rustc"), "--edition=2021", "-O",
                            driver, *links, "-o", exe], check=True)
            lines = subprocess.check_output([exe], text=True).splitlines()
            for row, line in zip(cases, lines, strict=True):
                with self.subTest(case=row["id"]):
                    self.assertEqual(line.split(), [*row["expected_trace"], str(row["expected"].get("value", "err"))])


if __name__ == "__main__":
    unittest.main()
