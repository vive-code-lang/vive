"""Compare two-vector results, allocation schedules and releases through the saved observers."""
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
CORE = ROOT / "core"
FACTS = json.loads((HERE / "CASES.json").read_text())
CASES = FACTS["cases"]


def adapter(directory, source):
    path = directory / "driver.vive"
    path.write_text(f'''import "{os.path.relpath(source, directory)}" (run)
import "{os.path.relpath(HERE / "pair.vive", directory)}" (Count)

pub fn observe(n m spare check:word) -> tag appended receiver donor:word
  match run(Count(n), Count(m), Count(spare), check == 1)?
    Complete(accepted, left, right) =>
      bit := if accepted then 1 else 0
      return 0, bit, word(left), word(right)
    OpenRefused => return 1, 0, 0, 0
    BuildRefused => return 2, 0, 0, 0
    InvariantFailed => return 3, 0, 0, 0
''')
    return path


def reference(path):
    arguments = [",".join(map(str, row["inputs"])) + "/" + str(row["deny_allocation"]) for row in CASES]
    actual = subprocess.check_output(["lake", "env", "lean", "--run", ROOT / FACTS["reference"],
                                      "--", path, "--entry", "observe", *arguments], cwd=CORE,
                                     env={**os.environ, "VIVE_LIBRARY_ROOT": str(ROOT)})
    for row, line in zip(CASES, actual.splitlines(), strict=True):
        want = {key: row["expected"][key] for key in ("status", "words", "allocation_attempts")}
        if json.loads(line) != dict(want, elements_held=0, fault=None):
            raise AssertionError((row["id"], line, want))


def native(path):
    directory = path.parent
    unit, binary = directory / "unit.c", directory / "observe"
    unit.write_bytes(subprocess.check_output([CORE / ".lake/build/bin/nativeC", "export",
                                              path, "observe", "vive_vector"]))
    inputs = "".join(" ".join(map(str, [*row["inputs"], row["deny_allocation"]])) + "\n" for row in CASES)
    modes = (["-O0"], ["-O2"], ["-O1", "-fsanitize=address,undefined", "-fno-omit-frame-pointer"])
    for flags in modes:
        subprocess.run([os.environ.get("CC", "cc"), "-std=c11", *flags, "-I", CORE / "runtime",
                        "-I", directory, ROOT / FACTS["observer"], "-o", binary], check=True)
        lines = subprocess.check_output([binary], input=inputs, text=True).splitlines()
        for row, line in zip(CASES, lines, strict=True):
            # The observer itself asserts all four sentinel words on refusal.
            want = {key: value for key, value in row["expected"].items() if key != "raw_words"}
            if json.loads(line) != want:
                raise AssertionError((flags, row["id"], line, want))


if __name__ == "__main__":
    with TemporaryDirectory() as tmp:
        for treatment, source in FACTS["treatments"].items():
            driver = adapter(Path(tmp), HERE / source)
            reference(driver)
            native(driver)
            print(f"{treatment} matched {len(CASES)} histories in Reference and three C builds.")
