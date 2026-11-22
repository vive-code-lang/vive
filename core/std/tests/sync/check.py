"""Run joined ownership, launch refusal and cooperative cancellation on real pthreads."""
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
CORE = Path(os.environ.get("VIVE_CORE", HERE.parents[2]))
NATIVE = CORE / ".lake/build/bin/nativeC"


def check(work):
    for left, right, value in [(0, 0, 39), (0, 1, 19), (1, 0, 290), (1, 1, 23)]:
        result = subprocess.check_output(
            [NATIVE, "reference", HERE / "results.vive", "outcomes", str(left), str(right)]
        )
        assert json.loads(result) == {"status": "ok", "result": value}

    units = [HERE / "main.c", CORE / "runtime/sync.c"]
    for file, entry, export in [
        ("results", "outcomes", "vive_outcomes"),
        ("store", "run", "vive_store"),
        ("stop", "cancel_join", "vive_cancel"),
    ]:
        unit = work / (file + ".c")
        with unit.open("w") as out:
            subprocess.run([NATIVE, "export", HERE / (file + ".vive"), entry, export,
                            "--trust-foreign-module", HERE.parents[1] / "sync.vive"],
                           check=True, stdout=out)
        units.append(unit)
    binary = work / "sync"
    for flags in [[], ["-DREFUSE_LAUNCH", "-Dpthread_create=refuse_launch"]]:
        subprocess.run([os.environ.get("CC", "cc"), "-std=c11", "-O2", "-pthread",
                        "-I", CORE / "runtime", *flags, *units, "-o", binary], check=True)
        subprocess.run([binary], check=True)
    print("Joined typed outcomes, shared updates, cancellation and launch refusal passed")


if __name__ == "__main__":
    with TemporaryDirectory() as temp:
        check(Path(temp))
