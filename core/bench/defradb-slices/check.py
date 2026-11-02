"""Exercise native worker refusal and the lifetime/thread bounds of the generated Rust API (Linux)."""

import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[1]


def main():
    with tempfile.TemporaryDirectory(prefix="vive-scoped-conformance-") as directory:
        work = Path(directory)
        with (work / "generated.rs").open("w") as out:
            subprocess.run(["lake", "env", "lean", "--run", HERE / "Emit.lean"],
                           cwd=CORE, stdout=out, check=True)
        shutil.copyfile(HERE / "spawn_check.rs", work / "check.rs")
        subprocess.run([os.environ.get("CC", "cc"), "-std=c11", "-c", HERE / "spawn_refusal.c", "-o", "refusal.o"],
                       cwd=work, check=True)
        subprocess.run(["ar", "rcs", "librefusal.a", "refusal.o"], cwd=work, check=True)
        rustc = ["rustc", "--edition=2021", "check.rs"]
        subprocess.run([*rustc, "-O", "-Lnative=.", "-lstatic:+whole-archive=refusal",
                        "-Clink-arg=-Wl,--wrap=pthread_create"],
                       cwd=work, check=True)
        cpus = ",".join(map(str, sorted(os.sched_getaffinity(0))[:4]))
        for budget in ("0", "1"):
            subprocess.run(["taskset", "-c", cpus, "./check", budget], cwd=work, check=True, timeout=20)

        bad = subprocess.run([*rustc, "--emit=metadata", "--cfg", "bad_visitors", "--error-format=json"],
                             cwd=work, capture_output=True, text=True)
        codes = {diag["code"]["code"] for line in bad.stderr.splitlines()
                 if (diag := json.loads(line)).get("code")}
        assert bad.returncode and codes == {"E0521", "E0277"}, bad.stderr
        print("Rust rejected both the escaped element reference and the non-Sync capture")


if __name__ == "__main__":
    main()
