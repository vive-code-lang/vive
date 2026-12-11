"""Run the native project checks against the checkout package driver."""
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]


def invoke(manifest, cache, action="build", *options, error=None):
    proc = subprocess.run([ROOT/"vive", "package", action, manifest, "--cache", cache, *options],
                          capture_output=True, text=True)
    if error is not None:
        assert proc.returncode == 1 and error in proc.stderr, (error, proc)
        return proc.stderr
    if proc.returncode:
        raise RuntimeError(proc.stderr)
    return json.loads(proc.stdout) if action != "lock" else proc.stdout


def run(*cases):
    with tempfile.TemporaryDirectory(prefix=f"vive-{cases[0].__name__}-") as directory:
        work = Path(directory)
        for case in cases:
            case(work)


def run_groups(*groups):
    """Run independent checkouts concurrently, keeping each group's edits in order."""
    with ThreadPoolExecutor() as pool:
        jobs = [pool.submit(run, *group) for group in groups]
        for job in jobs:
            job.result()


def replay(script):
    """Use the suite's clients with the toolchain already built by the caller."""
    sys.path.insert(0, str(ROOT))
    from core.tests.run import run_clients, select

    if status := run_clients(select(['core-packages'], [script], None)):
        raise SystemExit(status)


if __name__ == "__main__":
    replay(__file__)
    print("Package admission, selective imports, shared specialization, incremental builds and opaque native linkage passed.")
