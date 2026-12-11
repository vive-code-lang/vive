"""Run the native project checks against the checkout package driver."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]


def invoke(manifest, cache, action="build", *options, success=True):
    proc = subprocess.run([ROOT/"vive", "package", action, manifest, "--cache", cache, *options],
                          capture_output=True, text=True)
    if success:
        if proc.returncode:
            raise RuntimeError(proc.stderr)
        return json.loads(proc.stdout) if action != "lock" else proc.stdout
    assert proc.returncode and proc.stderr
    return proc.stderr


def run(*cases):
    with tempfile.TemporaryDirectory(prefix="vive-packages-") as directory:
        work = Path(directory)
        for case in cases:
            case(work)


if __name__ == "__main__":
    for client in sorted(HERE.glob("native_*.py")):
        subprocess.run([sys.executable, client], check=True)
    print("Package admission, selective imports, shared specialization, incremental builds and opaque native linkage passed.")
