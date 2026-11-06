"""Run the Core and native compilers with deterministic diagnostics."""
import subprocess

from manifest import encode


def execute(argv):
    run = subprocess.run(argv, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    if run.returncode:
        raise ValueError(run.stderr.strip() or run.stdout.strip() or f"{argv[0]} failed")


def write(path, data):
    path.write_text(encode(data))
    return str(path)


