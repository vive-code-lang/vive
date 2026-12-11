"""Replay synchronization clients against the selected Core tools."""
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
CORE = Path(os.environ.get("VIVE_CORE", HERE.parents[2]))
VIVE = CORE / ".lake/build/bin/vive"
NATIVE = CORE / ".lake/build/bin/nativeC"


def check_source(path, source, reason=None):
    path.write_text(source)
    result = subprocess.run([VIVE, "check", path], capture_output=True, text=True)
    if reason:
        assert result.returncode == 1 and reason in result.stderr, result
    else:
        assert result.returncode == 0, result.stderr


def replay(check):
    with TemporaryDirectory() as temp:
        check(Path(temp))


if __name__ == "__main__":
    sys.path.insert(0, str(HERE.parents[3]))
    from core.tests.run import run_clients, select

    os.environ["VIVE_CORE"] = str(CORE.resolve())
    sys.exit(run_clients(select(["core-linked-calls"], [__file__], None)))
