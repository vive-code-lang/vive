import os
from pathlib import Path
import subprocess

from benchmarks.build import lake_for


def write_source(root, directory):
    source = root / "core/bench/map-residents"
    lean = Path(lake_for(root / "core", None)).with_name("lean")
    env = {**os.environ, "LEAN_PATH": str(directory.resolve())}
    subprocess.run([lean, "-o", directory / "Checker.olean", "Checker.lean"], cwd=source, env=env, check=True)
    edits = subprocess.check_output([lean, "Lower.lean"], cwd=source, env=env, text=True)
    program = directory / "residents.vive"
    program.write_text((source / "client.vive.in").read_text().replace("# EDIT_PAIR", edits))
    return program
