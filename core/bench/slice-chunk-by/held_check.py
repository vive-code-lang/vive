"""Run the shared mandatory-resource fixture with a chunk_by client."""
import os
from pathlib import Path
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent
shared = here.parent / "slice-split"
with tempfile.TemporaryDirectory() as folder:
    work = Path(folder)
    base = (shared / "held.vive").read_text()
    before, rest = base.split("# Keep the first predicate reference", 1)
    _, after = rest.split("proc held_split ", 1)
    before = before.replace("../../std/slice_split_predicate.vive",
                            os.path.relpath(here.parents[1] / "std/slice_chunk_by.vive", work))
    before = before.replace("../../std/owned_vector.vive",
                            os.path.relpath(here.parents[1] / "std/owned_vector.vive", work))
    source = work / "held.vive"
    source.write_text(before + (here / "held.vive.in").read_text() + "\nproc held_split " + after)
    subprocess.run([sys.executable, shared / "held_check.py", source], check=True)
