"""Run the shared mandatory-resource fixture with a chunk_by client."""
import argparse
import importlib.util
import os
from pathlib import Path
import sys
import tempfile

here = Path(__file__).resolve().parent
shared = here.parent / "slice-split"
spec = importlib.util.spec_from_file_location("held_receiver", shared / "held_check.py")
receiver = importlib.util.module_from_spec(spec)
sys.dont_write_bytecode = True
spec.loader.exec_module(receiver)

def run(work):
    base = (shared / "held.vive").read_text()
    before, rest = base.split("# Keep the first predicate reference", 1)
    _, after = rest.split("proc held_split ", 1)
    before = before.replace("../../std/slice_split_predicate.vive",
                            os.path.relpath(here.parents[1] / "std/slice_chunk_by.vive", work))
    before = before.replace("../../std/owned_vector.vive",
                            os.path.relpath(here.parents[1] / "std/owned_vector.vive", work))
    source = work / "held.vive"
    source.write_text(before + (here / "held.vive.in").read_text() + "\nproc held_split " + after)
    receiver.check(source, work)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    if args.out:
        work = args.out.resolve()
        work.mkdir(parents=True)
        run(work)
    else:
        with tempfile.TemporaryDirectory() as folder:
            run(Path(folder))
