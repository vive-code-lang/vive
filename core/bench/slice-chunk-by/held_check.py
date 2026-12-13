"""Run the shared mandatory-resource fixture with a chunk_by client."""
import argparse
import importlib.util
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
    imports = (here / "trace.vive").read_text().partition("\n\n")[0]
    before = "\n".join(imports if line.startswith("import std.slice_split_predicate ") else line
                       for line in before.splitlines())
    caller = rest[rest.index("pub proc held_split("):]
    source = work / "held.vive"
    source.write_text("\n".join((before, (here / "held.vive.in").read_text(), caller)))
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
