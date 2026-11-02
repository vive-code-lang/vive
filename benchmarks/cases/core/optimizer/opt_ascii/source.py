"""Use the checked ASCII loop from the original predicate-run generator."""
import runpy


def write_source(root, work):
    generator = runpy.run_path(str(root / "core/bench/optimizer/byte-predicate-run/check.py"))
    path = work / "ascii.vive"
    path.write_text(generator["source"]("low", "lt byte 128", True))
    return path
