"""Build the copy-on-query control from the same lifecycle used by borrowed lookup."""
from pathlib import Path


def write_source(root: Path, work: Path) -> Path:
    source = root / "core/bench/packed-lookup/lifecycle.vive"
    program = source.read_text().replace("import borrowed.vive",
                                         "import repo/core/bench/packed-lookup/copying.vive")
    entry = work / "copying-lifecycle.vive"
    entry.write_text(program)
    return entry
