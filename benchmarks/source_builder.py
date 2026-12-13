"""Materialize one historical source generator in an isolated interpreter."""
from pathlib import Path
import re
import runpy
import sys


def physical_workers(original, output):
    """Keep frozen instructions and publish only formerly public workers."""
    text = original.read_text().replace("import storage\n", "")
    text = re.sub(r"^(private )?proc ", lambda m: "proc " if m[1] else "pub proc ", text, flags=re.MULTILINE)
    output.write_text(text)
    return output


def main(script, root, work, prepared):
    sys.path[:0] = [str(script.parent), str(root)]
    builder = runpy.run_path(str(script))
    entry = builder["write_source"](root, work)
    if "write_fixtures" in builder:
        builder["write_fixtures"](root, work, prepared)
    (work / ".entry").write_text(str(Path(entry).resolve()))


if __name__ == "__main__":
    main(*map(Path, sys.argv[1:]))
