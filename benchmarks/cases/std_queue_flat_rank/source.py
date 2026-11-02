"""Assemble the retained fused heap operations with this suite's checked Core library."""
import gzip
import os
import struct
from pathlib import Path

HERE = Path(__file__).resolve().parent


def write_source(root, work):
    library = root / "core/std/binary_heap.vive"
    lines = library.read_text().splitlines()
    for i, line in enumerate(lines):
        if line.startswith("import "):
            lines[i] = "import " + os.path.relpath(library.parent / line.removeprefix("import "), work)
    (work / "heap.vive").write_text("\n".join(lines) + "\n" + (HERE / "heap_ops.vive.inc").read_text())
    (work / "ranked.vive").write_text((HERE / "ranked.vive").read_text())
    entry = work / "stream.vive"
    entry.write_text((HERE / "stream.vive").read_text())
    return entry


def write_fixtures(root, work, prepared):
    for dimensions in (8, 128):
        path = root / "benchmarks/studies/defradb_flat" / f"scores-{dimensions}.tsv.gz"
        with gzip.open(path, "rt") as source, (prepared / f"scores-{dimensions}.bin").open("wb") as output:
            for line in source:
                node, distance = line.split()
                output.write(struct.pack("<QQ", int(node), int(distance, 16)))
