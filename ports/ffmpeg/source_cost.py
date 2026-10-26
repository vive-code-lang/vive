"""Count authored source with named model tokenizers; requires tiktoken."""

import argparse
import json
from pathlib import Path
from importlib.metadata import version
import sys

import tiktoken

sys.path.insert(0, str(Path(__file__).resolve().parent))
from reference import CACHE, REVISION


PORT = Path(__file__).resolve().parent
CORE = PORT.parents[1] / "core"
# Inclusive line ranges in the exact pin. Include the C table construction,
# codec-specific setup and both loops, without the unrelated PCM codecs.
REFERENCE = {
    "libavcodec/pcm_tablegen.h": [(32, 38), (46, 62), (64, 81), (108, 130), (133, 139), (141, 147)],
    "libavcodec/pcm.c": [(46, 59), (230, 245), (349, 360), (573, 585)],
}


def counter(encodings, name, chunks):
    return {"source": name, "bytes": sum(len(x.encode()) for x in chunks),
            **{enc.name: sum(len(enc.encode(x, disallowed_special=())) for x in chunks) for enc in encodings}}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--upstream", type=Path, default=CACHE / ("FFmpeg-" + REVISION))
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    encodings = [tiktoken.get_encoding(name) for name in ("o200k_base", "cl100k_base")]
    rows = []
    for source in [*sorted(PORT.glob("*.vive")), CORE / "std/byte_io.vive", PORT / "main.c", PORT / "image.c", PORT / "media.h"]:
        rows.append(counter(encodings, str(source.relative_to(CORE.parent)), [source.read_text()]))
    for source, ranges in REFERENCE.items():
        lines = (args.upstream / source).read_text().splitlines(keepends=True)
        chunks = ["".join(lines[a-1:b]) for a, b in ranges]
        row = counter(encodings, source, chunks)
        row["lines_inclusive"] = ranges
        rows.append(row)
    # A matched edit on the exact same source. Reconstruct the older, fully
    # explicit exit lists from shorthand, leaving instructions and comments alone.
    for source in sorted(PORT.glob("*.vive")):
        original = source.read_text()
        spelled = []
        for line in original.splitlines(keepends=True):
            if " proc " in " " + line and " in " in line and " ok " in line and " err " in line:
                head, exits = line.rstrip("\n").split(" ok ", 1)
                yes, no = exits.split(" err ", 1)
                live = [s.partition(":")[0] for s in head.split(" in ", 1)[1].split()
                        if ":" in s and "?:" not in s]
                def expand(exit_):
                    parts = exit_.split()
                    return " ".join((live + parts[1:]) if parts and parts[0] == "=" else parts) or "-"
                line = f"{head} ok {expand(yes)} err {expand(no)}\n"
            spelled.append(line)
        rows.append(counter(encodings, f"{source.name} with fully spelled exit lists", ["".join(spelled)]))
    report = {"ffmpeg_revision": REVISION, "tiktoken_version": version("tiktoken"), "rows": rows,
              "scope": "Authored text including comments, counted per file or per listed C range. Excludes generated code, prompts, tools, teaching, retries, and billed model tokens."}
    output = json.dumps(report, indent=2) + "\n"
    if args.out: args.out.write_text(output)
    else: print(output, end="")


if __name__ == "__main__":
    main()
