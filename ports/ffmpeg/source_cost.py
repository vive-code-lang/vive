"""Count authored source with named model tokenizers; requires tiktoken."""

import argparse
import json
from pathlib import Path
from importlib.metadata import version
import subprocess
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


def spelled_exits(source, *, additive_only):
    result = []
    for line in source.splitlines(keepends=True):
        if " proc " in " " + line and " in " in line and " ok " in line and " err " in line:
            head, exits = line.rstrip("\n").split(" ok ", 1)
            yes, no = exits.split(" err ", 1)
            live = [s.partition(":")[0] for s in head.split(" in ", 1)[1].split()
                    if ":" in s and "?:" not in s]

            def expand(exit_):
                parts = exit_.split()
                if parts[0] == "=" and (len(parts) > 1 or not additive_only):
                    return " ".join(live + parts[1:]) or "-"
                return exit_

            line = f"{head} ok {expand(yes)} err {expand(no)}\n"
        result.append(line)
    return "".join(result)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--upstream", type=Path, default=CACHE / ("FFmpeg-" + REVISION))
    parser.add_argument("--out", type=Path)
    parser.add_argument("--revision", help="measure this committed tree instead of current working files")
    args = parser.parse_args()
    encodings = [tiktoken.get_encoding(name) for name in ("o200k_base", "cl100k_base")]
    rows = []
    root = CORE.parent
    if args.revision:
        def git(*argv):
            return subprocess.check_output(["git", *argv], cwd=root, text=True)
        revision = git("rev-parse", "--verify", "--end-of-options", args.revision + "^{commit}").strip()
        paths = git("ls-tree", "-r", "--name-only", revision, "ports/ffmpeg", "core/std/byte_io.vive").splitlines()
        read = lambda path: git("show", revision + ":" + path)
    else:
        revision = "working tree"
        paths = [str(p.relative_to(root)) for p in PORT.iterdir()] + ["core/std/byte_io.vive"]
        read = lambda path: (root / path).read_text()
    applications = sorted(p for p in paths if p.startswith("ports/ffmpeg/") and p.endswith(".vive") and p.count("/") == 2)
    host = [p for p in ("core/std/byte_io.vive", "core/std/bit_reader.vive", "ports/ffmpeg/main.c", "ports/ffmpeg/image.c",
                        "ports/ffmpeg/video_stream.c", "ports/ffmpeg/media.h") if p in paths]
    for path in applications + host:
        rows.append(counter(encodings, path, [read(path)]))
    for source, ranges in REFERENCE.items():
        lines = (args.upstream / source).read_text().splitlines(keepends=True)
        chunks = ["".join(lines[a-1:b]) for a, b in ranges]
        row = counter(encodings, source, chunks)
        row["lines_inclusive"] = ranges
        rows.append(row)
    for path in applications:
        original = read(path)
        for label, additive in (("before additive exits", True), ("with fully spelled exit lists", False)):
            rows.append(counter(encodings, f"{Path(path).name} {label}", [spelled_exits(original, additive_only=additive)]))
    report = {"ffmpeg_revision": REVISION, "vive_revision": revision, "tiktoken_version": version("tiktoken"), "rows": rows,
              "scope": "Authored text including comments, counted per file or per listed C range. Excludes generated code, prompts, tools, teaching, retries, and billed model tokens."}
    output = json.dumps(report, indent=2) + "\n"
    if args.out: args.out.write_text(output)
    else: print(output, end="")


if __name__ == "__main__":
    main()
