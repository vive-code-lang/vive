"""Read original native footprints, mutable-slice instruction tables and H.264 transcripts."""
from collections import Counter
import io
import json
from pathlib import Path
import re
import subprocess
import tarfile

from source_fields import decode
from transcripts import collect as child_transcripts


def git(repo, *args):
    return subprocess.check_output(["git", "--no-lazy-fetch", "-C", str(repo), *args])


def mutable_slice_instructions(repo):
    split = "core/bench/slice-split/mutable/README.md"
    tables = []
    for revision, path, heading, study in (
        ("076b6925", split, "| 65,536 words |", "stdlib-mutable-predicate-splits"),
        ("1611b5c8", split, "| Operations |", "stdlib-mutable-one-sided-takes"),
        ("3df39c644", "core/bench/slice-chunks/mutable/README.md", "| 65,536 words |",
         "stdlib-mutable-predicate-splits"),
    ):
        source = f"{revision}:{path}"
        lines = git(repo, "show", source).decode().splitlines()
        start = next(i for i, line in enumerate(lines) if line.startswith(heading))
        rows = []
        for line in lines[start + 2:]:
            if not line.startswith("|"):
                break
            cells = [cell.strip() for cell in line.strip("|").split("|")]
            row = {"operation": cells[0]}
            if len(cells) == 4:
                row["direction"] = cells[1]
            if len(cells) == 5:
                row["width"] = cells[1]
                row["visits"] = cells[2]
            row["vive_instructions"] = int(cells[-2].replace(",", ""))
            row["rust_instructions"] = int(cells[-1].replace(",", ""))
            rows.append(row)
        tables.append({"source": source, "git_blob": git(repo, "rev-parse", source).decode().strip(),
                       "line": start + 1, "words": 65536, "study": study, "rows": rows})

    predicate_source = tables[0]["source"]
    sentence = next(line for line in git(repo, "show", predicate_source).decode().splitlines()
                    if line.startswith("Selecting the scan direction once"))
    changes = re.findall(r"from ([\d,]+) to ([\d,]+)", sentence)
    return {
        "tables": tables,
        "numeric_table_values": 2 * sum(len(table["rows"]) for table in tables),
        "previous_scan_comparison": [
            {"operation": name, "previous_instructions": int(previous.replace(",", "")),
             "selected_instructions": int(selected.replace(",", ""))}
            for name, (previous, selected) in zip(("dense traversal", "no separators"), changes, strict=True)
        ],
        "scope": "The original Markdown gives nine predicate, six endpoint and seven fixed-width traversal profiles on 65,536 words. "
                 "Its scan-direction sentence adds two predecessor counts and repeats two selected table cells. "
                 "The registered studies reproduce the larger original marked grids, with fixture setup and "
                 "output validation outside the counted region.",
    }


def collect(repo):
    records = []
    revision = "f2b60aaf9"
    directory = "core/bench/deque-window/results/split-entry"
    for arm in ("old-window", "raw-window", "split-window"):
        path = f"{directory}/{arm}.symbols"
        ref = f"{revision}:{path}"
        functions = []
        for line in git(repo, "show", ref).decode().splitlines():
            match = re.fullmatch(r"([0-9a-f]+) ([0-9a-f]+) ([Tt]) (\S+)", line)
            if match:
                functions.append({"symbol": match[4], "offset": int(match[1], 16),
                                  "text_bytes": int(match[2], 16)})
        records.append({"source": ref, "git_blob": git(repo, "rev-parse", ref).decode().strip(),
                        "scope": "Original defined-function sizes from nm. Offsets identify layout.",
                        "functions": functions})

    section = []
    revision = "786b97ac2"
    directory = "core/bench/vector-iteration/results/back-only/sources"
    for arm in ("direct", "public", "raw"):
        ref = f"{revision}:{directory}/{arm}.text"
        section.append({"source": ref, "git_blob": git(repo, "rev-parse", ref).decode().strip(),
                        "text_bytes": len(git(repo, "show", ref))})

    ref = "64e5a9889:ports/ffmpeg/h264_cabac/skip-linux/originals.tar.gz"
    transcript_rows = []
    fields = Counter()
    with tarfile.open(fileobj=io.BytesIO(git(repo, "show", ref)), mode="r:gz") as archive:
        for member in archive:
            if not member.isfile() or not member.name.endswith(".counts"):
                continue
            data = archive.extractfile(member).read()
            if member.name.startswith("native-transcripts/"):
                _, _, source_fields = decode(member.name + ".json", data)
                values = {".".join(field): row.count for field, row in source_fields.items()}
            else:
                values = {}
                for line in data.decode().splitlines():
                    column, *numbers = line.split()
                    values[column] = sum(1 for number in numbers if re.fullmatch(r"-?\d+", number))
            fields.update(values)
            transcript_rows.append({"member": member.name, "numeric_values": values})
    return {
        "native_child_outputs": child_transcripts(repo),
        "mutable_slice_marked_instructions": mutable_slice_instructions(repo),
        "deque_window_symbol_sizes": records,
        "iterator_machine_text": {
            "sources": section,
            "scope": "Three original Clang -O3 -march=x86-64-v3 builds produced the same 524-byte text section. The original timing ran the public arm.",
        },
        "cabac_syntax_qualification": {
            "source": ref, "git_blob": git(repo, "rev-parse", ref).decode().strip(),
            "scope": "Original native transcripts and skip outcomes count exercised syntax categories and contexts during real decoding. The performance runs have separate elapsed/CPU observers.",
            "members": transcript_rows, "numeric_values": sum(fields.values()),
            "schema_totals": dict(fields),
        },
    }
