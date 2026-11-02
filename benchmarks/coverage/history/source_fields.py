"""Inventory numeric fields in every original Git data version without sampling rows."""
from collections import Counter, defaultdict
import csv
import gzip
import io
import json
import math
import re
import subprocess
import tarfile


STRUCTURED = (".json", ".jsonl", ".ndjson", ".tsv", ".csv", ".json.gz", ".jsonl.gz", ".tsv.gz", ".csv.gz", ".callgrind.gz")
TEXT = (".txt", ".log", ".stdout", ".stderr")
LABEL_KEYS = ("case", "benchmark", "workload", "operation", "event", "stage", "phase", "scope", "kind",
              "measurement", "metric", "label", "unit", "mode", "method", "test", "profile", "role", "arm",
              "name", "source", "procedure", "variant", "action", "quantity")
NUMBER = re.compile(r"^[+-]?(?:\d[\d,]*(?:\.\d*)?|\.\d+)(?:[eE][+-]?\d+)?(?:\s*(?:ns|µs|us|ms|s|seconds?|bytes?|KiB|MiB|GiB|%|×|x|instructions|cycles))?$", re.I)
BOUNDS = re.compile(r"^([+-]?[0-9.]+)[x×]?\s*\[\s*([+-]?[0-9.]+)\s*[,–—]\s*([+-]?[0-9.]+)\s*\]$")
DYNAMIC_ID = re.compile(r"^(?:\d{4,}|[0-9a-f]{20,}|[0-9a-f]{8}-[0-9a-f-]{20,})$", re.I)


def numeric(value):
    if isinstance(value, bool):
        return False
    if isinstance(value, (int, float)):
        return math.isfinite(value)
    return isinstance(value, str) and len(value) < 70 and bool(NUMBER.fullmatch(value.strip()))


def labels(row):
    return {
        key: str(value)
        for key, value in row.items()
        if key in LABEL_KEYS and type(value) in (str, int) and len(str(value)) <= 170
    }


class Field:
    def __init__(self):
        self.count = 0
        self.labels = defaultdict(set)
        self.events = Counter()

    def add(self, names, count=1):
        self.count += count
        for key, value in names.items():
            self.labels[key].add(value)
        dimensions = ("case", "benchmark", "workload", "operation", "stage",
                      "phase", "event", "metric", "scope", "kind", "mode")
        event = tuple((key, names[key]) for key in dimensions if key in names)
        if not event:
            event = tuple((key, names[key]) for key in ("source", "name", "procedure")
                          if key in names)
        self.events[event] += count

    def to_dict(self):
        out = {"count": self.count, "labels": {key: sorted(values) for key, values in sorted(self.labels.items())}}
        if self.events and (len(self.events) > 1 or next(iter(self.events))):
            out["events"] = [[dict(event), count] for event, count in sorted(self.events.items())]
        return out


def read_json(value, field, names, result, counters):
    if isinstance(value, dict):
        local = labels(value)
        if local:
            names = {**names, **local}
        for key, child in value.items():
            part = "{id}" if DYNAMIC_ID.match(key) else key
            read_json(child, field + (part,), names, result, counters)
    elif isinstance(value, list):
        for child in value:
            read_json(child, field + ("[]",), names, result, counters)
    elif numeric(value):
        result[field].add(names)
        counters["numeric_observations"] += 1
    elif isinstance(value, str) and BOUNDS.fullmatch(value.strip()):
        for part in ("point estimate", "interval lower", "interval upper"):
            result[field + (part,)].add(names)
        counters["numeric_observations"] += 3
    elif value is not None:
        counters["other_scalar_observations"] += 1


def delimited(data, sep, fields, counts, source_cases=False, columns=None):
    stream = io.TextIOWrapper(io.BytesIO(data), encoding="utf-8-sig", errors="replace", newline="")
    reader = csv.DictReader(stream, delimiter=sep, fieldnames=columns)
    for row in reader:
        names = labels(row)
        if source_cases:
            names["case"] = row["path"]
        for key, value in row.items():
            if key is None:
                counts["unheaded_table_cells"] += len(value)
            elif numeric(value):
                fields[(key,)].add(names)
                counts["numeric_observations"] += 1
            elif value and BOUNDS.fullmatch(value.strip()):
                for part in ("point estimate", "interval lower", "interval upper"):
                    fields[(key, part)].add(names)
                counts["numeric_observations"] += 3
            elif value:
                counts["other_scalar_observations"] += 1


def callgrind(data, fields, counts):
    events = []
    positions = 1
    functions = {}
    names = {}
    edge = False
    for line in data.decode(errors="replace").splitlines():
        if line.startswith("events:"):
            events = line.partition(":")[2].split()
        elif line.startswith("positions:"):
            positions = len(line.partition(":")[2].split())
        elif line.startswith(("fn=", "cfn=")):
            key, _, identifier = line.partition("=")
            match = re.fullmatch(r"\((\d+)\)(?: (.+))?", identifier)
            if match and match[2]:
                functions[match[1]] = match[2]
            name = functions.get(match[1], identifier) if match else identifier
            if key == "fn":
                names = {"function": name}
            else:
                names["callee"] = name
        elif line.startswith("calls="):
            edge = True
            fields[("function calls",)].add(names)
            counts["numeric_observations"] += 1
        elif line.startswith(("summary:", "totals:")):
            kind, _, values = line.partition(":")
            for event, value in zip(events, values.split()):
                if numeric(value):
                    fields[(kind, event)].add({"event": event})
                    counts["numeric_observations"] += 1
        elif line and line[0] in "*+-0123456789":
            kind = "callee costs" if edge else "source position costs"
            scope = names if edge else {key: value for key, value in names.items() if key != "callee"}
            for event, value in zip(events, line.split()[positions:]):
                if numeric(value):
                    fields[(kind, event)].add(scope)
                    counts["numeric_observations"] += 1
            edge = False
    counts["callgrind_event_columns"] += len(events)


def png_summary(data, fields, counts):
    comparisons = ("limit/base", "offset/base", "window/base", "window/offset")
    direction = ""
    for line in data.decode().splitlines():
        if line.startswith(("forward ", "reverse ")):
            direction = line.split()[0]
            continue
        columns = line.split("\t")
        if len(columns) != 7:
            continue
        shape = f"{columns[0]} channels {columns[1]} Adam7 {columns[2]}"
        for name, value in zip(comparisons, columns[3:]):
            if not BOUNDS.fullmatch(value.strip()):
                raise ValueError(f"Malformed PNG comparison {value}")
            for statistic in ("paired median", "lower quartile", "upper quartile"):
                fields[(direction, name, statistic)].add({"case": shape})
                counts["numeric_observations"] += 1


def text_tables(data, fields, counts):
    """Preserve tabular sizes and /usr/bin/time counters from historical text logs."""
    text = data.decode(errors="replace")
    for line in text.splitlines():
        for label, match in [
            ("child user seconds",re.search(r"User time \(seconds\)\s*:\s*(\d+(?:\.\d+)?)",line)),
            ("child system seconds",re.search(r"System time \(seconds\)\s*:\s*(\d+(?:\.\d+)?)",line)),
            ("peak RSS KiB",re.search(r"Maximum resident set size \(kbytes\)\s*:\s*(\d+)",line)),
            ("elapsed seconds",re.search(r"^(?:real\s+|elapsed(?:_s| seconds)?\s*[=:]\s*)(\d+(?:\.\d+)?)\s*$",line,re.I)),
            ("elapsed process time",re.search(r"Elapsed \(wall clock\) time.*:\s*(?:\d+:)*\d+(?:\.\d+)?\s*$",line))]:
            if match:
                fields[(label,)].add({})
                counts["numeric_observations"] += 1
        m=re.match(r"^\s*(\d+)\s+(\d+)\s+(\d+)\s+(\d+)\s+[\da-fA-F]+\s+(.+?\.(?:o|so|a|dylib))(?:\s|$)",line)
        if m:
            for k in ("text bytes","data bytes","bss bytes","object section total bytes"):
                fields[(k,)].add({"case":m.group(5)})
                counts["numeric_observations"] += 1
    counts["text_lines"] += len(text.splitlines())


def decode(name, data):
    fields = defaultdict(Field)
    counts = Counter()
    if name.endswith(".gz"):
        data = gzip.decompress(data)
        name = name[:-3]

    if name.endswith(".json"):
        kind = "json"
        read_json(json.loads(data), (), {}, fields, counts)
    elif name.endswith((".jsonl", ".ndjson")):
        kind = "jsonl"
        for line in data.splitlines():
            if not line.strip():
                continue
            try:
                value = json.loads(line)
            except (ValueError, UnicodeDecodeError):
                counts["unparsed_jsonl_lines"] += 1
                continue
            read_json(value, (), {}, fields, counts)
    elif name.endswith((".tsv", ".csv")):
        kind = "table"
        if name.endswith("png/windows/raster-summary.tsv"):
            png_summary(data, fields, counts)
        elif name.endswith("multi-export/ffmpeg.tsv"):
            counts["input_manifest_rows"] += len(data.splitlines())
        elif name.endswith(("png/windows/raster-forward.tsv", "png/windows/raster-reverse.tsv")):
            delimited(data, "\t", fields, counts, columns=(
                "width", "height", "channels", "adam7", "block", "arm", "repeats", "elapsed_ns"))
        elif name.endswith("png/windows/cli-summary.tsv"):
            delimited(data, "\t", fields, counts, columns=("case", "comparison", "median", "q1", "q3"))
        elif name.endswith("hash-storage/region/results/intervals.tsv"):
            delimited(data, "\t", fields, counts, columns=("pid", "completed_intervals", "summed_elapsed_ns"))
        elif name.endswith(("heap-topk/results/scores-4096-8-euclidean.tsv",
                            "heap-topk/results/scores-4096-128-euclidean.tsv")):
            delimited(data, "\t", fields, counts, columns=("record_id", "score_bits"))
        elif name.endswith("deque-window/results/profile/instructions.tsv"):
            delimited(data, " ", fields, counts, columns=("arm", "guest_ir"))
        elif name.endswith("optimizer/copy-runs/fifo-cells.tsv"):
            # Each ratio is followed by its own q25/q75 columns in this original table.
            columns = ("source", "case", "unit", "stock", "scalar", "map", "map/stock",
                       "map_stock_q25", "map_stock_q75", "map/scalar", "map_scalar_q25", "map_scalar_q75")
            delimited(data.split(b"\n", 1)[1], "\t", fields, counts, columns=columns)
        else:
            delimited(data, "\t" if name.endswith(".tsv") else ",", fields, counts,
                      source_cases=name.rsplit("/", 1)[-1] == "source-refusal.tsv")
    elif name.endswith(".callgrind"):
        kind = "callgrind"
        callgrind(data, fields, counts)
    elif name.endswith(TEXT):
        kind = "text"
        text_tables(data, fields, counts)
    else:
        raise ValueError(f"Unsupported source format {name}")
    return kind, counts, fields


def versions(log, public, suffixes=STRUCTURED + TEXT + (".tar.gz",)):
    paths = defaultdict(dict)
    commits = set()
    for line in log.read_text().splitlines():
        if line.startswith("@@"):
            revision = line[2:].split()[0]
            commits.add(revision)
        elif line.startswith(":"):
            entry, path = line.split("\t", 1)
            blob = entry.split()[3]
            if not int(blob, 16) or not path.endswith(suffixes):
                continue
            previous = paths[blob].get(path)
            if previous is None or (revision in public and previous not in public):
                paths[blob][path] = revision
    return paths, commits


def scan(repo, scratch):
    public = set((scratch / "history-public-ids.txt").read_text().splitlines())
    sources, commits = versions(scratch / "history-raw-all.txt", public)
    git = ["git", "--no-lazy-fetch", "-C", str(repo), "cat-file", "--batch"]
    counts = Counter()
    unknown = []

    def record(blob, pins, name, data, stream, member=None):
        try:
            kind, stats, fields = decode(name, data)
        except (ValueError, OSError, csv.Error, UnicodeDecodeError) as error:
            unknown.append({"blob": blob, "paths": pins, "member": member, "reason": str(error)})
            return
        counts["decoded_units"] += 1
        counts["numeric_schema_fields"] += len(fields)
        for key in ("numeric_observations", "other_scalar_observations",
                    "unparsed_jsonl_lines", "unheaded_table_cells"):
            counts[key] += stats[key]
        entry = {"blob": blob, "pins": pins, "format": kind, "stats": dict(stats),
                 "fields": [[list(path), value.to_dict()] for path, value in sorted(fields.items())]}
        if member:
            entry["member"] = member
        stream.write(json.dumps(entry, separators=(",", ":"), ensure_ascii=False) + "\n")

    output = scratch / "fields/raw-fields.jsonl.gz"
    with subprocess.Popen(git, stdin=subprocess.PIPE, stdout=subprocess.PIPE) as objects:
        with gzip.open(output, "wt", encoding="utf-8", compresslevel=3) as stream:
            for blob, pins in sorted(sources.items()):
                objects.stdin.write((blob + "\n").encode())
                objects.stdin.flush()
                header = objects.stdout.readline().decode().split()
                if len(header) < 3:
                    unknown.append({"blob": blob, "paths": pins, "reason": "Git blob unavailable"})
                    continue
                data = objects.stdout.read(int(header[-1]))
                objects.stdout.read(1)
                name = min(pins)
                counts["git_blobs"] += 1
                if name.endswith(".tar.gz"):
                    counts["tar_blobs"] += 1
                    with tarfile.open(fileobj=io.BytesIO(data), mode="r:gz") as archive:
                        for member in archive:
                            if member.isfile():
                                counts["tar_members"] += 1
                                if member.name.lower().endswith(STRUCTURED + TEXT):
                                    record(blob, pins, member.name, archive.extractfile(member).read(),
                                           stream, member=member.name)
                else:
                    counts["text_blobs" if name.endswith(TEXT) else "structured_blobs"] += 1
                    record(blob, pins, name, data, stream)
        objects.stdin.close()

    summary = {
        "reachable_commits": len(commits),
        "paths": len({path for aliases in sources.values() for path in aliases}),
        **dict(counts),
        "unparsed_units": unknown,
    }
    (scratch / "fields/extraction.json").write_text(json.dumps(summary, indent=2) + "\n")
