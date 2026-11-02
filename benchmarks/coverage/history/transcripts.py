"""Reconcile the finite original native-output survey with its numeric companion receipts."""

from collections import Counter
from functools import lru_cache
from pathlib import Path
import csv
import gzip
import io
import json
import re
import subprocess


DIRECTORY = Path(__file__).resolve().parent
NUMBER_ROW = re.compile(r"^\s*[0-9]+(?:[ \t]+[0-9]+){0,4}\s*$")
JOB_KEYS = {
    "pid", "argv", "command", "arm", "role", "compiler", "exit_code", "elapsed_ns",
    "start_ns", "start_utc_ns", "stage", "phase", "case",
}


def git(repo, *args):
    return subprocess.check_output(["git", "--no-lazy-fetch", "-C", str(repo), *args])


def jobs(value):
    if isinstance(value, list):
        for item in value:
            yield from jobs(item)
    elif isinstance(value, dict):
        if JOB_KEYS.intersection(value) and isinstance(value.get("stdout"), str):
            yield value
        for item in value.values():
            if isinstance(item, (dict, list)):
                yield from jobs(item)


def output_form(text):
    if NUMBER_ROW.fullmatch(text):
        return f"numeric-{len(text.split())}"
    if text.lstrip().startswith("{"):
        try:
            value = json.loads(text)
        except ValueError:
            return None
        if isinstance(value, dict) and any(re.search(r"time|_ns$|_ms$|rss|instruction", key, re.I) for key in value):
            return "encoded-metric-object"
    return None


@lru_cache(maxsize=64)
def companion_values(repo, pin, path):
    rows = csv.DictReader(io.StringIO(git(repo, "show", f"{pin}:{path}").decode()), delimiter="\t")
    names = rows.fieldnames or []
    duration = next((key for key in ("elapsed_ns", "operation_ns", "inner_ns", "total_ns", "ns") if key in names), None)
    digest = next((key for key in ("digest", "checksum", "sum") if key in names), None)
    if duration is None:
        return Counter(), Counter()
    intervals = Counter()
    pairs = Counter()
    for row in rows:
        try:
            value = int(row[duration])
            intervals[value] += 1
            if digest is not None:
                pairs[value, int(row[digest])] += 1
        except (ValueError, TypeError):
            continue
    return intervals, pairs


def read(repo, blob, path):
    payload = git(repo, "cat-file", "blob", blob)
    if path.endswith(".gz"):
        payload = gzip.decompress(payload)
        path = path[:-3]
    if path.endswith((".jsonl", ".ndjson")):
        return [json.loads(line) for line in payload.splitlines() if line.strip()]
    return json.loads(payload)


def collect(repo):
    sources = json.loads(gzip.open(DIRECTORY / "transcript-sources.json.gz", "rt").read())
    result = []
    totals = Counter()
    for source in sources:
        document = read(repo, source["git_blob"], source["source"])
        rows = [row for row in jobs(document) if output_form(row["stdout"]) == source["form"]]
        category = source["kind"]
        counts = Counter()
        stages = Counter()
        durations = []
        program_pairs = Counter()
        if category == "operation clock":
            position = source["duration_column"]
            for row in rows:
                values = tuple(map(int, row["stdout"].split()))
                duration = values[position]
                stages[row.get("stage", row.get("phase", "unlabelled"))] += 1
                durations.append(duration)
                numeric_fields = (
                    row.get("elapsed_ns"), row.get("operation_ns"), row.get("lifetime_ns"),
                    row.get("duration_ns"), row.get("total_ns"), row.get("inner_ns"),
                )
                if duration in numeric_fields:
                    counts["same_record_numeric_duration"] += 1
                else:
                    program_pairs[duration, values[1 - position]] += 1
            remaining = Counter()
            for (duration, _), n in program_pairs.items():
                remaining[duration] += n
            matches = {}
            for path in source.get("companion_tables", []):
                intervals, pairs = companion_values(repo, source["revision"], path)
                common = sum((remaining & intervals).values())
                if common:
                    matches[path] = common, sum((program_pairs & pairs).values())
            if matches:
                matched_path = max(matches, key=matches.get)
                common, both = matches[matched_path]
                counts["same_duration_and_digest_in_table"] = both
                counts["same_duration_in_table"] = common - both
            else:
                matched_path = None
            counts["duration_in_child_output"] = len(rows) - sum(counts.values())
        elif category == "encoded compiler result":
            cases = [case["api_observation"] for case in document["cases"] if "api_observation" in case]
            for row in rows:
                value = json.loads(row["stdout"])
                if value not in cases:
                    raise ValueError(f"Compiler transcript has no corresponding structured observation in {source['source']}")
                counts["same_compiler_result_in_case"] += 1
        elif category == "tree search counters":
            count_path = source["source"].rsplit("/", 1)[0] + "/counts.tsv"
            counts_table = csv.DictReader(io.StringIO(git(repo, "show", source["revision"] + ":" + count_path).decode()), delimiter="\t")
            expected = Counter((int(r["digest"]), int(r["nodes"]), int(r["comparisons"])) for r in counts_table)
            actual = Counter(tuple(map(int, r["stdout"].split())) for r in rows)
            if expected != actual:
                raise ValueError(f"Original search-count receipts disagree at {source['source']}")
            counts["same_search_counters_in_table"] = len(rows)
        else:
            counts["qualification_output"] = len(rows)
        item = {key: value for key, value in source.items() if key != "companion_tables"}
        item.update(records=len(rows), classification=dict(sorted(counts.items())))
        if durations:
            item["nanosecond_range"] = [min(durations), max(durations)]
            item["stages"] = dict(sorted(stages.items()))
            if matched_path:
                item["matching_duration_table"] = matched_path
        result.append(item)
        totals.update(counts)
    return {
        "structured_units_screened": 4574,
        "source_files": len({row["source"] for row in result}),
        "source_and_output_forms": len(result),
        "numeric_output_records": sum(row["records"] for row in result),
        "classification": dict(sorted(totals.items())),
        "records": result,
    }
