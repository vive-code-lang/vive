#!/usr/bin/env python3
"""Reconcile every field and receiver, or independently rescan the original Git data."""
import argparse
from collections import Counter
import gzip
import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]


def load(name):
    return json.loads((HERE / name).read_text())


def verify():
    summary = load("summary.json")
    receivers = load("receivers.json")
    values_by_status = Counter()
    fields_by_status = Counter()
    observed_fields = 0
    numeric_values = 0
    aliases = set()
    with gzip.open(HERE / "fields.jsonl.gz", "rt") as source:
        for line in source:
            row = json.loads(line)
            numeric_values += row["numeric_observations"]
            total = sum(row["excluded_observations"].values())
            for field, metric, observations, groups in row.get("fields", []):
                aliases.update(row["pins"])
                observed_fields += 1
                total += observations
                if sum(group[1] for group in groups) != observations:
                    raise ValueError(f"Receiver counts differ for {row['path']} {field}")
                for index, count, *events in groups:
                    if events and sum(number for _, number in events[0]) != count:
                        raise ValueError(f"Event counts differ for {row['path']} {field}")
                    status = receivers[index]["status"]
                    values_by_status[status] += count
                    fields_by_status[status] += 1
            if total != row["numeric_observations"]:
                raise ValueError(f"Numeric observations differ for {row['path']}")
    actual = {
        "numeric_observations": numeric_values,
        "observed_field_records": observed_fields,
        "historical_paths_with_observations": len(aliases),
        "field_observer_records": sum(fields_by_status.values()),
        "observation_status": dict(fields_by_status),
        "numeric_observations_by_status": dict(values_by_status),
    }
    expected = {k: summary[k] for k in actual if k != "numeric_observations"}
    expected["numeric_observations"] = summary["extraction"]["numeric_observations"]
    if actual != expected:
        raise ValueError(f"Field census differs from summary: {actual}")
    if sum(summary["field_screen"]["numeric_observations"].values()) != numeric_values:
        raise ValueError("Screened and extracted numeric denominators differ")
    actual["markdown"] = verify_markdown()
    actual["source_defined_fields"] = verify_source_defined_fields()
    actual["child_output_records"] = verify_child_outputs()
    return actual



def verify_source_defined_fields():
    expected = load("unit-review-summary.json")
    totals = Counter()
    values = Counter()
    unique = {}
    release_extents = []
    inventory_references = 0
    with gzip.open(HERE / "unit-review.jsonl.gz", "rt") as stream:
        for line in stream:
            row = json.loads(line)
            totals[row["channel"]] += 1
            values[row["channel"]] += row["observations"]
            key = (row["blob"], row.get("member", ""), row["field"])
            unique[key] = row["observations"]
            if "program_footprint" in row:
                release_extents.append({"source": row["source"], "field": row["field"], **row["program_footprint"]})
            if "referenced_program_footprint" in row:
                inventory_references += 1
    for channel, counts in expected["channels"].items():
        if (totals[channel], values[channel]) != (counts["selections"], counts["observations"]):
            raise ValueError(f"Source-defined field totals differ for {channel}")
    if (len(unique), sum(unique.values())) != (
            expected["unique_original_field_selections"], expected["unique_original_numeric_values"]):
        raise ValueError("Overlapping source-field surveys do not reconcile")
    releases = expected["combined_release_footprints"]
    residuals = [r for r in release_extents if r["observed_file_bytes"] != r["original_file_bytes"]]
    if (len(release_extents), len(release_extents) - len(residuals), inventory_references, residuals) != (
            releases["independently_measured_fields"], releases["extents_equal_after_controls"],
            releases["inventory_occurrences"], releases["residual_file_extents"]):
        raise ValueError("Cumulative release file extents do not reconcile")
    receipt = load("table-decoder-receipt.json")
    delta = sum(row["difference"] for row in receipt["changed_original_tables"])
    if receipt["original_numeric_values_before_corrections"] + delta != receipt["original_numeric_values"]:
        raise ValueError("Source-specific table corrections do not reconcile")
    if receipt["original_numeric_values"] != load("summary.json")["extraction"]["numeric_observations"]:
        raise ValueError("Source-specific table corrections differ from the primary census")
    return {name: counts["selections"] for name, counts in expected["channels"].items()}


def verify_child_outputs():
    observed = load("supplementary-receipts.json")["native_child_outputs"]
    with gzip.open(HERE / "transcript-sources.json.gz", "rt") as stream:
        sources = json.load(stream)
    def key(row):
        return row["git_blob"], row.get("member", ""), row["source"], row["form"]
    if {key(row) for row in sources} != {key(row) for row in observed["records"]}:
        raise ValueError("Native output records differ from the selected original sources")
    classifications = Counter()
    for row in observed["records"]:
        classifications.update(row["classification"])
        if sum(row["classification"].values()) != row["records"]:
            raise ValueError(f"Output classes do not reconcile for {row['source']}")
    if dict(classifications) != observed["classification"] or sum(classifications.values()) != observed["numeric_output_records"]:
        raise ValueError("Native output classes differ from their survey")
    return sum(classifications.values())


def verify_markdown():
    summary = load("markdown-summary.json")
    crosswalk = load("markdown-receivers.json")
    locator = lambda r: (r["path"], r["git_blob"], r["line"])
    with gzip.open(HERE / "markdown-tables.jsonl.gz", "rt") as stream:
        tables = {locator(r): r["signal"] for r in map(json.loads, stream)}
    with gzip.open(HERE / "markdown-references.jsonl.gz", "rt") as stream:
        references = {locator(r): r for r in map(json.loads, stream)}
    if len(tables) != summary["distinct_numeric_tables_per_path"] or tables.keys() != references.keys():
        raise ValueError("The Markdown table inventory and reference locators differ")
    if Counter(tables.values()) != summary["signals"]:
        raise ValueError("The original Markdown table signals differ from their inventory")
    links = crosswalk["source_links"]
    for where, field in (("section", "data_in_section"), ("document", "data_in_document")):
        matching = [key for key, ref in references.items() if ref.get(field)]
        labelled = sum(tables[key] != "unlabelled numeric" for key in matching)
        if (len(matching), labelled) != (links["same_" + where], links["labelled_same_" + where]):
            raise ValueError(("original Markdown receipt references", where))
    sys.path.insert(0, str(ROOT))
    from benchmarks.coverage import records
    registered = {r["id"] for r in records()}
    for group in crosswalk["focus"]:
        if any(locator(r) not in tables for r in group["table_locations"]):
            raise ValueError((group["family"], "unknown original Markdown location"))
        if group["status"] == "qualified original observer" and (not group["studies"] or set(group["studies"]) - registered):
            raise ValueError((group["family"], "missing qualified study"))
    return {"numeric_tables": len(tables), "table_paths": len({key[0] for key in tables}),
            "measurement_candidates": sum(v != "unlabelled numeric" for v in tables.values()),
            "receipt_links": {k: v for k, v in links.items() if isinstance(v, int)},
            "focused_groups": dict(Counter(r["status"] for r in crosswalk["focus"]))}


def rescan(destination, public_only):
    """Rebuild the frozen source census from original Git data, independent of the suite."""
    sys.path.insert(0, str(HERE))
    import source_fields
    cutoff = load("heads.json")
    tips = [cutoff["public_tip"]] if public_only else cutoff["tips"]
    destination.mkdir(parents=True, exist_ok=True)
    (destination / "fields").mkdir(exist_ok=True)
    git = ["git", "--no-lazy-fetch", "-C", str(ROOT)]
    with (destination / "history-public-ids.txt").open("w") as stream:
        subprocess.run([*git, "rev-list", cutoff["public_tip"]], stdout=stream, check=True)
    with (destination / "history-raw-all.txt").open("w") as stream:
        subprocess.run(
            [*git, "log", "--stdin", "--root", "--no-renames",
             "--diff-merges=first-parent", "--no-abbrev", "--raw", "--format=@@%H"],
            input="\n".join(tips) + "\n", text=True, stdout=stream, check=True,
        )
    source_fields.scan(ROOT, destination)
    result = json.loads((destination / "fields/extraction.json").read_text())
    if not public_only and result != load("summary.json")["extraction"]:
        raise ValueError("The rescan differs from the frozen source census")
    if not public_only:
        import supplement
        if supplement.collect(ROOT) != load("supplementary-receipts.json"):
            raise ValueError("Native footprint or CABAC syntax transcripts differ from the retained records")
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rescan", type=Path, metavar="DIRECTORY",
                        help="read original Git objects and write the extracted numeric fields")
    parser.add_argument("--public-only", action="store_true",
                        help="rescan only the original canonical GitHub main ancestry")
    args = parser.parse_args()
    if args.public_only and args.rescan is None:
        parser.error("--public-only requires --rescan")
    report = rescan(args.rescan, args.public_only) if args.rescan else verify()
    print(json.dumps(report, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
