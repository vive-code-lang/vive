"""Find the native cases and bounded studies behind a historical measurement."""
import json
from fnmatch import fnmatchcase
import re

from .catalog import MODULE
from .suite import entries


HISTORICAL_REVISION = "ffe98f2425b0adddb0297842b127ad5673c5f71c"


GROUPS = {
    "stdlib": {
        "stdlib-*", "vectors", "vector-*", "ordered", "btree-*", "hash", "hash-policy-*",
        "queues", "slices", "primitives", "read-span", "utf16-octets", "shared-iteration",
    },
    "ffmpeg": {
        "ffmpeg-*", "formats", "video", "audio", "audio-dispatch", "swscale", "avutil",
        "webp-history", "core-scoped-audio",
    },
    "core": {"core-*", "optimizer", "runtime", "runtime-*"},
    "surface": {"surface", "surface-*"},
    "defradb": {"defradb", "defradb-*"},
}
ALIASES = {"compiler": ("core", "surface", "research"), "ports": ("ffmpeg", "defradb")}


def records(areas=()):
    selected = {name for area in areas for name in ALIASES.get(area, (area,))}
    patterns = {pattern for name in selected for pattern in GROUPS.get(name, (name,))}
    components = selected.intersection(GROUPS)
    result = []
    for file in sorted((MODULE / "coverage").glob("*.json")):
        whole_family = not areas or any(fnmatchcase(file.stem, pattern) for pattern in patterns)
        if not whole_family and not components:
            continue
        for row in json.loads(file.read_text()):
            if not whole_family and components.isdisjoint(row.get("components", ())):
                continue
            slug = re.sub(r"[^a-z0-9]+", "-", row["title"].lower()).strip("-")
            result.append({"cases": [], **row, "area": file.stem, "id": row.get("id", f"{file.stem}-{slug}")})
    if areas and not result:
        raise ValueError("no historical studies in " + ", ".join(areas))
    return result


def in_areas(catalog, areas):
    if not areas:
        return catalog
    names = {name for row in records(areas) for name in row["cases"]}
    return {name: case for name, case in catalog.items() if name in names}


def linked_studies(row):
    return ([row["id"]] if row.get("replay") else []) + row.get("studies", [])


def lookup(rows, query, without_executable):
    if query:
        pattern = "*" + query.lower() + "*"
        rows = [row for row in rows if any(fnmatchcase(value.lower(), pattern) for value in
                [row["id"], row["title"], row["source"], *row["cases"], *row.get("workloads", ()), *linked_studies(row)])]
    if without_executable:
        rows = [row for row in rows if not row["cases"] and not linked_studies(row)]
    return rows


def describe(rows, details):
    if details:
        maintained = {study["id"] for study in entries("study", ())}
        for row in rows:
            print(f'{row["id"]}  {row["title"]}\n  {row["scope"]}\n  Source: {row["source"]}')
            print("  Metrics: " + ", ".join(row["metrics"]))
            requirements = row.get("requires")
            if requirements:
                print("  Requires: " + (requirements if isinstance(requirements, str) else ", ".join(requirements)))
            if row["cases"]:
                print("  Native cases: " + ", ".join(row["cases"]))
            if row.get("workloads"):
                print("  Study workloads: " + ", ".join(row["workloads"]))
            for name in linked_studies(row):
                if name in maintained:
                    print(f"  Maintained study: ./benchmarks/bench study {name}")
                else:
                    print(f"  Historical study: {name} at {HISTORICAL_REVISION}")
        return
    print("area\thistorical records\tnative cases\tbounded studies\twithout executable")
    for area in sorted({row["area"] for row in rows}):
        group = [row for row in rows if row["area"] == area]
        names = {name for row in group for name in row["cases"]}
        studies = {name for row in group for name in linked_studies(row)}
        remaining = sum(not row["cases"] and not linked_studies(row) for row in group)
        print(f'{area}\t{len(group)}\t{len(names)}\t{len(studies)}\t{remaining}')
