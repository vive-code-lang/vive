"""Find the native cases and bounded studies behind a historical measurement."""
import json
from pathlib import Path
import re
import subprocess
import sys

from .catalog import MODULE, ROOT


GROUPS = {
    "stdlib": {"vectors", "ordered", "hash", "queues", "slices", "text", "primitives", "read-span", "utf16-octets"},
    "ffmpeg": {"formats", "video", "audio", "swscale", "avutil", "ffmpeg-products", "webp", "ffmpeg-authoring"},
    "core": {"optimizer", "runtime", "research"},
}
GROUPS["ports"] = GROUPS["ffmpeg"] | {"defradb"}


def records(areas=()):
    wanted = {family for area in areas for family in GROUPS.get(area, {area})}
    result = []
    for file in sorted((MODULE / "coverage").glob("*.json")):
        if wanted and file.stem not in wanted:
            continue
        for row in json.loads(file.read_text()):
            slug = re.sub(r"[^a-z0-9]+", "-", row["title"].lower()).strip("-")
            result.append({**row, "area": file.stem, "id": row.get("id", f"{file.stem}-{slug}")})
    if wanted and not result:
        raise ValueError("no historical studies in " + ", ".join(areas))
    return result


def in_areas(catalog, areas):
    if not areas:
        return catalog
    names = {name for row in records(areas) for name in row["cases"]}
    return {name: case for name, case in catalog.items() if name in names}


def describe(rows, details):
    if details:
        for row in rows:
            print(f'{row["id"]}  {row["title"]}\n  {row["scope"]}\n  Source: {row["source"]}')
            if row["cases"]:
                print("  Native cases: " + ", ".join(row["cases"]))
            if row.get("replay"):
                print(f'  Bounded study: ./benchmarks/bench study {row["id"]}')
        return
    print("area\thistorical records\tnative cases\tbounded studies")
    for area in sorted({row["area"] for row in rows}):
        group = [row for row in rows if row["area"] == area]
        names = {name for row in group for name in row["cases"]}
        print(f'{area}\t{len(group)}\t{len(names)}\t{sum(bool(row.get("replay")) for row in group)}')


def study(rows, name, extra):
    runnable = {row["id"]: row for row in rows if row.get("replay")}
    if not name:
        for key, row in runnable.items():
            print(f'{key}\t{", ".join(row["metrics"])}\t{row["title"]}')
        return
    if name not in runnable:
        raise ValueError(f"no bounded study named {name!r}. Run ./benchmarks/bench study to list them")
    command = runnable[name]["replay"]
    argv = list(command["argv"])
    if argv[0] == "python3":
        argv[0] = sys.executable
    result = subprocess.run([*argv, *extra], cwd=ROOT / Path(command["cwd"]))
    if result.returncode:
        raise SystemExit(result.returncode)
