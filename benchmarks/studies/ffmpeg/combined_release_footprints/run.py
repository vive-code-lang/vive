"""Measure the stripped Linux release executables and regrade their original inventory."""
import argparse
import gzip
import json
import os
from pathlib import Path
import platform
import re
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent
TOOLS = {"ffmpeg", "ffprobe", "ffplay"}
DEFAULTS = {
    "registries": ("0dd68e59", "checked", "original", "stock"),
    "corrections": ("0dd68e59", "checked", "muxers", "stock"),
    "applications": ("0dd68e59", "application", "original", "vive"),
}


def original():
    return json.loads(gzip.decompress((HERE / "original.json.gz").read_bytes()))


def image_key(row):
    return "/".join(row[name] for name in ("release", "profile", "treatment", "arm", "program"))


def family(row):
    report = Path(row["report"]).stem
    return {"registry": "registries", "applications": "applications"}.get(report, "corrections")


def selection(data, args):
    rows = [row for row in data["sizes"] if args.family == "all" or family(row) == args.family]
    fields = ("release", "profile", "treatment", "arm")
    filters = {name: getattr(args, name) for name in fields}
    if not args.all and not args.history and not any(filters.values()):
        filters = dict(zip(fields, DEFAULTS[args.family if args.family != "all" else "registries"]))
    for name, value in filters.items():
        if value:
            rows = [row for row in rows if row[name] == value]
    if args.program:
        rows = [row for row in rows if row["program"] in args.program]
    elif args.family == "applications" and not args.history and not args.all and not args.release:
        rows = [row for row in rows if row["program"] in {"native", "registered"}]
    if not rows:
        raise SystemExit("No release images match this selection. Use --history to inspect the original roles.")
    return rows


def sections(path):
    output = subprocess.check_output(["readelf", "-SW", str(path)], text=True)
    rows = re.findall(r"^\s*\[\s*\d+\]\s+(\S+)\s+\S+\s+[0-9a-fA-F]+\s+[0-9a-fA-F]+\s+([0-9a-fA-F]+)", output, re.M)
    return {name: int(size, 16) for name, size in rows if name in {".text", ".rodata", ".data", ".bss"}}


def observe(row, path, origin, args):
    with path.open("rb") as stream:
        header = stream.read(20)
    if header[:6] != b"\x7fELF\x02\x01" or int.from_bytes(header[18:20], "little") != 62:
        raise SystemExit(f"{path} is outside the original Linux x86-64 ELF profile")
    extent = path.stat().st_size
    result = {
        "image": image_key(row), "origin": origin,
        "original_bytes": row["bytes"], "file_bytes": extent, "difference_bytes": extent - row["bytes"],
    }
    if args.sections:
        result["section_bytes"] = sections(path)
    if args.verify_programs and row["program"] in TOOLS:
        output = subprocess.check_output([str(path), "-version"], stderr=subprocess.STDOUT, text=True)
        result["version"] = output.splitlines()[0]
        if not result["version"].startswith(row["program"] + " version "):
            raise SystemExit(f"Unexpected executable identity for {path}: {result['version']}")
    return result


def measure(rows, args):
    if args.sdk:
        groups = {(row["release"], row["profile"], row["treatment"], row["arm"]) for row in rows}
        if len(groups) != 1:
            raise SystemExit("A supplied SDK directory measures one release, profile, treatment and arm.")
        return [observe(row, args.sdk / row["program"], "supplied SDK", args) for row in rows]
    catalog_path = args.products or args.cache / "products.json"
    if not catalog_path.is_file():
        raise SystemExit(f"No prepared images at {catalog_path}. Build a release with prepare.py, pass --sdk, or use --history.")
    catalog = json.loads(catalog_path.read_text())["images"]
    missing = [image_key(row) for row in rows if image_key(row) not in catalog]
    if missing:
        raise SystemExit("Missing prepared images: " + ", ".join(missing))
    results = []
    for row in rows:
        item = catalog[image_key(row)]
        results.append(observe(row, catalog_path.parent / item["path"], item["origin"], args))
    return results


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("family", choices=("all", *DEFAULTS), nargs="?", default="all")
    parser.add_argument("--history", action="store_true", help="Recount retained reports and their source-specific inventory references.")
    parser.add_argument("--all", action="store_true", help="Measure every selected original image.")
    parser.add_argument("--release", help="Eight-character original Vive release, e.g. 0dd68e59.")
    parser.add_argument("--profile", choices=("checked", "builtin", "external", "application"))
    parser.add_argument("--treatment", help="original, minimum, amr, channelmap, muxers or showinfo")
    parser.add_argument("--arm", choices=("stock", "vive"))
    parser.add_argument("--program", action="append", help="Select one or more recorded program names.")
    parser.add_argument("--cache", type=Path, default=Path(os.environ.get("VIVE_FFMPEG_RELEASE_CACHE", Path(tempfile.gettempdir()) / "vive-ffmpeg-combined-releases")))
    parser.add_argument("--products", type=Path, help="Prepared image catalog from prepare.py.")
    parser.add_argument("--sdk", type=Path, help="Read the selected program filenames directly from this SDK.")
    parser.add_argument("--verify-programs", action="store_true", help="Run each selected upstream tool's version command on a compatible host.")
    parser.add_argument("--sections", action="store_true", help="Also read ELF section extents with readelf.")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    data = original()
    rows = selection(data, args)
    index = {image_key(row): row for row in rows}
    references = [row for row in data["inventory"] if row["target"] in index]
    for reference in references:
        if reference["bytes"] != index[reference["target"]]["bytes"]:
            raise ValueError(f"Inventory disagrees with its release field: {reference['field']}")
    result = {
        "observer": "retained release reports" if args.history else "physical ELF file extent",
        "upstream": data["upstream"], "release_fields": len(rows),
        "inventory_references": len(references), "referenced_release_fields": len({row["target"] for row in references}),
    }
    if args.history:
        result.update(sizes=rows, inventory=references)
    else:
        result.update(host=platform.platform(), images=measure(rows, args))
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(json.dumps(result, indent=2) + "\n")
    print(f"{result['observer']}: {len(rows)} image fields, {len(references)} inventory references to {result['referenced_release_fields']} release fields")
    if not args.history:
        for row in result["images"]:
            print(f"{row['image']}  {row['file_bytes']:,} bytes  {row['difference_bytes']:+,} from original")


if __name__ == "__main__":
    main()

