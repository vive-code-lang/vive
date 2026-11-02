"""Measure the original FFmpeg and DefraDB caller-local placement objects and programs."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import argparse
import csv
import json
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from prepare import FIXTURES, INPUTS, ROOT, headers, sdk

CONTEXT_ROOT = "vv_local_16_vive_jls_regular_p_0"


def table(name):
    with (FIXTURES / (name + ".tsv")).open() as stream:
        return list(csv.DictReader(stream, delimiter="\t"))


def object_path(row):
    pkg, unit, cc, opt, arm = (row[k] for k in ("package", "unit", "compiler", "optimization", "placement"))
    if pkg == "contexts":
        return Path("final") / arm / (cc + opt) / (unit + ".o")
    if pkg == "db":
        return Path("held-out-final/db") / arm / (cc + opt + ".o")
    return Path("held-out-final") / pkg / arm / (cc + opt + "-" + Path(unit).name + ".o")


def text_size(path):
    sections = subprocess.check_output(["size", "-A", "-d", path], text=True)
    return sum(int(p[1]) for line in sections.splitlines() if len(p := line.split()) == 3 and p[0].startswith(".text"))


def text_sections(path):
    sections = {}
    listing = subprocess.check_output(["readelf", "-WS", path], text=True)
    with path.open("rb") as elf:
        for line in listing.splitlines():
            fields = line.partition("] ")[2].split()
            if fields and fields[0].startswith(".text"):
                elf.seek(int(fields[3], 16))
                sections[fields[0]] = elf.read(int(fields[4], 16))
    return sections


def root_size(path):
    syms = subprocess.check_output(["nm", "-S", "--radix=d", "--defined-only", path], text=True)
    return sum(int(p[1]) for line in syms.splitlines() if len(p := line.split()) == 4 and p[3] == CONTEXT_ROOT)


def issue_object(row, work, cache, archive):
    pkg, unit, cc, opt, arm = (row[k] for k in ("package", "unit", "compiler", "optimization", "placement"))
    link = headers(cache, pkg, arm)
    obj = work / object_path(row)
    obj.parent.mkdir(parents=True, exist_ok=True)
    build = work
    if pkg == "db":
        # A quoted include must resolve to this treatment's checked.h.
        source = obj.with_suffix(".c")
        shutil.copyfile(FIXTURES / "db/db_host.c", source)
    elif unit.startswith("sites"):
        source = FIXTURES / "sites" / (unit + ".c")
    else:
        build = sdk(cache, pkg, "default", archive)
        source = "src/" + ("libavcodec/" if pkg == "contexts" else "") + unit + ".c"
    values = {"object": obj, "dep": obj.with_suffix(".d"), "link": link, "runtime": link,
              "source": source, "upstream": build / "src"}
    key = "/".join((pkg, unit, cc, opt))
    command = [value.format(**values) for value in INPUTS["compiler_arguments"][key]]
    if pkg == "db":
        command.extend(["-MMD", "-MF", obj.with_suffix(".d")])
    subprocess.run(command, cwd=build, check=True)
    if pkg == "db":
        if str(link / "checked.h") not in obj.with_suffix(".d").read_text():
            raise ValueError(("compiler did not read its selected policy header", obj))
        exe = obj.with_suffix(".exe")
        args = [cc, opt, "-I", link, "-DTEST_POLICIES", source, "-o", exe]
        subprocess.run(args, cwd=work, check=True)
        if subprocess.check_output([exe], text=True).strip() != "1512":
            raise ValueError("borrowed-policy result or untouched refused output")
    elif not unit.startswith("sites"):
        dep = obj.with_suffix(".d").read_text()
        if str(link) not in dep or "checked.h" not in dep:
            raise ValueError(("compiler did not read its selected checked header", obj))
        imports = subprocess.check_output(["nm", "-u", obj], text=True)
        if any("vive_jls_" in line or "vive_jfif_" in line for line in imports.splitlines()):
            raise ValueError(("expected caller-local checked entries", obj))
    return obj


def object_observations(args, work):
    rows = table("objects")
    if not args.all:
        rows = [r for r in rows if r["unit"] in ("sites4", "borrowed-host")
                and r["compiler"] == "clang-18" and r["optimization"] == "-O3"]
    def observe(row):
        obj = args.retained / object_path(row) if args.retained else issue_object(
            row, work, args.cache, args.ffmpeg_archive)
        sections = text_sections(obj)
        return {"sections": sections, **{k: row[k] for k in ("package", "unit", "compiler", "optimization", "placement")},
                "original_text_bytes": int(row["text_bytes"]), "text_bytes": sum(map(len, sections.values())),
                "original_context_root_bytes": int(row["context_root_bytes"]), "context_root_bytes": root_size(obj),
                "original_same_text_as_default": int(row["same_text_bytes_as_default"])}
    with ThreadPoolExecutor(args.jobs) as pool:
        measured = list(pool.map(observe, rows))
    group = lambda r: (r["package"], r["unit"], r["compiler"], r["optimization"])
    default = {group(r): r["sections"] for r in measured if r["placement"] == "default"}
    for r in measured:
        r["same_text_as_default"] = int(r.pop("sections") == default[group(r)])
    return {"scope": "objects", "retained_programs": bool(args.retained), "rows": len(measured),
            "text_matches": sum(r["text_bytes"] == r["original_text_bytes"] for r in measured),
            "context_root_matches": sum(r["context_root_bytes"] == r["original_context_root_bytes"] for r in measured),
            "nonzero_context_roots": sum(r["context_root_bytes"] > 0 for r in measured),
            "equivalence_matches": sum(r["same_text_as_default"] == r["original_same_text_as_default"] for r in measured),
            "observations": measured}


def media_outputs(directory, work, label, pixels):
    ffmpeg = directory / "ffmpeg"
    encoded = subprocess.check_output([ffmpeg, "-nostdin", "-v", "error", "-f", "rawvideo", "-pixel_format", "gray",
                 "-video_size", "32x19", "-i", "pipe:0", "-frames:v", "1", "-c:v", "jpegls",
                 "-f", "image2pipe", "pipe:1"], input=pixels)
    frame = work / (label + ".jls")
    frame.write_bytes(encoded)
    decoded = subprocess.check_output([ffmpeg, "-nostdin", "-v", "error", "-i", frame,
                                       "-frames:v", "1", "-pix_fmt", "gray", "-f", "rawvideo", "pipe:1"])
    info = json.loads(subprocess.check_output([directory / "ffprobe", "-v", "error", "-show_entries",
                "stream=codec_name,width,height,pix_fmt", "-of", "json", frame], text=True))["streams"]
    if decoded != pixels or info != [{"codec_name": "jpegls", "width": 32, "height": 19, "pix_fmt": "gray"}]:
        raise ValueError((label, len(decoded), info))
    return encoded


def programs(args, work):
    builds = {role: sdk(args.cache, "stock" if role == "stock" else "contexts",
                        "default" if role == "stock" else role, args.ffmpeg_archive, True, args.jobs)
              for role in ("stock", "default", "root")}
    pixels = bytes((i * 39 + (i // 32) * 13) % 256 for i in range(32 * 19))
    outputs = [media_outputs(path, work, role, pixels) for role, path in builds.items()]
    if outputs[1:] != [outputs[0], outputs[0]]:
        raise ValueError("different complete JPEG-LS output")
    measured = []
    for row in table("linked"):
        for role in ("default", "root"):
            program = builds[role] / row["program"]
            measured.append({"program": row["program"], "role": role, "file_bytes": program.stat().st_size,
                             "text_bytes": text_size(program), "original_file_bytes": int(row[role + "_file_bytes"]),
                             "original_text_bytes": int(row[role + "_text_bytes"])})
    return {"scope": "programs", "rows": len(measured), "output_bytes": len(outputs[0]), "decoded_pixels": len(pixels),
            "file_matches": sum(r["file_bytes"] == r["original_file_bytes"] for r in measured),
            "text_matches": sum(r["text_bytes"] == r["original_text_bytes"] for r in measured),
            "observations": measured}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("scope", choices=("objects", "programs"))
    parser.add_argument("--all", action="store_true", help="compile all 144 original object roles")
    parser.add_argument("--retained", type=Path, help="reopen the original two object directories")
    parser.add_argument("--cache", type=Path, default=ROOT / ".research-cache/benchmarks/export-placement")
    parser.add_argument("--ffmpeg-archive", type=Path, help="the original FFmpeg Git source archive")
    parser.add_argument("--out", type=Path, help="retain native products and a structured result")
    parser.add_argument("--jobs", type=int, default=4)
    args = parser.parse_args()
    args.cache = args.cache.resolve()
    with tempfile.TemporaryDirectory(prefix="vive-export-placement-") as temporary:
        work = args.out.resolve() if args.out else Path(temporary)
        work.mkdir(parents=True, exist_ok=True)
        report = object_observations(args, work) if args.scope == "objects" else programs(args, work)
        if args.out:
            (work / "report.json").write_text(json.dumps(report, indent=2) + "\n")
        print(json.dumps(report))


if __name__ == "__main__":
    main()
