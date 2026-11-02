"""Exercise the registered BMP parser and codecs on the original four media forms."""
import json
from pathlib import Path
import shutil
import subprocess

from model import Job
from reservation_products.images.registration import build as build_registrations, sample, tool


MEDIA = {
    "numbers": (0, 0, "bgr24", ("parse",)),
    "rle4": (0, 0, "pal8", ("decode", "encode")),
    "rle8": (0, 0, "pal8", ("decode", "encode")),
    "small": (641, 361, "bgr24", ("parse", "decode", "encode")),
    "hd": (1920, 1080, "bgra", ("parse", "decode", "encode")),
}
R23 = ("stock", "external", "baseline")
R24 = ("stock", "baseline", "mapped", "padded")
# The stock R23 clocks put these resident groups near 4–6 ms per process.
RESIDENT_REPEATS = {
    "numbers": {"parse": 48},
    "rle4": {"decode": 512, "encode": 8192},
    "rle8": {"decode": 2048, "encode": 8192},
    "small": {"parse": 16, "decode": 192, "encode": 192},
    "hd": {"parse": 2, "decode": 8, "encode": 8},
}


def inputs(study, args, stock, dest):
    if (dest / "cases.json").is_file():
        return
    dest.mkdir(parents=True, exist_ok=True)
    records = {}
    for key, (width, height, fmt, roles) in MEDIA.items():
        bmp, raw = dest / (key + ".bmp"), dest / (key + ".raw")
        if key == "numbers":
            shutil.copyfile(sample(study, args, "bmp/numbers.bmp"), bmp)
        else:
            rle = key.startswith("rle")
            source = sample(study, args, "bmp/testcompress" + key[-1] + ".bmp" if rle else "png1/lena-rgb24.png")
            filters = [] if rle else ["-vf", f"scale={width}:{height}"]
            if rle:
                shutil.copyfile(source, bmp)
                size = subprocess.check_output([stock / "ffprobe", "-v", "error", "-show_entries",
                                                "stream=width,height", "-of", "csv=p=0", bmp], text=True)
                width, height = map(int, size.strip().split(","))
            subprocess.run([stock / "ffmpeg", "-nostdin", "-v", "error", "-threads", "1", "-filter_threads",
                            "1", "-i", source, *filters, "-frames:v", "1", "-threads", "1", "-pix_fmt",
                            fmt, "-f", "rawvideo", "-y", raw], check=True)
            if not rle:
                subprocess.run([stock / "ffmpeg", "-v", "error", "-threads", "1", "-f", "rawvideo",
                                "-pixel_format", fmt, "-video_size", f"{width}x{height}", "-i", raw,
                                "-frames:v", "1", "-threads", "1", "-c:v", "bmp", "-pix_fmt", fmt,
                                "-f", "image2pipe", "-y", bmp], check=True)
        repeats = {}
        for kind, path in (("bmp", bmp), ("raw", raw)):
            if path.is_file():
                payload = path.read_bytes()
                count = max(4, min(256, (8 << 20) // len(payload)))
                (dest / (key + "-stream." + kind)).write_bytes(payload * count)
                repeats[kind] = count
        records[key] = {"width": width, "height": height, "format": fmt, "roles": roles,
                        "repeats": repeats}
    (dest / "cases.json").write_text(json.dumps(records, indent=2) + "\n")


def build(study, args):
    roles = {"external": ("baseline", False), "baseline": ("baseline", True),
             "mapped": ("mapped", True), "padded": ("padded", True),
             "mapped-external": ("mapped", False), "padded-external": ("padded", False)}
    build_registrations(study, args, roles, ["libavcodec/bmp_parser", "libavcodec/bmpenc", "libavcodec/bmp"],
          study.directory / "resident.c", client_flags=("-O3",), inputs=inputs)


def program(executable, case, role, source):
    if role == "parse":
        return [executable, "-v", "error", "-f", "image2pipe", "-i", source,
                "-show_entries", "packet=size", "-of", "csv=p=0"]
    start = [executable, "-nostdin", "-v", "error", "-threads", "1", "-filter_threads", "1"]
    fmt = case["format"]
    if role == "decode":
        return [*start, "-f", "image2pipe", "-c:v", "bmp", "-i", source, "-threads", "1",
                "-pix_fmt", fmt, "-f", "rawvideo", "pipe:1"]
    return [*start, "-f", "rawvideo", "-pixel_format", fmt, "-video_size",
            f"{case['width']}x{case['height']}", "-i", source, "-threads", "1", "-c:v", "bmp",
            "-pix_fmt", fmt, "-f", "image2pipe", "pipe:1"]


def clock(path):
    cpu, wall, events, output = map(int, path.read_text().split())
    return {"operation_ns": wall, "resident_cpu_ns": cpu, "events": events, "output_counter": output}


def jobs(study, products, work):
    output = study.output(products.cache)
    cases = json.loads((output / "inputs/cases.json").read_text())
    results = []
    for origin in ("git", "official"):
        for release, arms in (("r23", R23), ("r24", R24)):
            for key, case in cases.items():
                for role in case["roles"]:
                    if release == "r24" and (role != "encode" or key not in ("rle4", "rle8", "small")):
                        continue
                    for mode in ("resident", "file", "pipe"):
                        name = "-".join((origin, release, key, role, mode))
                        if products.requested_jobs and name not in products.requested_jobs:
                            continue
                        kind = "raw" if role == "encode" else "bmp"
                        single = output / "inputs" / (key + "." + kind)
                        source = output / "inputs" / (key + "-stream." + kind)
                        frames = 4 if key == "numbers" else 1
                        units = frames * case["repeats"][kind]
                        unit = "parsed packet" if role == "parse" else "image"
                        cli = "ffprobe" if role == "parse" else "ffmpeg"
                        full = {arm: program(tool(study, products, origin, arm, cli), case, role,
                                             "pipe:0" if mode == "pipe" else source) for arm in arms}
                        if mode == "resident":
                            repeat = RESIDENT_REPEATS[key][role]
                            commands = {arm: [tool(study, products, origin, arm, "resident"), role, case["format"],
                                              case["width"], case["height"], source if role == "parse" else single, repeat]
                                        for arm in arms}
                            results.append(Job(name, commands, Path.read_bytes, repeat * (units if role == "parse" else 1), unit,
                                               inner_timer=clock, qualification=full))
                        else:
                            stdin = {arm: source for arm in arms} if mode == "pipe" else None
                            results.append(Job(name, full, Path.read_bytes, units, unit,
                                               discard_timed_stdout=True, stdin_files=stdin))
    return results
