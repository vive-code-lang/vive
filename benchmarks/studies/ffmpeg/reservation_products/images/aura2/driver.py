"""Compare two complete Aura 2 images inside AVCodec and through FFmpeg's AVI reader."""
import json
from pathlib import Path
import shutil
import subprocess

from model import Job
from reservation_products.images.registration import build as build_registrations, sample, tool
from .pixels import pixels


FILM = "auravision/salma-hayek-in-ugly-betty-partial-avi"


def film_packets(ffprobe, film):
    catalog = json.loads(subprocess.check_output([
        ffprobe, "-v", "error", "-threads", "1", "-select_streams", "v:0",
        "-show_streams", "-show_packets", "-show_data", "-show_entries",
        "stream=codec_name,width,height,pix_fmt:packet=size,data", "-of", "json", film]))
    stream, = catalog["streams"]
    assert (stream["codec_name"], stream["width"], stream["height"], stream["pix_fmt"]) == (
        "aura2", 320, 180, "yuv422p")
    packets = [b"".join(bytes.fromhex(line.split(":", 1)[1][1:40]) for line in row["data"].splitlines()
                        if line) for row in catalog["packets"]]
    assert len(packets) == 2
    return packets


def inputs(study, args, stock, dest):
    reference = dest / "reference.yuv422p"
    if reference.is_file():
        return
    dest.mkdir(parents=True, exist_ok=True)
    film = dest / "aura2.avi"
    shutil.copyfile(sample(study, args, FILM), film)
    packets = film_packets(stock / "ffprobe", film)
    reference.write_bytes(b"".join(pixels(packet, 320, 180) for packet in packets))
    assert reference.read_bytes() == subprocess.check_output(program(stock / "ffmpeg", film))


def build(study, args):
    build_registrations(study, args, {"external": ("codec", False), "local": ("codec", True)},
          ["libavcodec/aura"], study.directory / "resident.c", inputs=inputs)
    from .controls import build_controls
    build_controls(study, args)


def program(executable, source):
    return [executable, "-nostdin", "-threads", "1", "-v", "error", "-f", "avi", "-i", source,
            "-map", "0:v:0", "-an", "-fps_mode", "passthrough", "-threads", "1", "-c:v", "rawvideo",
            "-pix_fmt", "yuv422p", "-f", "rawvideo", "pipe:1"]


def clock(path):
    row = json.loads(path.read_text())
    return {"operation_ns": row["elapsed_ns"], "packets": row["packets"], "frames": row["frames"],
            "bytes_per_film": row["bytes"], "repeats": row["repeat"]}


def jobs(study, products, work):
    output = study.output(products.cache)
    film, reference = output / "inputs/aura2.avi", output / "inputs/reference.yuv422p"
    results = []
    for origin, selected in (("git", "local"), ("official", "external")):
        arms = ("stock", selected)
        for mode in ("resident", "file", "pipe"):
            name = origin + "-" + mode
            if products.requested_jobs and name not in products.requested_jobs:
                continue
            full = {arm: program(tool(study, products, origin, arm, "ffmpeg"), "pipe:0" if mode == "pipe" else film)
                    for arm in arms}
            if mode == "resident":
                repeat = 16
                commands = {arm: [tool(study, products, origin, arm, "resident"), film, reference, repeat, "clock"]
                            for arm in arms}
                results.append(Job(name, commands, Path.read_bytes, 2 * repeat, "decoded packet",
                                   inner_timer=clock, qualification=full))
            else:
                results.append(Job(name, full, Path.read_bytes, 1, "two-frame movie",
                                   discard_timed_stdout=True,
                                   stdin_files={arm: film for arm in arms} if mode == "pipe" else None))
    return results
