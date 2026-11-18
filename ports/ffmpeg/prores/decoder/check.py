"""Compare classic ProRes packet histories, retained frames and CLI pixels to stock FFmpeg."""
import argparse
import os
from pathlib import Path
import struct
import subprocess
import sys

PORT = Path(__file__).resolve().parents[2]
STUDY = PORT.parents[1] / "benchmarks/studies/ffmpeg/reservation_products/video/prores-family"
sys.path.insert(0, str(PORT))
from upstream.avclient import client_link


def build_client(build, output):
    args = client_link(build)
    args[args.index("-o") + 1] = output
    compile_flags = ["-I.", "-Isrc", "-Davcodec_default_get_buffer2=prores_test_buffer"]
    if sys.platform == "darwin":
        # Darwin's linker has no --wrap. get_buffer2 refusals still run on this platform.
        compile_flags += ["-D__real_av_calloc=av_calloc",
                          "-D__real_ff_hwaccel_frame_priv_alloc=ff_hwaccel_frame_priv_alloc"]
    else:
        args += ["-Wl,--wrap=av_calloc", "-Wl,--wrap=ff_hwaccel_frame_priv_alloc"]
    frame = Path(__file__).with_name("check_frame.c").resolve()
    subprocess.run([args[0], *compile_flags, STUDY / "registered.c", frame, *args[1:]], cwd=build, check=True)


def recovery_tape(original, output):
    data = original.read_bytes()
    tag, _, size, _ = struct.unpack_from("<IIII", data)
    first = data[16:16 + size]
    picture = 8 + int.from_bytes(first[8:10], "big")
    packets = [] if sys.platform == "darwin" else [(16, first), (32, first)]
    packets += [(0, first), (2, first), (8, first)]
    # Each refusal is followed by a valid packet in the same decoder context.
    for offset, replacement in ((4, b"xxxx"), (8, b"\xff\xff"), (10, b"\x00\x02"),
                                (25, b"\x03"), (picture, b"\x08"), (picture + 7, b"\x40")):
        broken = first[:offset] + replacement + first[offset + len(replacement):]
        packets.extend(((0, broken), (0, first)))
    packets += [(1, first), (4, first)]
    with output.open("wb") as stream:
        stream.write(struct.pack("<II", tag, len(packets)))
        for flags, packet in packets:
            stream.write(struct.pack("<II", len(packet), flags))
            stream.write(packet)


def compare_histories(stock, vive, work):
    fixtures = STUDY / "fixtures"
    tapes = sorted(fixtures.glob("*.bin"))
    recovery = work / "recovery.bin"
    recovery_tape(fixtures / "ap4h.bin", recovery)
    observations = 0
    for tape in [*tapes, recovery]:
        for direct in (0, 1):
            pixels = work / "frames.raw"
            def observe(client, layout):
                trace = subprocess.check_output([client, tape, str(direct), pixels],
                                                env=os.environ | {"VIVE_PRORES_TEST_LAYOUT": str(layout)})
                return trace, pixels.read_bytes()
            expected = observe(stock, 0)
            for layout in range(4):
                if observe(vive, layout) != expected:
                    raise ValueError(f"{tape.name} differs for direct={direct}, layout={layout}")
                observations += 1
    return observations


def compare_media(stock, vive, fixtures):
    size = 0
    for path in sorted(fixtures.glob("*.mov")):
        for opts in ((), ("-skip_alpha", "1")):
            args = ["-v", "error", "-threads:v", "1", *opts, "-i", path, "-map", "0:v:0",
                    "-threads:v", "1", "-c:v", "rawvideo", "-f", "rawvideo", "pipe:1"]
            left, right = (subprocess.check_output([arm / "ffmpeg", *args]) for arm in (stock, vive))
            if not left or left != right:
                raise ValueError(f"{path.name} differs with {opts}")
            size += len(left)
    return size


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for option in ("stock", "vive", "work"):
        parser.add_argument("--" + option, required=True, type=Path)
    args = parser.parse_args()
    stock, vive, work = (p.resolve() for p in (args.stock, args.vive, args.work))
    work.mkdir(parents=True, exist_ok=True)
    clients = (work / "stock", work / "vive")
    for build, client in zip((stock, vive), clients):
        build_client(build, client)
    histories = compare_histories(*clients, work)
    size = compare_media(stock, vive, STUDY / "fixtures")
    print(f"Matched {histories} registered packet histories and {size} decoded CLI bytes.")
