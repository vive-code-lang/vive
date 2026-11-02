"""Observe borrowed AVPacket padding and the source-specific Aura 2 table intervention."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2]))
from model import cache_path
from reservation_products import studies
from reservation_products.image_codecs import stock
from reservation_products.images.registration import library
from reservation_products.issued_sdk import link_client
from reservation_products.sdk import link_tool, registered_units
from reservation_products.images.aura2.driver import film_packets, program
from reservation_products.images.aura2.pixels import pixels


def build_controls(study, args):
    output = study.output(args.cache)
    source = study.source(args.sources, "codec")
    with tempfile.TemporaryDirectory(prefix="aura2-table-", dir=output) as temp:
        changed = Path(temp) / "source"
        shutil.copytree(source, changed)
        module = changed / "ports/ffmpeg/aura2/aura2.vive"
        code = module.read_text()
        assert code.count("packet[16,16]") == 1
        module.write_text(code.replace("packet[16,16]", "packet[17,16]"))
        for origin in args.arm or ("git", "official"):
            archive = args.archive if origin == "git" else args.tools.get("official-archive")
            upstream, sdk = stock(args.cache, origin, archive, args.cc, args.jobs, args.tools.get(origin + "-sdk"))
            role = "local" if origin == "git" else "external"
            for arm in ("stock", role):
                dest = output / origin / arm
                objects = [] if arm == "stock" else [
                    dest / "components/libavcodec/aura.o", output / "providers" / arm / "libvive_aura2.a"]
                link_client(sdk, upstream, HERE / "frame_client.c", dest / "frame-client", args.cc, objects)
            _, provider = library(study, args, "codec", "table17-" + role, role == "local", source=changed)
            dest = output / origin / "table17"
            dest.mkdir(exist_ok=True)
            objects = registered_units(sdk, upstream, dest, ["libavcodec/aura"],
                                       [source / "ports/ffmpeg/aura2/ffmpeg.patch"],
                                       ["-DCONFIG_LIBVIVE_AURA2=1", "-I" + str(provider.parent)])
            link_tool(sdk, "ffmpeg", dest / "ffmpeg", objects, [provider], dest / "build.log", symbols=True)


def observe(study, cache, directory, origins):
    output = study.output(cache)
    film, reference = output / "inputs/aura2.avi", output / "inputs/reference.yuv422p"
    # The original synthetic 8×2 packet makes the allocator's padding write observable.
    packet = bytes([83]*16 + [0,1,127,128,240,3,251,10,17,231,99,88,251,12,197,31] + [157]*16
                   + [0x3b,0x5d,0xaf,0x10,0xc7,0x4e,0x00,0xff,0x90,0x11,0xfe,0x65,0x24,0x83,0xcf,0x04])
    synthetic = directory / "valid.pkt"
    synthetic.write_bytes(packet)
    records = {}
    for origin in origins:
        selected = "local" if origin == "git" else "external"
        guards = {}
        for arm in ("stock", selected):
            for mode in ("shared", "borrowed-padding"):
                result = subprocess.run([output/origin/arm/"frame-client", "aura2", "8", "2",
                                         synthetic, mode, "direct"], capture_output=True, check=True)
                receipt = {k.decode():int(v) for k,v in re.findall(rb"(\w+)=(-?\d+)", result.stderr)}
                assert receipt["attached"] == receipt["released"]
                if arm == selected and mode == "borrowed-padding":
                    assert receipt["ret"] == -1094995529 and receipt["got"] == 0 and not result.stdout
                    assert not any(receipt[k] for k in ("packet", "padding", "changed"))
                else:
                    assert receipt["ret"] == len(packet) and result.stdout == pixels(packet, 8, 2)
                    if mode == "borrowed-padding":
                        assert receipt["packet"] == 0 and receipt["padding"] == 1
                guards[arm + "/" + mode] = receipt | {"active_output_bytes": len(result.stdout)}
                (directory / (origin+"-"+arm+"-"+mode+".stderr")).write_bytes(result.stderr)
        packets = film_packets(output/origin/"stock/ffprobe", film)
        predicted = b"".join(pixels(p, 320, 180, table_start=17) for p in packets)
        differences = [sum(x != y for x,y in zip(reference.read_bytes()[i:i+115200], predicted[i:i+115200]))
                       for i in (0, 115200)]
        assert differences == [113939,113928]
        for transport in ("file", "pipe"):
            command = program(output/origin/"table17/ffmpeg", film if transport == "file" else "pipe:0")
            observed = subprocess.check_output(command, input=film.read_bytes() if transport == "pipe" else None)
            assert observed == predicted
            (directory / (origin+"-table17-"+transport+".raw")).write_bytes(observed)
        records[origin] = {"ownership":guards,"changed_active_bytes_per_frame":differences,
                           "matched_inverse_bytes_per_transport":len(predicted)}
    return records


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cache", type=Path, default=os.environ.get("VIVE_FFMPEG_CACHE"))
    parser.add_argument("--full", action="store_true", help="replay both FFmpeg source distributions")
    parser.add_argument("--artifacts", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="aura2-control-") as temp:
        directory = args.artifacts or Path(temp)
        directory.mkdir(parents=True, exist_ok=True)
        rows = observe(studies()["aura2"], cache_path(args.cache), directory, ("git","official") if args.full else ("git",))
        print(json.dumps({"scope":"Unclocked direct AVCodec ownership and complete source-table interventions",
                          "origins":rows},indent=2))


if __name__ == "__main__":
    main()
