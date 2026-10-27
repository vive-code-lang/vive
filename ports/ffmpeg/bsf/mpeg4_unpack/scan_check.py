"""Compare the checked scanner against the literal pinned FFmpeg scan_buffer implementation."""
import argparse
import json
from pathlib import Path
import struct
import subprocess

from check import HERE, original_packets
from bsf.annexb_build import SAN
from upstream.avclient import client_link


def grade(stock, core, native, files, work, sanitize):
    work.mkdir(parents=True, exist_ok=True)
    source = work / "scan.c"
    with source.open("w") as output:
        subprocess.run([native, "export", HERE / "wire.vive", "unpack_scan", "vive_unpack_scan"],
                       stdout=output, check=True)
    link = client_link(stock)
    exe = work / "scan-oracle"
    link[link.index("ffprobe_g")] = str(exe)
    subprocess.run([link[0], "-O3", *(SAN if sanitize else []), "-I.", "-Isrc", "-Isrc/libavcodec",
                    "-I", core / "runtime", "-I", HERE, HERE / "scan_oracle.c", source, *link[1:]],
                   cwd=stock, check=True)
    records = []
    corpus = work / "packets.bin"
    with corpus.open("wb") as output:
        for file in files:
            config, packets = original_packets(stock, file)
            for data in (config, *packets):
                output.write(struct.pack("=I", len(data)))
                output.write(data)
            records.append(dict(file=file.name, packets=len(packets), bytes=sum(map(len, packets)),
                                config=len(config)))
    report = dict(corpus=records, outcome=subprocess.check_output([exe, corpus], text=True).strip())
    (work / "summary.json").write_text(json.dumps(report, indent=2) + "\n")
    print(report["outcome"])


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "core", "native", "work"):
        p.add_argument("--" + name, type=Path, required=True)
    p.add_argument("--files", type=Path, nargs="+", required=True)
    p.add_argument("--sanitize", action="store_true")
    a = p.parse_args()
    grade(a.stock.resolve(), a.core.resolve(), a.native.resolve(), a.files, a.work.resolve(), a.sanitize)
