"""Relink the registered JFIF filter after a single edit and inspect the public packet and remux."""
import argparse
import json
from pathlib import Path
import subprocess

import build
from bsf.annexb_build import library, SAN
from bsf.annexb_controls import edit, registration, relink, source_tree
from bsf.mjpegadump.check import client, observe, packets
from bsf.mjpeg2jpeg.check import check_header

HERE = Path(__file__).resolve().parent
FILES = ("wire.vive", "filter.vive", "jfif_vive.h", "mjpeg2jpeg_adapter.h")
CHANGES = (
    ("app0-length", "add begin length 4", "add begin length 5"),
    ("jfif-version", "0x4946000101000000", "0x4946000102000000"),
    ("chroma-ac-id", "ac_c ac_c_codes 17 ?", "ac_c ac_c_codes 16 ?"),
)


def packet_from(trace):
    row, = (r for r in trace.splitlines() if r.startswith(b"P\t"))
    return bytes.fromhex(row.split(b"\t")[-1].decode())


def remux(binary, film):
    return subprocess.check_output([binary, "-nostdin", "-v", "error", "-i", film,
                                    "-map", "0:v:0", "-c:v", "copy", "-bsf:v", "mjpeg2jpeg",
                                    "-f", "mjpeg", "pipe:1"], stderr=subprocess.DEVNULL)


def changed(a, b):
    assert a != b
    at = next((i for i,(x,y) in enumerate(zip(a,b)) if x != y), min(len(a),len(b)))
    return dict(bytes=[len(a),len(b)], first_change=at)


def grade(product, core, film, work, cc, sanitize, local):
    native = core / ".lake/build/bin/nativeC"
    work.mkdir(parents=True)
    baseline = work / "client"
    client(product, baseline, sanitize, filter_name="mjpeg2jpeg")
    packet, = packets(product / "ffprobe", film, 1)
    assert packet[:4] == bytes.fromhex("ffd8ffe0")
    ops = ["S:" + packet.hex(), "H"]
    reference = packet_from(observe(baseline,ops,work/"input")[0])
    check_header(packet, reference)
    movie = remux(product / "ffmpeg", film)
    results = {}
    for name, old, new in CHANGES:
        stage = work / name
        source = source_tree(stage, HERE, FILES)
        edit(source / "wire.vive", old, new)
        include = stage / "link"
        provider = library(source, include, core, native, cc, SAN if sanitize else (), local,
                           build.GROUPS, "jfif_vive.h", "VIVE_JFIF_LOCAL")
        obj = stage / "registered.o" if local else None
        if obj:
            registration(product, include, obj, unit="mjpeg2jpeg")
        exe = stage / "client"
        client(product, exe, sanitize, provider, obj, filter_name="mjpeg2jpeg")
        pkt = packet_from(observe(exe,ops,stage/"input")[0])
        ffmpeg = stage / "ffmpeg"
        relink(product, None, provider, ffmpeg, obj, provider="mjpeg2jpeg")
        actual = remux(ffmpeg, film)
        (stage/"changed.mjpg").write_bytes(actual)
        results[name] = dict(source=[old,new], public=changed(reference,pkt), remux=changed(movie,actual))
    source = source_tree(work/"missing-drop", HERE, FILES) / "filter.vive"
    edit(source, "failed: call discard output -> release release", "failed: jump release")
    rejected = subprocess.run([native, "export", source, "jfif_filter", "vive_jfif_filter",
                               "--trust-foreign-module", source], capture_output=True, text=True)
    assert rejected.returncode == 1 and "different ownership states for 'output' at join" in rejected.stderr
    results["missing_drop"] = dict(exit=rejected.returncode, diagnostic=rejected.stderr.strip())
    return results


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("build","core","original","work","report"):
        p.add_argument("--"+name, required=True, type=Path)
    p.add_argument("--cc", required=True)
    p.add_argument("--sanitize", action="store_true")
    p.add_argument("--local-exports", action="store_true")
    a = p.parse_args()
    result = grade(a.build.resolve(), a.core.resolve(), a.original.resolve(), a.work.resolve(),
                   a.cc, a.sanitize, a.local_exports)
    a.report.write_text(json.dumps(result,indent=2)+"\n")
    print(json.dumps(result))
