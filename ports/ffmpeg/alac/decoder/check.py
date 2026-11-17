"""Compare the actual Apple Lossless decoder registration with pinned FFmpeg."""
import argparse
import json
import os
from pathlib import Path
import shlex
import shutil
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PORT = HERE.parents[1]
CORE = PORT.parents[1] / "core"
sys.path.insert(0, str(PORT))
from upstream.avclient import client_link
from upstream.packages.alac_decode import library
from alac.decoder.fixtures import compressed, cookie, extract, raw


def clients(stock, work, native):
    """Redirect only ALAC's two allocator calls in both registered objects."""
    src = (stock / "src").resolve()
    rel = Path("libavcodec/alac.c")
    overlay = work / rel
    overlay.parent.mkdir()
    shutil.copyfile(src / rel, overlay)
    subprocess.run(["git", "apply", "--include=" + str(rel), HERE / "registered.patch"], cwd=work,
                   env={**os.environ, "GIT_CEILING_DIRECTORIES": str(work)}, check=True)
    source_dep = next(token for token in (stock / rel.with_suffix(".d")).read_text().split()
                      if token.endswith("/libavcodec/alac.c"))
    target = str(rel.with_suffix(".o"))
    lines = subprocess.check_output(["make", "-snW", source_dep, "V=1", target], cwd=stock, text=True)
    recipe = shlex.split(next(line for line in lines.splitlines() if " -o " + target + " " in line))
    link = work / "link"
    archive = library(link, native, recipe[0], CORE / "runtime")
    programs = []
    for arm, source in (("stock", src / rel), ("surface", overlay)):
        obj = work / (arm + ".o")
        cmd = [str(source) if arg.endswith("/libavcodec/alac.c")
               else str(work / (arm + ".d")) if arg.endswith("/alac.d")
               else arg for arg in recipe]
        cmd[cmd.index("-o") + 1] = obj
        cmd[1:1] = ["-I" + str(link), "-I" + str(src / "libavcodec"),
                    "-Dav_malloc=alac_test_malloc", "-Dav_freep=alac_test_freep"]
        if arm == "surface":
            cmd.insert(1, "-DCONFIG_LIBVIVE_ALAC_DECODE=1")
        subprocess.run(cmd, cwd=stock, check=True)
        cmd = client_link(stock)
        exe = work / arm
        i = cmd.index("ffprobe_g")
        cmd[i:i + 1] = [exe, "-std=c11", "-D_DARWIN_C_SOURCE", "-I", stock, "-I", src,
                         HERE / "api.c", obj]
        if arm == "surface":
            cmd.append(archive)
        subprocess.run(cmd, cwd=stock, check=True)
        programs.append(exe)
    return programs


def run(exe, config, packets, *, mode="direct", channels=0, bug=0, fault="none"):
    wire = b"".join(struct.pack(">I", len(data)) + data for data in (config, *packets))
    result = subprocess.run([exe, mode, str(channels), str(bug), fault],
                            input=wire, capture_output=True, check=True)
    data = result.stdout
    frames = []
    pos = 0
    while pos < len(data):
        size, = struct.unpack_from(">I", data, pos)
        pos += 4
        frames.append(data[pos:pos + size])
        pos += size
    assert pos == len(data)
    events = {key: [] for key in ("OPEN", "ALLOC", "CALL", "SEND", "DRAIN", "CLOSE", "RELEASE")}
    notes = []
    for line in result.stderr.decode().splitlines():
        fields = line.split()
        if fields and fields[0] in events:
            events[fields[0]].append(tuple(map(int, fields[1:])))
        elif fields:
            notes.append(line.split("] ", 1)[-1])
    return frames, events, notes


def check(probes, source, original, report):
    totals = {}

    def compare(group, cfg, inputs, **options):
        a, b = (run(exe, cfg, inputs, **options) for exe in probes)
        assert a == b, (group, options, [tuple(map(len, arm[0])) for arm in (a, b)],
                        a[1:] if a[1:] != b[1:] else "", b[1:] if a[1:] != b[1:] else "")
        totals[group] = totals.get(group, 0) + 1
        return a

    for depth in (16, 20, 24, 32):
        for channels in range(1, 9):
            n = 33
            extra = 8 if depth > 16 else 0
            pairs = (raw(depth, channels, n, False), raw(depth, channels, 1, True, True),
                     compressed(depth, channels, n, extra), compressed(depth, channels, n, extra, 31, 15),
                     compressed(depth, channels, n, extra, 0, 0, zero=True))
            packets, pcm = zip(*pairs)
            for mode in ("direct", "public"):
                frames, events, notes = compare("decoded", cookie(depth, channels, n), packets, mode=mode)
                assert not notes and tuple(frames[:-2]) == pcm
                assert frames[-2:] == [pcm[0], packets[0]]  # retained frame and packet
                assert events["RELEASE"][0][4] == events["RELEASE"][0][5]
    for ch in (2, 6):
        for bug in (0, 1):
            packet, expected = compressed(24, ch, 47, 8, 31, 0, shift=3, weight=5, bug=bug)
            for mode in ("direct", "public"):
                frames, _, notes = compare("extra_bits_bug", cookie(24, ch, 127), [packet], mode=mode, bug=bug)
                assert not notes and frames[:-2] == [expected]
    for group, cfg, channels in (("cookie", b"", 0), ("cookie", cookie()[:35], 0),
                                ("cookie", cookie(maximum=0), 0), ("cookie", cookie(depth=8), 0),
                                ("cookie", cookie(ch=0), 0), ("cookie", cookie(ch=0), 3),
                                ("cookie", cookie(ch=9), 0), ("cookie", cookie() + b"vendor extension", 0)):
        compare(group, cfg, [], channels=channels)
    for depth in (16, 24):
        cfg = cookie(depth, 2, 127)
        packets = [raw(depth)[0], compressed(depth, 2, 47, 8, 31, 15)[0]]
        for mode in ("direct", "public"):
            faults = ["slot" + str(i + 1) for i in range(6 if depth == 16 else 4)]
            for fault in [*faults, "framebefore", "frameafter"]:
                _, events, _ = compare("allocation", cfg, packets, mode=mode, fault=fault)
                assert any(-12 in row for key in ("OPEN", "SEND", "CALL") for row in events[key])
            # Real AVBufferRefs have a short sample plane or packet with a
            # protected following page. The checked decoder rejects that loan.
            for fault in ("physical", "packetphysical"):
                _, events, _ = run(probes[1], cfg, packets, mode=mode, fault=fault)
                assert any(row[1] == -542398533 for key in ("SEND", "CALL") for row in events[key])
                totals["short_loans"] = totals.get("short_loans", 0) + 1
    cfg, packets = extract(source / "ffprobe", original)
    for mode in ("direct", "public"):
        compare("original", cfg, packets, mode=mode)
        for order in ([2, 0, 1], [0, 0, 0]):
            compare("packet_history", cfg, [packets[n] for n in order], mode=mode)
    if report:
        report.write_text(json.dumps(totals, indent=2) + "\n")
    print(json.dumps(totals))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path, help="configured stock FFmpeg 8.1.1 build")
    parser.add_argument("original", type=Path, help="official lossless-audio/inside.m4a")
    parser.add_argument("--native", type=Path, default=CORE / ".lake/build/bin/nativeC")
    parser.add_argument("--report", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        stock = args.stock.resolve()
        check(clients(stock, Path(tmp), args.native.resolve()), stock, args.original.resolve(), args.report)
