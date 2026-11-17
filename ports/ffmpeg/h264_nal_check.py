"""Compare checked NAL parsing with the pinned C parser and the real video decoders."""

import argparse
import ctypes as ct
import itertools
import json
import os
from pathlib import Path
import platform
import random
import statistics
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
UP = HERE / "upstream"
sys.path.insert(0, str(UP))
from h264_nal_build import NAMES, OUT
from qoi_upstream_check import link_line
from build import PIN, REPO

PTR, INT = ct.c_void_p, ct.c_int


class Probe:
    def __init__(self, tmp, build, mode, archive=None):
        so = tmp / (mode+".so")
        args = [os.environ.get("CC","cc"), "-O3", "-std=c11", "-shared", "-fPIC",
                "-I", build, "-I", build/"src", "-I", UP, UP/"h264_nal_probe.c"]
        if archive is not None:
            args.append(archive)
        elif mode == "vive":
            args.append(build.parent/"link/libvive_nal.a")
        subprocess.run([*args, build/"libavutil/libavutil.a", "-lm", "-lpthread", "-o", so], check=True)
        self.lib = ct.CDLL(str(so))
        self.lib.probe.argtypes = [PTR, INT, INT, INT, INT, INT, ct.POINTER(INT), PTR, ct.POINTER(INT)]
        self.lib.probe.restype = INT
        self.lib.probe_denied_positions.argtypes = []
        self.lib.probe_denied_positions.restype = INT
        self.lib.probe_length.argtypes = [PTR, INT, INT, ct.POINTER(INT), ct.POINTER(INT)]
        self.lib.probe_length.restype = INT
        self.lib.measure.argtypes = [PTR, INT, INT, INT]
        self.lib.measure.restype = ct.c_uint64

    def inspect(self, data, small, track, minimum, trim):
        fields = (INT*9)()
        payload = ct.create_string_buffer(len(data)+1)
        pos = (INT*(len(data)+1))()
        status = self.lib.probe(data, len(data), small, track, minimum, trim, fields, payload, pos)
        assert status >= 0
        return tuple(fields), payload.raw[:fields[2]], tuple(pos[:fields[3]])


def compare(a, b, data, flags):
    old, new = a.inspect(data, *flags), b.inspect(data, *flags)
    if old != new:
        raise AssertionError(f"NAL mismatch {data.hex()[:200]}, flags={flags}, stock={old}, Vive={new}")
    return old


def check_prefixes(a, b):
    def read(probe, data, width, start):
        cursor, diagnostics = INT(start), INT()
        size = probe.lib.probe_length(data, len(data), width, ct.byref(cursor), ct.byref(diagnostics))
        return size, cursor.value, diagnostics.value

    calls = 0
    for width, offset in itertools.product(range(-1, 6), range(4)):
        field_bytes = max(width, 0)
        limit = (1 << (8 * field_bytes)) - 1
        for size, following in itertools.product((0, 1, 2, 8, 255, limit, 0x80000000), (0, 1, 2, 8)):
            header = (size & limit).to_bytes(field_bytes, "big")
            data = bytes(offset) + header + bytes(following)
            for cut in range(offset, len(data) + 1):
                x, y = (read(probe, data[:cut], width, offset) for probe in (a, b))
                if x != y:
                    raise AssertionError(f"length prefix {width}/{offset}/{data[:cut].hex()}: {x} != {y}")
                calls += 1
    return calls


def check_host_views(b):
    unpack = b.lib.vive_h264_nal_unpack
    unpack.argtypes = [PTR,ct.c_size_t,PTR,ct.c_size_t,PTR,ct.c_size_t,ct.c_uint64,ct.POINTER(ct.c_uint64)]
    unpack.restype = ct.c_bool
    source = ct.create_string_buffer(b"\x65\0\0\3\2")
    dst = ct.create_string_buffer(b"\xa5"*8)
    indices = ct.create_string_buffer(b"\xa5"*8)
    result = ct.c_uint64(0xdeadbeef)
    assert not unpack(source,5,source,4,indices,4,1,ct.byref(result))
    assert source.raw[:5] == b"\x65\0\0\3\2" and result.value == 0xdeadbeef
    assert not unpack(source,5,dst,4,indices,3,1,ct.byref(result))
    assert indices.raw[:8] == b"\xa5"*8 and result.value == 0xdeadbeef
    assert unpack(source,5,dst,4,indices,4,1,ct.byref(result)) and result.value == 4
    assert dst.raw[:8] == b"\x65\0\0\2"+b"\xa5"*4
    assert indices.raw[:8] == b"\2\0\0\0"+b"\xa5"*4


def checked_symbols(build):
    output = subprocess.check_output(["nm", "-u", build/"libavcodec/h2645_parse.o"], text=True)
    return sorted(symbol for line in output.splitlines() if line.split()
                  and (symbol := line.split()[-1].lstrip("_")).startswith("vive_"))


def sanitized(tmp, build, mode):
    binary = tmp/(mode+"-sanitized")
    args = [os.environ.get("CC", "clang"), "-std=c11", "-O1", "-g", "-fsanitize=address,undefined",
            "-fno-sanitize-recover=all", "-DH264_NAL_SANITIZE", "-I",build, "-I",build/"src",
            "-I",UP, "-I",REPO/"core/runtime", UP/"h264_nal_probe.c"]
    if mode == "vive":
        args.extend(build.parent/"link"/(name+".c") for name in NAMES)
    subprocess.run([*args, build/"libavutil/libavutil.a", "-lpthread", "-lm", "-o", binary], check=True)
    subprocess.run([binary], check=True)
    return 20000


def directed_and_fuzz(a, b):
    cases = [b"", b"\0", b"\0\0", b"\0\0\1", b"\x67\0\0\1\x61",
             bytes.fromhex("65 00 00 02 01 00 00 03 02 00 00 02 55"),
             bytes.fromhex("00 00 03 03 00 00 03 00 00 00 01 65"),
             bytes.fromhex("00 00 00 03 00 00 03 00 00 03 01"),
             b"\x67" + b"\0\0\3"*2050 + b"\x80", b"\x65\x80"+bytes(40)]
    count = 0
    for source, flags in itertools.product(cases, itertools.product(range(2),range(2),(1,2),range(2))):
        compare(a, b, source, flags)
        count += 1
    rng = random.Random(2645)
    alphabet = [0,0,0,0,1,2,3,4,5,128,255]
    for _ in range(12000):
        source = bytes(rng.choice(alphabet) for _ in range(rng.randrange(100)))
        flags = (rng.randrange(2), rng.randrange(2), 1+rng.randrange(2), rng.randrange(2))
        compare(a,b,source,flags)
        count += 1
    return count


def ue(n):
    digits = f"{n+1:b}"
    return "0"*(len(digits)-1) + digits


def pack_bits(bits):
    bits += "0"*(-len(bits)%8)
    return int(bits,2).to_bytes(len(bits)//8, "big")


def escaped(raw):
    output = bytearray()
    zeros = 0
    for b in raw:
        if zeros >= 2 and b <= 3:
            output.append(3)
            zeros = 0
        output.append(b)
        zeros = zeros+1 if b == 0 else 0
    return bytes(output)


def pcm_fixture():
    # Baseline, 16x16, progressive 4:2:0. Each IDR holds one I_PCM macroblock
    # with filtering disabled, so the exact output Y, U, V bytes are known.
    start = b"\0\0\0\1"
    sps = bytes([66, 0xc0, 10]) + pack_bits(ue(0)+ue(0)+ue(2)+ue(1)+"0"+ue(0)+ue(0)+"11001")
    pps = pack_bits(ue(0)+ue(0)+"00"+ue(0)+ue(0)+ue(0)+"000"+ue(0)*3+"1001")
    stream = start+b"\x67"+escaped(sps)+start+b"\x68"+escaped(pps)
    decoded = bytearray()
    for frame in range(3):
        pixels = bytes(((i*31+frame*59) & 255) if i%29 >= 6 else (0,0,frame,0,0,3)[i%29]
                       for i in range(384))
        bits = ue(0)+ue(2)+ue(0)+"0000"+ue(frame%2)+"00"+ue(0)+ue(1)+ue(25)
        stream += b"\0\0\1\x65"+escaped(pack_bits(bits)+pixels+b"\x80")
        decoded.extend(pixels)
    return stream, bytes(decoded)


def decode(executable, source):
    return subprocess.run([executable, "-v", "error", "-xerror", "-threads", "1", "-i", source,
                           "-map", "0:v:0", "-fps_mode", "passthrough", "-pix_fmt", "yuv420p",
                           "-f", "rawvideo", "pipe:1"], capture_output=True)


def encoder_input(encoder, temp, fmt, container):
    target = temp / (fmt+"."+container)
    raw = bytes((((i%64)*7)^((i//64)*11)^(i//6144))&255 for i in range(16*6144))
    options = (["-x264-params", "threads=1:keyint=8:scenecut=0:bframes=2:slices=2"]
               if fmt == "h264" else ["-x265-params","pools=none:frame-threads=1:log-level=error:keyint=8:bframes=2"])
    subprocess.run([encoder, "-v", "error", "-f", "rawvideo", "-pix_fmt", "yuv420p", "-s", "64x64",
                    "-r", "12", "-i", "pipe:0", "-frames:v", "16", "-c:v",
                    "libx264" if fmt=="h264" else "libx265", *options, "-f", container, target],
                   input=raw, stdout=subprocess.DEVNULL, check=True)
    return target


def check_real(stock, vive, a, b, source, count, size, exact=None):
    old, new = decode(stock/"ffmpeg", source), decode(vive/"ffmpeg", source)
    for p in (old,new):
        assert p.returncode == 0, p.stderr
    assert len(old.stdout) == size and old.stdout == new.stdout
    if exact is not None:
        assert old.stdout == exact
    streams = []
    for build in (stock,vive):
        res = subprocess.check_output([build/"ffprobe", "-v","error", "-count_frames","-select_streams","v:0",
                                       "-show_entries","stream=codec_name,width,height,pix_fmt,nb_read_frames",
                                       "-of","json",source])
        streams.append(json.loads(res)["streams"][0])
    assert streams[0] == streams[1] and int(streams[0]["nb_read_frames"]) == count
    if source.suffix == ".mp4":
        return {**streams[0], "bytes":size, "framing":"length-prefixed MP4"}
    data = source.read_bytes()
    minimum = 2 if source.suffix == ".hevc" else 1
    pos = nals = skips = 0
    while pos < len(data):
        flags = (1,1,minimum,1)
        start = a.inspect(data[pos:], *flags)[0][8]
        pos += start
        if pos == len(data):
            break
        (raw,_,_,n_skipped,*_), _, _ = compare(a,b,data[pos:],flags)
        assert raw > 0
        pos += raw
        nals += 1
        skips += n_skipped
    return {**streams[0], "bytes": size, "nals": nals, "escapes": skips}


def prove_dispatch(vive, tmp, source):
    # Relink the same decoder objects with a failing plan symbol. No checked
    # archive or release object is replaced. The other exports come from the archive.
    stub = tmp/"reject.c"
    stub.write_text('''#include <stdio.h>
#include "h264_nal.h"
bool vive_h264_nal_plan(const uint8_t *src, size_t n, uint64_t *out) {
    fputs("Vive NAL plan refused\\n", stderr);
    return false;
}
''')
    args = link_line(vive)
    obj, executable = tmp/"reject.o", tmp/"ffmpeg-reject"
    subprocess.run([args[0], "-I", UP, "-c", stub, "-o", obj], check=True)
    args[args.index("ffmpeg_g")] = str(executable)
    args.insert(args.index("-lvive_nal"), str(obj))
    subprocess.run(args, cwd=vive, check=True)
    rejected = decode(executable, source)
    assert rejected.returncode and not rejected.stdout and b"Vive NAL plan refused" in rejected.stderr


def timing_cases():
    rng = random.Random(264)
    clean = bytes(rng.randrange(5,256) for _ in range(8192))
    return [("short", b"\x67"+clean[:23]), ("clean", clean),
            ("40 escapes", (b"\0\0\3\0"*40+clean)[:8192])]


def timings(a, b):
    results = []
    for case, data in timing_cases():
        src = ct.create_string_buffer(data,len(data)+64)
        for small in (0,1):
            reps = max(4, 500000//len(data))
            pairs = []
            for i in range(20):
                pair = [0,0]
                sums = [0,0]
                for j in ((0,1) if i%2 else (1,0)):
                    start = time.perf_counter_ns()
                    sums[j] = (a,b)[j].lib.measure(src,len(data),small,reps)
                    pair[j] = (time.perf_counter_ns()-start)/reps
                assert sums[0]==sums[1]
                pairs.append(pair)
            ratios = [y/x for x,y in pairs]
            results.append({"case":case,"raw_bytes":len(data),"small_padding":small,
                            "stock_ns":statistics.median(x for x,y in pairs),
                            "vive_ns":statistics.median(y for x,y in pairs),
                            "paired_ratio":statistics.median(ratios),"pairs_ns":pairs})
    return results


if __name__=="__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--stock", type=Path, default=OUT/"stock")
    p.add_argument("--vive", type=Path, default=OUT/"vive")
    p.add_argument("--encoder", type=Path, help="also generate inter-frame streams using libx264 and libx265")
    p.add_argument("--timing", action="store_true")
    p.add_argument("--sanitize", action="store_true", help="recompile both parser bodies with Clang ASan/UBSan")
    p.add_argument("--cpu-label", help="optional host CPU description for the saved report")
    p.add_argument("--report", type=Path)
    args = p.parse_args()
    stock, vive = args.stock.resolve(), args.vive.resolve()
    with tempfile.TemporaryDirectory() as folder:
        tmp = Path(folder)
        a, b = Probe(tmp,stock,"stock"), Probe(tmp,vive,"vive")
        assert checked_symbols(stock) == [] and checked_symbols(vive) == sorted("vive_"+name for name in NAMES)
        assert a.lib.probe_denied_positions() and b.lib.probe_denied_positions()
        check_host_views(b)
        report = {"upstream_revision":PIN, "upstream_version":subprocess.check_output(
                      [stock/"ffmpeg","-version"],text=True).splitlines()[0],
                  "platform":{"system":platform.system(), "release":platform.release(),
                              "architecture":platform.machine(), "cpu":args.cpu_label,
                              "cc":subprocess.check_output([os.environ.get("CC","cc"),"--version"],
                                                          text=True).splitlines()[0]},
                  "directed_cases":160, "seeded_cases":12000, "seed":2645,
                  "differential_cases":directed_and_fuzz(a,b), "nal_length_cases":check_prefixes(a,b), "streams":[]}
        fixture = tmp/"pcm.h264"
        stream, pixels = pcm_fixture()
        fixture.write_bytes(stream)
        report["streams"].append(check_real(stock,vive,a,b,fixture,3,len(pixels),pixels))
        prove_dispatch(vive,tmp,fixture)
        report["checks"] = ["checked payload and materialization symbols in patched parser only", "actual decoder planner refusal",
                            "stock and substituted position-list allocation refusal and cleanup",
                            "overlapping or short output views refuse and preserve the result sentinel"]
        if args.encoder:
            report["fixture_encoder"] = subprocess.check_output(
                [args.encoder.resolve(),"-version"],text=True).splitlines()[0]
            for fmt in ("h264","hevc"):
                for container in (fmt,"mp4"):
                    fixture = encoder_input(args.encoder.resolve(),tmp,fmt,container)
                    report["streams"].append(check_real(stock,vive,a,b,fixture,16,16*6144))
        if args.timing:
            report["timing_method"] = "Warm extraction plus bit length in a reused FFmpeg workspace, 20 alternating stock/Vive pairs, nanoseconds per call. Each result sum must match. No process startup or video decoding."
            report["timing"] = timings(a,b)
        if args.sanitize:
            report["sanitizer_calls"] = {mode:sanitized(tmp,build,mode) for mode,build in [("stock",stock),("vive",vive)]}
        if args.report:
            args.report.write_text(json.dumps(report, indent=2)+"\n")
        print(report["differential_cases"], "NAL parser cases matched, refusal invoked, streams:", report["streams"])
        for t in report.get("timing", []):
            print(t["case"],t["small_padding"],f"{t['paired_ratio']:.3f} x stock")

