"""Qualify checked JPEG entropy, transform and native planes against stock FFmpeg."""
import argparse
import ctypes as ct
import json
import os
import platform
import struct
from pathlib import Path
import subprocess
import sys
import tempfile
import urllib.request

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from cli_check import Cli
from alpha_check import cases as alpha_cases
from adobe_check import EXTERNAL as ADOBE_EXTERNAL, cases as adobe_cases, refusals as adobe_refusals
from jpeg_target import jpeg_decoder_for_cc
from sampling_check import PHOTO, cases as sampling_cases, refusals as sampling_refusals
from lossless_check import PYDICOM, lossless_cases, lossless_refusals
from progressive_fixtures import CODES, make_progressive
from jpeg_fixtures import AC_CODES, DC_CODES, flush, make, segment

ROOT = HERE.parents[2]
UPSTREAM = "239f2c733de417201d7ad3b3b8b0d9b63285b2b1"
LIBJPEG = "4e151a4ad91001b3aa8c2ece2205c15f487ce320"
ORIENT = "219294e144531b0c01247913cb58b6f5531b5081"
EXTERNAL = {
    "testorig12.jpg": f"https://raw.githubusercontent.com/libjpeg-turbo/libjpeg-turbo/{LIBJPEG}/testimages/testorig12.jpg",
    "testorig.jpg": f"https://raw.githubusercontent.com/libjpeg-turbo/libjpeg-turbo/{LIBJPEG}/testimages/testorig.jpg",
    "testimgint.jpg": f"https://raw.githubusercontent.com/libjpeg-turbo/libjpeg-turbo/{LIBJPEG}/testimages/testimgint.jpg",
    "Landscape_5.jpg": f"https://raw.githubusercontent.com/recurser/exif-orientation-examples/{ORIENT}/Landscape_5.jpg",
}
GO = "6885bad7dd86880be6929c02085e5c7a67ff2887"
for name in ("video-001.progressive.jpeg", "video-001.q50.420.progressive.jpeg",
             "video-001.q50.422.progressive.jpeg", "video-001.q50.444.progressive.jpeg",
             "video-001.separate.dc.progression.progressive.jpeg"):
    EXTERNAL[name] = f"https://raw.githubusercontent.com/golang/go/{GO}/src/image/testdata/{name}"
LAYOUT = ("gray", "yuvj444p", "yuvj422p", "yuvj420p",
          "gray16le", "yuv444p16le", "yuv422p16le", "yuv420p16le")
WORD = ct.c_uint64
RESULT = ct.POINTER(WORD)
VIEW = [ct.c_void_p, ct.c_size_t]
SENTINEL = 0xADC0FFEE


class Codec:
    def __init__(self, compiler, cc, build, sanitize):
        self.target, self.source = jpeg_decoder_for_cc(cc)
        sources = []
        for op in ("info", "decode", "decode_equation", "decode_scalar"):
            path = build / f"{op}.c"
            with path.open("wb") as out:
                entry = self.source if op == "decode" else "mjpeg_"+op
                subprocess.run([compiler, "export", HERE/"mjpeg.vive", entry, "vive_mjpeg_"+op],
                               stdout=out, check=True)
            sources.append(path)
        library = build/"mjpeg.so"
        subprocess.run([cc, "-std=c11", "-O2", "-shared", "-fPIC", "-I", compiler.parents[3]/"runtime",
                        *sources, "-o", library], check=True)
        self.probe = None
        if sanitize:
            self.probe = build/"sanitize-probe"
            subprocess.run([cc, "-std=c11", "-O1", "-g", "-fno-omit-frame-pointer",
                "-fsanitize=address,undefined", "-fno-sanitize-recover=all",
                "-I", compiler.parents[3]/"runtime", sources[1], HERE/"sanitize_probe.c",
                "-o", self.probe], check=True)
        lib = ct.CDLL(str(library))
        self.info = lib.vive_mjpeg_info
        self.decoders = [lib.vive_mjpeg_decode, lib.vive_mjpeg_decode_equation, lib.vive_mjpeg_decode_scalar]
        self.info.argtypes = VIEW + [RESULT]*4
        self.info.restype = ct.c_bool
        for fn in self.decoders:
            fn.argtypes = VIEW*2 + [RESULT]*2
            fn.restype = ct.c_bool

    def metadata(self, packet, valid=True):
        out = [WORD(SENTINEL) for _ in range(4)]
        assert self.info(packet, len(packet), *(ct.byref(x) for x in out)) == valid
        result = tuple(i.value for i in out)
        if not valid:
            assert result == (SENTINEL,)*4
        return result

    def pixels(self, packet, cap, valid=True, method=0):
        buf = (ct.c_uint8 * (cap+16))()
        ct.memset(buf, 0xA5, cap+16)
        written, used = WORD(SENTINEL), WORD(SENTINEL)
        assert self.decoders[method](packet, len(packet), ct.byref(buf, 8), cap,
                           ct.byref(written), ct.byref(used)) == valid
        assert bytes(buf[:8]) == bytes(buf[-8:]) == b"\xa5"*8
        if self.probe and method == 0:
            check = subprocess.run([self.probe, str(len(packet)), str(cap)], input=packet,
                                   capture_output=True, timeout=30)
            assert not check.stderr and check.returncode == (0 if valid else 1), check.stderr.decode()
            if valid:
                assert int.from_bytes(check.stdout[:8], sys.byteorder) == used.value
                assert check.stdout[8:] == ct.string_at(ct.byref(buf, 8), written.value)
            else:
                assert not check.stdout
        if not valid:
            assert (written.value, used.value) == (SENTINEL, SENTINEL)
            return None
        assert written.value <= cap and used.value <= len(packet)
        return ct.string_at(ct.byref(buf, 8), written.value), used.value


class Stock:
    def __init__(self, build, work):
        self.ffmpeg, self.ffprobe = build/"ffmpeg", build/"ffprobe"
        self.version = subprocess.check_output([self.ffmpeg, "-version"], text=True).splitlines()[0]
        assert self.version.startswith("ffmpeg version 8.1.1 ")
        self.image = work/"test.jpg"

    def decode(self, packet, target, idct=None):
        self.image.write_bytes(packet)
        option = ["-idct", idct] if idct else []
        return subprocess.run([self.ffmpeg, "-v", "error", "-xerror", *option, "-noautorotate",
            "-i", self.image, "-frames:v", "1", "-pix_fmt", target, "-f", "rawvideo", "pipe:1"],
            capture_output=True, timeout=30)

    def probe(self):
        metadata = subprocess.check_output([self.ffprobe, "-v", "error", "-select_streams", "v:0",
                  "-show_entries", "stream=width,height,pix_fmt,color_range,bits_per_raw_sample", "-of", "json", self.image])
        return json.loads(metadata)["streams"][0]

    def encode(self, target, w, h, raw, huffman, threads=1):
        return subprocess.check_output([self.ffmpeg, "-v", "error", "-f", "rawvideo",
             "-pixel_format", target, "-video_size", f"{w}x{h}", "-i", "pipe:0", "-frames:v", "1",
             "-c:v", "mjpeg", "-huffman", huffman, "-q:v", "3", "-threads", str(threads),
             "-f", "image2pipe", "pipe:1"], input=raw)


def plane_shapes(layout, w, h):
    layout %= 4
    planes = [(w, h)]
    if layout:
        planes += [((w+1)//2 if layout >= 2 else w, (h+1)//2 if layout == 3 else h)]*2
    return planes


def distances(actual, reference, precision=8):
    assert len(actual) == len(reference) > 0
    if precision == 12:
        def samples(buffer):
            for word, in struct.iter_unpack("<H", buffer):
                assert not word & 15
                yield word >> 4
        actual, reference = list(samples(actual)), list(samples(reference))
    hist = {}
    for a,b in zip(actual, reference):
        delta = abs(a-b)
        hist[delta] = hist.get(delta, 0) + 1
    return {"samples": len(actual), "different": len(actual) - hist.get(0, 0),
            "max_abs": max(hist), "sum_abs": sum(d*n for d,n in hist.items())}


def qualify(c, stock, cli, historical, name, packet, ideal=None, counts=None):
    w,h,layout,size = c.metadata(packet)
    planes = plane_shapes(layout, w, h)
    precision = 12 if layout >= 4 else 8
    assert sum(x*y for x,y in planes)*(1+(precision == 12)) == size
    pixels, used = c.pixels(packet + b"\xff\xd8", size)
    assert used == len(packet) and pixels is not None
    equation, eq_used = c.pixels(packet, size, method=1)
    scalar, scalar_used = c.pixels(packet, size, method=2)
    assert eq_used == scalar_used == used
    portable = stock.decode(packet, LAYOUT[layout], "simple")
    assert portable.returncode == 0, (name, portable.stderr.decode())
    ref = stock.decode(packet, LAYOUT[layout])
    assert ref.returncode == 0, (name, ref.stderr.decode())
    probe = stock.probe()
    assert (probe["width"], probe["height"], probe["pix_fmt"]) == (w, h, LAYOUT[layout])
    data = {"name": name, "stock_stream": probe, "bytes_consumed": used,
            "sample_precision": precision, "raw_bytes": size,
            "stock_pixels": distances(pixels, ref.stdout, precision),
            "equation_vs_stock": distances(equation, ref.stdout, precision),
            "scalar_vs_stock_simple": distances(scalar, portable.stdout, precision),
            "stock_auto_vs_stock_simple": distances(ref.stdout, portable.stdout, precision)}
    assert data["stock_pixels"]["max_abs"] == 0, (name, data)
    assert data["scalar_vs_stock_simple"]["max_abs"] == 0, (name, data)
    if cli:
        data["cli"] = cli.frames(packet, LAYOUT[layout], pixels)
    if historical:
        progressive = b"\xff\xc2" in packet[:packet.index(b"\xff\xda")]
        data["historical_cli"] = historical.frames(packet, LAYOUT[layout], equation,
                                                   valid=not progressive and precision == 8 and not name.startswith("abbreviated-"))
    if ideal is not None:
        data["equation_vs_ideal"] = distances(equation, ideal, precision)
        data["stock_vs_ideal"] = distances(pixels, ideal, precision)
        assert data["equation_vs_ideal"]["max_abs"] <= 1, (name, data)
        data["entropy"] = counts
    c.pixels(packet, size-1, valid=False)
    return data


def progressive_refusals():
    packet, _, _ = make_progressive(32, 8, [(1,1)])
    starts = [i for i in range(len(packet)-1) if packet[i:i+2] == b"\xff\xda"]
    # Each grayscale SOS uses a length-eight header including the length field.
    def data(i):
        return starts[i] + 10

    def entropy(i, bits):
        return packet[:data(i)] + flush(bits) + packet[starts[i+1]:]

    ss, se, ahal = starts[1]+7, starts[1]+8, starts[1]+9
    cases = {
        "progressive-ac-before-dc": (packet[:starts[0]] + packet[starts[1]:], False),
        "progressive-repeated-dc-first": (packet[:starts[1]] + packet[starts[0]:], True),
        "progressive-ac-band-end": (packet[:se]+b"\x40"+packet[se+1:], True),
        "progressive-reversed-band": (packet[:ss]+b"\x06"+packet[ss+1:], True),
        "progressive-broken-approximation-step": (packet[:ahal]+b"\x42"+packet[ahal+1:], True),
        "progressive-no-prior-ac-band": (packet[:ahal]+b"\x32"+packet[ahal+1:], True),
        "progressive-zrl-beyond-band": (entropy(1, CODES[240]), True),
        "progressive-eobrun-beyond-scan": (entropy(1, CODES[48] + "000"), True),
        "progressive-refinement-size-two": (entropy(4, CODES[2] + "11"), True),
    }
    rst, _, _ = make_progressive(32, 8, [(1,1)], restart=2)
    ac = rst.index(b"\xff\xda", rst.index(b"\xff\xda") + 2)
    mark = rst.index(b"\xff\xd0", ac + 10)
    cases["progressive-eobrun-across-restart"] = (
        rst[:ac+10] + flush(CODES[32] + "00") + rst[mark:], True)
    color,_,_ = make_progressive(8,8,[(1,1)]*3)
    first = color.index(b"\xff\xda")
    inter = first + 5 + 2*3
    cases["progressive-interleaved-ac"] = color[:inter] + b"\x01\x3f" + color[inter+2:], False
    dc_only = segment(218, b"\x01\x01\0\0\0\0") + flush(DC_CODES[0])
    cases["progressive-no-chroma-dc"] = color[:first] + dc_only + b"\xff\xd9", True
    return cases


def corrupt(c):
    src, _, _ = make(8, 8, [(1,1)], flat=True)
    qt = src.index(b"\xff\xdb")
    ht = src.index(b"\xff\xc4")
    sof = src.index(b"\xff\xc0")
    sos = src.index(b"\xff\xda")
    data = sos + 2 + int.from_bytes(src[sos+2:sos+4], "big")
    hdr = src[:data]
    cases = {
        "empty": (b"", False), "missing-soi": (src[1:], False),
        "segment-length-one": (src[:qt+2]+b"\0\1"+src[qt+4:], False),
        "segment-length-past-end": (src[:qt+2]+b"\xff\xff"+src[qt+4:], False),
        "zero-quantizer": (src[:qt+5]+b"\0"+src[qt+6:], False),
        "oversubscribed-huffman": (src[:ht+5]+b"\2"+src[ht+6:], False),
        "zero-height": (src[:sof+5]+b"\0\0"+src[sof+7:], False),
        "impossible-frame-size": (src[:sof+5]+struct.pack(">HH", 8192, 8192)+src[sof+9:], False),
        "undefined-dc-table-three": (src[:sos+6]+b"\x30"+src[sos+7:], False),
        "twelve-bit-sof0": (src[:sof+4]+b"\x0c"+src[sof+5:], False),
        "missing-dqt": (src[:qt]+src[qt+2+int.from_bytes(src[qt+2:qt+4],"big"):], False),
        "nonstandard-data-without-custom-dht": (src[:ht]+src[ht+2+int.from_bytes(src[ht+2:ht+4],"big"):], True),
        "unsupported-spectral-range": (src[:data-2]+b"\x3e"+src[data-1:], False),
        "undefined-sos-component": (src[:sos+5]+b"\x05"+src[sos+6:], False),
        "missing-eoi": (src[:-2], True), "premature-eoi": (hdr+b"\xff\xd9", True),
        "truncated-magnitude": (hdr+b"\xbf\xff\xd9", True),
        "invalid-padding": (hdr+b"\0\0\xff\xd9", True),
        "ac-run-past-63": (hdr+flush(DC_CODES[0]+AC_CODES[240]*4)+b"\xff\xd9", True),
        "marker-inside-data-unit": (hdr+b"\xff\xd0\xff\xd9", True),
    }
    restarted, _, _ = make(24, 8, [(1,1)], restart=1)
    rst = restarted.index(b"\xff\xd0")
    cases["wrong-rst-number"] = restarted[:rst+1]+b"\xd3"+restarted[rst+2:], True
    cases["missing-required-rst"] = restarted[:rst]+restarted[rst+2:], True
    color, _, _ = make(17, 17, [(2,2),(1,1),(1,1)])
    color = color[:2] + segment(238, b"Adobe\0\x64\0\0\0\0\3") + color[2:]
    cases["undefined-adobe-transform"] = color, False
    high,_,_ = make(16,8,[(1,1)],precision=12,sof=193)
    cases["missing-12bit-huffman"] = omit_huffman(high,{0,16}), False
    cases.update(progressive_refusals())
    cases.update(lossless_refusals())
    cases.update(adobe_refusals())
    cases.update(sampling_refusals())
    for data, info_valid in cases.values():
        c.metadata(data, info_valid)
        c.pixels(data, 8192, False)
    return sorted(cases)


def omit_huffman(packet, selectors):
    """Remove selected DHTs without changing any entropy bytes."""
    output = bytearray(packet[:2])
    at = 2
    while at < len(packet):
        assert packet[at] == 255
        tag = packet[at+1]
        if tag == 218:
            return bytes(output) + packet[at:]
        end = at+2+int.from_bytes(packet[at+2:at+4],"big")
        if tag != 196:
            output.extend(packet[at:end])
        else:
            pos, keep = at+4, bytearray()
            while pos < end:
                after = pos+17+sum(packet[pos+1:pos+17])
                if packet[pos] not in selectors:
                    keep.extend(packet[pos:after])
                pos = after
            if keep:
                output.extend(segment(196, keep))
        at = end
    raise ValueError("missing SOS")


def gate(c, stock, samples, cli=None, historical=None):
    independent = [
        ("gray-dc",1,1,[(1,1)],None,0,True,192,False),
        ("gray-ac",19,17,[(1,1)],None,0,False,192,False),
        ("gray-restart-wrap",81,17,[(1,1)],None,1,False,192,False),
        ("444-interleaved-restart",17,19,[(1,1)]*3,None,1,False,192,False),
        ("422-horizontal",31,17,[(2,1),(1,1),(1,1)],None,2,False,192,False),
        ("420-interleaved",19,17,[(2,2),(1,1),(1,1)],None,0,False,192,False),
        ("420-components-in-reverse-order",19,17,[(2,2),(1,1),(1,1)],[[2,1,0]],2,False,192,False),
        ("420-separate-scans",19,17,[(2,2),(1,1),(1,1)],[[2],[0],[1]],1,False,192,False),
        ("444-split-mixed-scans",21,19,[(1,1)]*3,[[1,0],[2]],1,False,192,False),
        ("sof1-16bit-quantization",17,11,[(1,1)],None,1,False,193,True),
    ]
    cases = []
    for name,w,h,factors,scans,r,flat,sof,wide in independent:
        packet,ideal,counts = make(w,h,factors,scans,restart=r,flat=flat,sof=sof,wide=wide)
        cases.append(qualify(c, stock, cli, historical, name, packet, ideal, counts))
    for layout in (1,2,3):
        for strategy in ("default", "optimal"):
            w,h = (31,33) if strategy == "default" else (57,39)
            raw = b"".join(bytes((17*x + 31*y + 13*i + ((x*y*37) % 127)) % 256
                                 for y in range(ph) for x in range(pw))
                           for i,(pw,ph) in enumerate(plane_shapes(layout,w,h)))
            packet = stock.encode(LAYOUT[layout], w,h,raw,strategy)
            cases.append(qualify(c, stock, cli, historical, f"stock-{LAYOUT[layout]}-{strategy}", packet))
            if strategy == "default":
                selectors = ({0,1,16,17}, {16}, {1,17})[layout-1]
                abbreviated = omit_huffman(packet, selectors)
                assert len(abbreviated) < len(packet)
                row = qualify(c,stock,cli,historical,f"abbreviated-{LAYOUT[layout]}",abbreviated)
                assert stock.decode(packet,LAYOUT[layout]).stdout == stock.decode(abbreviated,LAYOUT[layout]).stdout
                cases.append(row)
    for name,w,h,factors,r,stop,dc in [
            ("progressive-gray",65,19,[(1,1)],0,None,False),
            ("progressive-444-restarts",39,25,[(1,1)]*3,3,None,False),
            ("progressive-420-restarts",47,33,[(2,2),(1,1),(1,1)],2,None,False),
            ("progressive-dc-only",19,17,[(2,2),(1,1),(1,1)],0,None,True),
            ("progressive-partial-spectral",19,17,[(2,2),(1,1),(1,1)],2,4,False)]:
        packet,ideal,counts = make_progressive(w,h,factors,r,stop,dc)
        cases.append(qualify(c,stock,cli,historical,name,packet,ideal,counts))
    for name,factors,progressive,wide in [
            ("12-gray",[(1,1)],False,False), ("12-gray-dqt16",[(1,1)],False,True),
            ("12-444",[(1,1)]*3,False,True), ("12-422",[(2,1),(1,1),(1,1)],False,False),
            ("12-420",[(2,2),(1,1),(1,1)],False,False),
            ("12-progressive-gray",[(1,1)],True,False),
            ("12-progressive-420",[(2,2),(1,1),(1,1)],True,False)]:
        if progressive:
            packet,ideal,counts = make_progressive(29,19,factors,restart=2,precision=12)
        else:
            packet,ideal,counts = make(29,19,factors,restart=2,precision=12,sof=193,wide=wide)
        cases.append(qualify(c,stock,cli,historical,name,packet,ideal,counts))
    if samples:
        for name,url in EXTERNAL.items():
            packet = (samples/name).read_bytes()
            record = qualify(c, stock, cli, historical, name, packet)
            record["source"] = url
            cases.append(record)
    return cases


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--native-c", type=Path, default=ROOT/"core/.lake/build/bin/nativeC")
    p.add_argument("--compiler-revision")
    p.add_argument("--stock-build", type=Path, required=True)
    p.add_argument("--djpeg",type=Path,help="independent libjpeg-turbo decoder for the 16-bit DICOM and category 16")
    p.add_argument("--cjpeg",type=Path,help="pinned libjpeg-turbo encoder for independent 440/411 photographs")
    p.add_argument("--libjpeg-build",type=Path,help="pinned CMake libjpeg-turbo build for independent four-component encoding")
    p.add_argument("--cc", default=os.environ.get("CC", "cc"))
    p.add_argument("--samples", type=Path, help="directory containing the fixed external source samples")
    p.add_argument("--fetch-samples", action="store_true", help="retrieve missing pinned samples")
    p.add_argument("--cli", type=Path, help="current public executable with progressive and pinned IDCT")
    p.add_argument("--sanitized-cli",type=Path,help="ASan/UBSan build of the current public command")
    p.add_argument("--historical-cli", type=Path, help="61d3df3 sequential equation-based executable")
    p.add_argument("--sanitize", action="store_true", help="replay each public decode under ASan and UBSan")
    p.add_argument("--report", type=Path)
    args = p.parse_args()
    if args.fetch_samples:
        if not args.samples:
            p.error("--fetch-samples requires --samples")
        args.samples.mkdir(parents=True, exist_ok=True)
        for name,url in {**EXTERNAL, **PYDICOM, **ADOBE_EXTERNAL, **PHOTO}.items():
            if not (args.samples/name).exists():
                urllib.request.urlretrieve(url, args.samples/name)
    compiler = args.native_c.resolve()
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        c, stock = Codec(compiler, args.cc, work, args.sanitize), Stock(args.stock_build.resolve(), work)
        if args.sanitized_cli and not args.cli:
            p.error("--sanitized-cli requires --cli")
        cli = Cli(args.cli.resolve(),work,args.sanitized_cli.resolve() if args.sanitized_cli else None) if args.cli else None
        historical = Cli(args.historical_cli.resolve(), work) if args.historical_cli else None
        records = gate(c, stock, args.samples, cli, historical)
        lossless,standard = lossless_cases(c,stock,cli,historical,args.samples,args.djpeg)
        records.extend(lossless)
        records.extend(adobe_cases(c,stock,cli,historical,args.samples))
        records.extend(sampling_cases(c,stock,cli,historical,args.samples,args.cjpeg))
        alpha,alpha_boundary = alpha_cases(c,stock,cli,historical,args.libjpeg_build,args.cc,work,args.samples)
        records.extend(alpha)
        refusals = corrupt(c)
        report = {"native_c": os.path.relpath(compiler, ROOT), "compiler_revision": args.compiler_revision,
                  "stock_revision": UPSTREAM, "stock_banner": stock.version,
                  "stock_build": os.path.relpath(args.stock_build.resolve(), ROOT), "machine": platform.machine(),
                  "cc_target": c.target, "public_checked_procedure": c.source,
                  "sanitized_public_decode": args.sanitize,
                  "cc": subprocess.check_output([args.cc, "--version"], text=True).splitlines()[0],
                  "frames": records, "standard_stock_differences":standard, "fourth_component_interpolation":alpha_boundary, "refused": refusals}
        if args.djpeg:
            report["independent_djpeg"] = {"program":os.path.relpath(args.djpeg.resolve(),ROOT),
                "version":subprocess.run([args.djpeg,"-version"],capture_output=True,text=True,check=True).stderr.strip(),
                "source_revision":LIBJPEG}
        for label,client in (("cli",cli), ("historical_cli",historical)):
            if client:
                report[label] = {"program": os.path.relpath(client.binary, ROOT),
                                 "refused": client.refusals(make(8,8,[(1,1)],flat=True)[0])}
        if args.libjpeg_build:
            report["independent_four_component_encoder"]={"source_revision":LIBJPEG,
                "library":os.path.relpath(args.libjpeg_build.resolve()/"libjpeg.a", ROOT),
                "adapter":"ports/ffmpeg/mjpeg/four_component_fixture.c"}
        if args.cjpeg:
            report["independent_cjpeg"]={"program":os.path.relpath(args.cjpeg.resolve(),ROOT),
                "version":subprocess.run([args.cjpeg,"-version"],capture_output=True,text=True,check=True).stderr.strip(),
                "source_revision":LIBJPEG}
        if args.sanitized_cli:
            report["cli"]["asan_ubsan_program"] = os.path.relpath(args.sanitized_cli.resolve(), ROOT)
        if args.report:
            args.report.write_text(json.dumps(report, indent=2)+"\n")
        print(f"{len(records)} JPEG frames, {len(refusals)} refusals, stock maximum sample difference "
              f"{max(r['stock_pixels']['max_abs'] for r in records)}")


if __name__ == "__main__":
    main()
