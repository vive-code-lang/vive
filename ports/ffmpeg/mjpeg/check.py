"""Qualify checked JPEG entropy, transform and native planes against stock FFmpeg."""
import argparse
import ctypes as ct
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import urllib.request

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from jpeg_fixtures import AC_CODES, DC_CODES, flush, make, segment

ROOT = HERE.parents[2]
UPSTREAM = "239f2c733de417201d7ad3b3b8b0d9b63285b2b1"
LIBJPEG = "4e151a4ad91001b3aa8c2ece2205c15f487ce320"
ORIENT = "219294e144531b0c01247913cb58b6f5531b5081"
EXTERNAL = {
    "testorig.jpg": f"https://raw.githubusercontent.com/libjpeg-turbo/libjpeg-turbo/{LIBJPEG}/testimages/testorig.jpg",
    "testimgint.jpg": f"https://raw.githubusercontent.com/libjpeg-turbo/libjpeg-turbo/{LIBJPEG}/testimages/testimgint.jpg",
    "Landscape_5.jpg": f"https://raw.githubusercontent.com/recurser/exif-orientation-examples/{ORIENT}/Landscape_5.jpg",
}
LAYOUT = ("gray", "yuvj444p", "yuvj422p", "yuvj420p")
WORD = ct.c_uint64
RESULT = ct.POINTER(WORD)
VIEW = [ct.c_void_p, ct.c_size_t]
SENTINEL = 0xADC0FFEE


class Codec:
    def __init__(self, compiler, cc, build):
        sources = []
        for op in ("info", "decode"):
            path = build / f"{op}.c"
            with path.open("wb") as out:
                subprocess.run([compiler, "export", HERE/"mjpeg.vive", "mjpeg_"+op, "vive_mjpeg_"+op],
                               stdout=out, check=True)
            sources.append(path)
        library = build/"mjpeg.so"
        subprocess.run([cc, "-std=c11", "-O2", "-shared", "-fPIC", "-I", compiler.parents[3]/"runtime",
                        *sources, "-o", library], check=True)
        lib = ct.CDLL(str(library))
        self.info = lib.vive_mjpeg_info
        self.decode = lib.vive_mjpeg_decode
        self.info.argtypes = VIEW + [RESULT]*4
        self.decode.argtypes = VIEW*2 + [RESULT]*2
        self.info.restype = self.decode.restype = ct.c_bool

    def metadata(self, packet, valid=True):
        out = [WORD(SENTINEL) for _ in range(4)]
        assert self.info(packet, len(packet), *(ct.byref(x) for x in out)) == valid
        result = tuple(i.value for i in out)
        if not valid:
            assert result == (SENTINEL,)*4
        return result

    def pixels(self, packet, cap, valid=True):
        buf = (ct.c_uint8 * (cap+16))()
        ct.memset(buf, 0xA5, cap+16)
        written, used = WORD(SENTINEL), WORD(SENTINEL)
        assert self.decode(packet, len(packet), ct.byref(buf, 8), cap,
                           ct.byref(written), ct.byref(used)) == valid
        assert bytes(buf[:8]) == bytes(buf[-8:]) == b"\xa5"*8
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

    def decode(self, packet, target):
        self.image.write_bytes(packet)
        return subprocess.run([self.ffmpeg, "-v", "error", "-xerror", "-noautorotate",
            "-i", self.image, "-frames:v", "1", "-pix_fmt", target, "-f", "rawvideo", "pipe:1"],
            capture_output=True, timeout=30)

    def probe(self):
        metadata = subprocess.check_output([self.ffprobe, "-v", "error", "-select_streams", "v:0",
                  "-show_entries", "stream=width,height,pix_fmt,color_range", "-of", "json", self.image])
        return json.loads(metadata)["streams"][0]

    def encode(self, target, w, h, raw, huffman, threads=1):
        return subprocess.check_output([self.ffmpeg, "-v", "error", "-f", "rawvideo",
             "-pixel_format", target, "-video_size", f"{w}x{h}", "-i", "pipe:0", "-frames:v", "1",
             "-c:v", "mjpeg", "-huffman", huffman, "-q:v", "3", "-threads", str(threads),
             "-f", "image2pipe", "pipe:1"], input=raw)


def plane_shapes(layout, w, h):
    planes = [(w, h)]
    if layout:
        planes += [((w+1)//2 if layout >= 2 else w, (h+1)//2 if layout == 3 else h)]*2
    return planes


def distances(actual, reference):
    assert len(actual) == len(reference) > 0
    hist = {}
    for a,b in zip(actual, reference):
        delta = abs(a-b)
        hist[delta] = hist.get(delta, 0) + 1
    return {"samples": len(actual), "different": len(actual) - hist.get(0, 0),
            "max_abs": max(hist), "sum_abs": sum(d*n for d,n in hist.items())}


def qualify(c, stock, name, packet, ideal=None, counts=None):
    w,h,layout,size = c.metadata(packet)
    planes = plane_shapes(layout, w, h)
    assert sum(x*y for x,y in planes) == size
    pixels, used = c.pixels(packet + b"\xff\xd8", size)
    assert used == len(packet) and pixels is not None
    ref = stock.decode(packet, LAYOUT[layout])
    assert ref.returncode == 0, (name, ref.stderr.decode())
    probe = stock.probe()
    assert (probe["width"], probe["height"], probe["pix_fmt"]) == (w, h, LAYOUT[layout])
    data = {"name": name, "stock_stream": probe, "bytes_consumed": used,
            "stock_pixels": distances(pixels, ref.stdout)}
    assert data["stock_pixels"]["max_abs"] <= 1, (name, data)
    if ideal is not None:
        data["ideal_pixels"] = distances(pixels, ideal)
        assert data["ideal_pixels"]["max_abs"] <= 1, (name, data)
        data["entropy"] = counts
    c.pixels(packet, size-1, valid=False)
    return data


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
        "twelve-bit-sof0": (src[:sof+4]+b"\x0c"+src[sof+5:], False),
        "missing-dqt": (src[:qt]+src[qt+2+int.from_bytes(src[qt+2:qt+4],"big"):], False),
        "missing-dht": (src[:ht]+src[ht+2+int.from_bytes(src[ht+2:ht+4],"big"):], False),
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
    color = color[:2] + segment(238, b"Adobe\0\x64\0\0\0\0\0") + color[2:]
    cases["explicit-adobe-rgb"] = color, False
    for data, info_valid in cases.values():
        c.metadata(data, info_valid)
        c.pixels(data, 8192, False)
    return sorted(cases)


def gate(c, stock, samples):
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
        cases.append(qualify(c, stock, name, packet, ideal, counts))
    for layout in (1,2,3):
        for strategy in ("default", "optimal"):
            w,h = (31,33) if strategy == "default" else (57,39)
            raw = b"".join(bytes((17*x + 31*y + 13*i + ((x*y*37) % 127)) % 256
                                 for y in range(ph) for x in range(pw))
                           for i,(pw,ph) in enumerate(plane_shapes(layout,w,h)))
            packet = stock.encode(LAYOUT[layout], w,h,raw,strategy)
            cases.append(qualify(c, stock, f"stock-{LAYOUT[layout]}-{strategy}", packet))
    if samples:
        for name,url in EXTERNAL.items():
            packet = (samples/name).read_bytes()
            record = qualify(c, stock, name, packet)
            record["source"] = url
            cases.append(record)
    return cases


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--native-c", type=Path, default=ROOT/"core/.lake/build/bin/nativeC")
    p.add_argument("--compiler-revision")
    p.add_argument("--stock-build", type=Path, required=True)
    p.add_argument("--cc", default=os.environ.get("CC", "cc"))
    p.add_argument("--samples", type=Path, help="directory containing the three fixed external samples")
    p.add_argument("--fetch-samples", action="store_true", help="retrieve missing pinned samples")
    p.add_argument("--report", type=Path)
    args = p.parse_args()
    if args.fetch_samples:
        if not args.samples:
            p.error("--fetch-samples requires --samples")
        args.samples.mkdir(parents=True, exist_ok=True)
        for name,url in EXTERNAL.items():
            if not (args.samples/name).exists():
                urllib.request.urlretrieve(url, args.samples/name)
    compiler = args.native_c.resolve()
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        c, stock = Codec(compiler, args.cc, work), Stock(args.stock_build.resolve(), work)
        records = gate(c, stock, args.samples)
        refusals = corrupt(c)
        report = {"native_c": os.path.relpath(compiler, ROOT), "compiler_revision": args.compiler_revision,
                  "stock_revision": UPSTREAM, "stock_banner": stock.version,
                  "cc": subprocess.check_output([args.cc, "--version"], text=True).splitlines()[0],
                  "frames": records, "refused": refusals}
        if args.report:
            args.report.write_text(json.dumps(report, indent=2)+"\n")
        print(f"{len(records)} JPEG frames, {len(refusals)} refusals, stock maximum sample difference "
              f"{max(r['stock_pixels']['max_abs'] for r in records)}")


if __name__ == "__main__":
    main()
