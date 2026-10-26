"""Compare checked PAM packets and raw pixels with the pinned stock FFmpeg."""
import argparse
import ctypes as ct
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
STOCK_PIN = "239f2c733de417201d7ad3b3b8b0d9b63285b2b1"
WORD = ct.c_uint64
RESULT = ct.POINTER(WORD)
VIEW = [ct.c_void_p, ct.c_size_t]
SENTINEL = 0xDAC0FFEE
TYPES = ("GRAYSCALE", "GRAYSCALE_ALPHA", "RGB", "RGB_ALPHA")
FORMATS = (("gray", "ya8", "rgb24", "rgba"), ("gray16be", "ya16be", "rgb48be", "rgba64be"))


def fmt(d, m):
    return "monob" if (d, m) == (1, 1) else FORMATS[m >= 256][d - 1]


def header(w, h, d, m, tuple_type=None):
    if tuple_type is None:
        tuple_type = "BLACKANDWHITE" if (d, m) == (1, 1) else TYPES[d - 1]
    return (f"P7\nWIDTH {w}\nHEIGHT {h}\nDEPTH {d}\nMAXVAL {m}\n"
            f"TUPLTYPE {tuple_type}\nENDHDR\n").encode()


def wire(values, maximum):
    width = 1 + (maximum >= 256)
    return b"".join(x.to_bytes(width, "big") for x in values)


def raster(w, h, d, m, values):
    if (d, m) == (1, 1):
        # Each row starts in a fresh byte. Zero-pad the last byte on the right.
        rows = [values[y*w:(y+1)*w] for y in range(h)]
        return b"".join(int("".join(map(str, row[x:x+8])).ljust(8, "0"), 2).to_bytes(1, "big")
                        for row in rows for x in range(0, w, 8))
    bits = 16 if m > 255 else 8
    full = 2**bits - 1
    if m == full or (bits == 8 and d in (2, 4)):
        return wire(values, m)
    fractional = bits - 1
    factor = ((full << fractional) + m // 2) // m
    return wire([((v*factor + (1 << (fractional - 1))) >> fractional) & full for v in values], m)


def samples(count, maximum):
    landmarks = [0, maximum, maximum//2, 1, maximum-1, min(35, maximum), min(10, maximum)]
    return (landmarks + [((i*7919 + 89) % (maximum + 1)) for i in range(count)])[:count]


class Checked:
    def __init__(self, compiler, cc, build):
        sources = []
        for op in ("info", "decode", "encode"):
            name = "pam_" + op
            src = build / (name + ".c")
            with src.open("wb") as out:
                subprocess.run([compiler, "export", HERE / "pam.vive", name, "vive_" + name],
                               stdout=out, check=True)
            sources.append(src)
        runtime = compiler.parents[3] / "runtime"
        library = build / "pam.so"
        subprocess.run([cc, "-std=c11", "-O2", "-shared", "-fPIC", "-I", runtime, *sources,
                        "-o", library], check=True)
        lib = ct.CDLL(str(library))
        self.info = lib.vive_pam_info
        self.decode = lib.vive_pam_decode
        self.encode = lib.vive_pam_encode
        for fn, args in ((self.info, VIEW + [RESULT]*7), (self.decode, VIEW*2 + [RESULT]),
                         (self.encode, VIEW*2 + [WORD]*4 + [RESULT])):
            fn.argtypes = args
            fn.restype = ct.c_bool

    def metadata(self, packet, valid=True):
        words = [WORD(SENTINEL) for _ in range(7)]
        assert self.info(packet, len(packet), *(ct.byref(w) for w in words)) == valid
        values = [w.value for w in words]
        if not valid:
            assert values == [SENTINEL]*7
        return values

    @staticmethod
    def transform(fn, data, capacity, *args, valid=True):
        dest = (ct.c_ubyte * (16 + capacity))(*([0xA5] * (16 + capacity)))
        out = WORD(SENTINEL)
        assert fn(data, len(data), ct.byref(dest, 8), capacity, *args, ct.byref(out)) == valid
        assert bytes(dest[:8]) == bytes(dest[-8:]) == b"\xa5"*8
        if not valid:
            assert out.value == SENTINEL
            return None
        assert out.value <= capacity
        return bytes(dest[8:8+out.value])


class Stock:
    def __init__(self, directory, work):
        self.ffmpeg = directory / "ffmpeg"
        self.ffprobe = directory / "ffprobe"
        self.version = subprocess.check_output([self.ffmpeg, "-version"], text=True).splitlines()[0]
        assert self.version.startswith("ffmpeg version 8.1.1 ")
        self.path = work / "input.pam"

    def run(self, *args, data=None):
        return subprocess.run([self.ffmpeg, "-v", "error", "-xerror", *args],
                              capture_output=True, input=data, timeout=10)

    def decode(self, packet, pixel_format):
        self.path.write_bytes(packet)
        return self.run("-f", "image2", "-c:v", "pam", "-i", self.path, "-frames:v", "1",
                        "-pix_fmt", pixel_format, "-f", "rawvideo", "pipe:1")

    def metadata(self):
        fields = subprocess.check_output([self.ffprobe, "-v", "error", "-select_streams", "v:0",
            "-show_entries", "stream=width,height,pix_fmt", "-of", "json", self.path])
        return json.loads(fields)["streams"][0]

    def encode(self, raw, w, h, pixel_format):
        result = self.run("-f", "rawvideo", "-pixel_format", pixel_format, "-video_size", f"{w}x{h}",
                          "-i", "pipe:0", "-frames:v", "1", "-c:v", "pam",
                          "-f", "image2pipe", "pipe:1", data=raw)
        result.check_returncode()
        return result.stdout


def frame(c, stock, w, h, d, m, tuple_type=None):
    values = samples(w*h*d, m)
    head = header(w, h, d, m, tuple_type)
    payload = wire(values, m)
    pixels = raster(w, h, d, m, values)
    packet = head + payload
    expected = [w, h, d, m, len(head), len(pixels), len(packet)]
    assert c.metadata(packet + packet) == expected
    assert c.transform(c.decode, packet + packet, len(pixels)) == pixels
    reference = stock.decode(packet, fmt(d, m))
    reference.check_returncode()
    assert reference.stdout == pixels, (w, h, d, m, reference.stdout.hex(), pixels.hex())
    native = fmt(d, m)
    if m >= 256 and sys.byteorder == "little":
        native = native[:-2] + "le"
    assert stock.metadata() == {"width": w, "height": h, "pix_fmt": native}
    c.transform(c.decode, packet, len(pixels)-1, valid=False)
    encodes = m in (255, 65535) or (d, m) == (1, 1)
    if encodes:
        # The public input may contain nonzero, insignificant tail bits on every monob row.
        source = bytearray(pixels)
        if (d, m) == (1, 1) and w % 8:
            stride = (w + 7)//8
            for y in range(h):
                source[(y+1)*stride - 1] |= (1 << (8-w%8)) - 1
        source = bytes(source)
        assert c.transform(c.encode, source, len(packet), w, h, d, m) == packet
        assert stock.encode(source, w, h, fmt(d, m)) == packet
        c.transform(c.encode, source, len(packet)-1, w, h, d, m, valid=False)
        c.transform(c.encode, source[:-1], len(packet), w, h, d, m, valid=False)
    return {"dimensions": [w, h], "depth": d, "maxval": m, "layout": fmt(d, m),
            "packet_bytes": len(packet), "raw_bytes": len(pixels), "stock_layout": native,
            "stock_encode": encodes}


def boundaries(c, stock):
    base = header(2, 1, 1, 255)
    reordered = (b"P7\n# dimensions follow\nTUPLTYPE GRAYSCALE\n\nDEPTH 1\n"
                 b"MAXVAL 255\nHEIGHT 1\nWIDTH 2\nENDHDR\n")
    forms = {
        "standard": base, "comments-and-order": reordered,
        "legacy-tuple-key": base.replace(b"TUPLTYPE", b"TUPLETYPE"),
        "header-vt-ff": base.replace(b"WIDTH 2", b"WIDTH\x0b2\x0c"),
        "comment-cr": base.replace(b"WIDTH 2", b"# text\rWIDTH 2"),
        "adjacent-value-comment": base.replace(b"WIDTH 2", b"WIDTH 2# size"),
        "trailing-endhdr-spaces": base[:-1] + b"  \n",
        "crlf": base.replace(b"\n", b"\r\n"),
        "endhdr-inline-comment": base[:-1] + b" # end\n",
        "endhdr-adjacent-comment": base[:-1] + b"# end\n",
    }
    rows = {}
    for name, form in forms.items():
        payload = b"^!"
        packet = form + payload
        assert c.metadata(packet) == [2, 1, 1, 255, len(form), 2, len(packet)], name
        assert c.transform(c.decode, packet, 2) == payload, name
        ref = stock.decode(packet, "gray")
        if name in ("standard", "comments-and-order", "legacy-tuple-key"):
            assert ref.returncode == 0 and ref.stdout == payload
        rows[name] = {"stock_exit": ref.returncode, "stock_pixels": ref.stdout.hex(),
                      "vive_pixels": payload.hex()}
    for lead in (0, 9, 10, 11, 12, 13, 32, 35, 255):
        raw = bytes((lead, 33))
        packet = base + raw
        assert c.transform(c.decode, packet, 2) == raw
        ref = stock.decode(packet, "gray")
        assert ref.returncode == 0 and ref.stdout == raw
    return rows


def refusals(c, stock):
    base = header(3, 2, 1, 255)
    packet = base + b"\x00\x01\x02\x03\x04\x05"
    wrong = {
        "empty": b"", "truncated-magic": b"P7", "wrong-magic": packet[1:],
        "nul-prefixed-key": packet.replace(b"WIDTH", b"\x00WIDTH"),
        "no-endhdr": packet.replace(b"ENDHDR", b"NOEND"),
        "missing-tuple": packet.replace(b"TUPLTYPE GRAYSCALE\n", b""),
        "missing-height": packet.replace(b"HEIGHT 2\n", b""),
        "zero-width": packet.replace(b"WIDTH 3", b"WIDTH 0"),
        "negative-width": packet.replace(b"WIDTH 3", b"WIDTH -3"),
        "oversize-dimension": packet.replace(b"WIDTH 3", b"WIDTH 2147483647"),
        "decimal-overflow": packet.replace(b"WIDTH 3", b"WIDTH 2147483648"),
        "maxval-zero": packet.replace(b"MAXVAL 255", b"MAXVAL 0"),
        "maxval-over": packet.replace(b"MAXVAL 255", b"MAXVAL 65536"),
        "depth-over": packet.replace(b"DEPTH 1", b"DEPTH 5"),
        "missing-raster": base, "short-gray": packet[:-1],
        "short-mono-row": header(9, 2, 1, 1) + b"\1"*17,
        "short-word": header(2, 1, 4, 1023) + b"\0"*15,
    }
    differing = {
        "duplicate-width": packet.replace(b"WIDTH 3", b"WIDTH 3\nWIDTH 3"),
        "numeric-suffix": packet.replace(b"WIDTH 3", b"WIDTH 3x"),
        "value-on-next-line": packet.replace(b"WIDTH 3", b"WIDTH\n3"),
        "trailing-field": packet.replace(b"WIDTH 3", b"WIDTH 3 HEIGHT 2"),
        "unknown-tuple": packet.replace(b"GRAYSCALE", b"ARBITRARY"),
        "tuple-depth-mismatch": packet.replace(b"GRAYSCALE", b"RGB"),
    }
    rows = {}
    for name, data in {**wrong, **differing}.items():
        c.metadata(data, valid=False)
        c.transform(c.decode, data, 16, valid=False)
        ref = stock.decode(data, "gray")
        if name in wrong:
            assert ref.returncode and not ref.stdout, (name, ref.returncode, ref.stdout.hex())
        rows[name] = {"stock_exit": ref.returncode, "stock_raw_bytes": len(ref.stdout),
                      "vive_info": False, "vive_decode": False}
    for d, m in [(1, 1), (1, 10), (2, 15), (3, 15), (4, 15), (1, 256), (4, 1023)]:
        head = header(1, 1, d, m)
        data = head + wire([0]*(d-1) + [m+1], m)
        assert c.metadata(data)[-1] == len(data)
        c.transform(c.decode, data, 8, valid=False)
        ref = stock.decode(data, fmt(d, m))
        rows[f"sample-exceeds-{d}-{m}"] = {"stock_exit": ref.returncode,
                "stock_raw_bytes": len(ref.stdout), "vive_info": True, "vive_decode": False}
    for args in [(0, 2, 1, 255), (2, 0, 1, 255), (2, 2, 0, 255),
                 (2, 2, 5, 255), (2, 2, 2, 1), (2, 2, 3, 127), (1, 1, 1, 65536),
                 (0xffffffffffffffff, 1, 1, 255)]:
        c.transform(c.encode, b"\0"*64, 128, *args, valid=False)
    return rows


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--native-c", type=Path, default=ROOT/"core/.lake/build/bin/nativeC")
    p.add_argument("--compiler-revision", help="Git revision of the selected compiler archive")
    p.add_argument("--stock-build", type=Path, required=True)
    p.add_argument("--cc", default=os.environ.get("CC", "cc"))
    p.add_argument("--report", type=Path)
    args = p.parse_args()
    with tempfile.TemporaryDirectory() as temp:
        work = Path(temp)
        compiler = args.native_c.resolve()
        c, stock = Checked(compiler, args.cc, work), Stock(args.stock_build.resolve(), work)
        cases = [frame(c, stock, 7, 3, d, m) for d in range(1, 5)
                 for m in (1, 15, 127, 254, 255, 256, 1023, 4095, 65534, 65535)]
        cases += [frame(c, stock, w, 3, 1, 1) for w in (1, 8, 9, 17)]
        cases.append(frame(c, stock, 3, 2, 2, 1, "BLACKANDWHITE_ALPHA"))
        cases.append(frame(c, stock, 1, 1, 4, 65535))
        report = {"stock_revision": STOCK_PIN, "stock_banner": stock.version,
                  "native_c": os.path.relpath(compiler, ROOT),
                  "compiler_revision": args.compiler_revision,
                  "cc": subprocess.check_output([args.cc, "--version"], text=True).splitlines()[0],
                  "stock_build": os.path.relpath(args.stock_build.resolve(), ROOT),
                  "codec": "ports/ffmpeg/pam/pam.vive", "scanner": "ports/ffmpeg/pnm/text.vive",
                  "frames": cases, "header_boundaries": boundaries(c, stock),
                  "first_raster_byte": [0, 9, 10, 11, 12, 13, 32, 35, 255],
                  "refusals": refusals(c, stock), "invalid_encode_arguments": 8}
        if args.report:
            args.report.write_text(json.dumps(report, indent=2) + "\n")
        print(f"{len(cases)} stock-decoded cases, {sum(x['stock_encode'] for x in cases)} "
              f"stock-encoded packets, {len(report['header_boundaries'])} header forms, "
              f"{len(report['refusals'])} malformed inputs, 8 invalid encoder arguments")


if __name__ == "__main__":
    main()
