"""Independently authored Netpbm pixels and wire representations for the P1–P6 oracle."""
from dataclasses import dataclass
from textwrap import wrap


def mono_rows(values, width, height, tails=()):
    out = bytearray()
    for y in range(height):
        row = bytearray((width + 7) // 8)
        for x in range(width):
            row[x // 8] |= values[y * width + x] << (7 - (x & 7))
        if tails and width % 8:
            row[-1] |= tails[y] & ((1 << (8 - width % 8)) - 1)
        out.extend(row)
    return bytes(out)


def normalized(value, maximum, plain):
    limit = 255 if maximum < 256 else 65535
    if plain or maximum == limit:
        return (value * limit + maximum // 2) // maximum
    # FFmpeg's binary PGM/PPM decoder rounds the coefficient before the product.
    scale = 128 if maximum < 256 else 32768
    factor = (limit * scale + maximum // 2) // maximum
    return ((value * factor + scale // 2) // scale) & limit


@dataclass(frozen=True)
class Picture:
    name: str
    kind: int
    width: int
    height: int
    maximum: int
    samples: tuple
    header: bytes
    body: bytes
    stock_difference: str = ""
    stock_alternate: bytes | None = None

    @property
    def wire(self):
        return self.header + self.body

    @property
    def family(self):
        return ("pbm", "pgm", "ppm")[(self.kind - 1) % 3]

    @property
    def fmt(self):
        if self.family == "pbm":
            return "monow"
        if self.family == "pgm":
            return "gray" if self.maximum < 256 else "gray16be"
        return "rgb24" if self.maximum < 256 else "rgb48be"

    @property
    def bits(self):
        return 1 if self.family == "pbm" else (8 if self.maximum < 256 else 16)

    @property
    def pixels(self):
        if self.kind == 4:
            return self.body
        if self.kind == 1:
            return mono_rows(self.samples, self.width, self.height)
        width = self.bits // 8
        return b"".join(normalized(v, self.maximum, self.kind <= 3).to_bytes(width, "big") for v in self.samples)

    @property
    def binary_encoding(self):
        kind = 4 + (self.kind - 1) % 3
        return make_header(kind, self.width, self.height, (1 << self.bits) - 1) + self.pixels


def make_header(kind, width, height, maximum):
    out = f"P{kind}\n{width} {height}\n".encode()
    return out if kind in (1, 4) else out + f"{maximum}\n".encode()


def make(name, kind, width, height, maximum, samples, *, header=None, body=None, tails=(),
         difference="", alternate=None):
    samples = tuple(samples)
    channels = 3 if kind in (3, 6) else 1
    assert len(samples) == width * height * channels and all(0 <= v <= maximum for v in samples)
    if body is None:
        if kind == 4:
            body = mono_rows(samples, width, height, tails)
        elif kind < 4:
            body = ("\n".join(wrap(" ".join(map(str,samples)), width=68)) + "\n").encode()
        else:
            step = 1 if maximum < 256 else 2
            body = b"".join(v.to_bytes(step, "big") for v in samples)
    return Picture(name, kind, width, height, maximum, samples,
                   make_header(kind, width, height, maximum) if header is None else header,
                   body, difference, alternate)


def pictures():
    out = []
    for width in (1, 7, 8, 9, 15, 16, 17, 31, 32, 33):
        bits = [(x * 3 + y * 7 + x // 3 + x // 8) % 2 for y in range(3) for x in range(width)]
        lines = ["".join(map(str, bits[y*width:(y+1)*width])).encode() for y in range(3)]
        out.append(make(f"p1-compact-{width}", 1, width, 3, 1, bits, body=b"\n".join(lines)+b"\n"))
        out.append(make(f"p4-tail-{width}", 4, width, 3, 1, bits, tails=(255, 85, 42)))
    for kind in (2, 3, 5, 6):
        for maximum in (1, 2, 14, 254, 255, 256, 258, 1023, 4095, 65534, 65535):
            count = 15 * (3 if kind in (3, 6) else 1)
            values = [0, maximum, 1, maximum-1, maximum//2, 7 % (maximum+1), 43 % (maximum+1)]
            values += [(i*1771 + i*i*13 + 19) % (maximum+1) for i in range(count-len(values))]
            out.append(make(f"p{kind}-max-{maximum}", kind, 5, 3, maximum, values))
        for maximum in (14, 258):
            # All values through MAXVAL represent the monochrome/RGB tie cases directly.
            channels = 3 if kind in (3, 6) else 1
            values = [v if c == 0 else (maximum-v if c == 1 else (v*7)%(maximum+1))
                      for v in range(maximum+1) for c in range(channels)]
            out.append(make(f"p{kind}-all-{maximum}", kind, maximum+1, 1, maximum, values))
    out.extend([
        make("p1-spaced", 1, 4, 2, 1, [0,1,0,0,1,0,1,1], body=b"0  1\t0 0\r1\n0\t1 1\n"),
        make("p1-raster-comment", 1, 4, 1, 1, [0,1,1,0], body=b"0# comment\n110\n"),
        make("p2-header-comments", 2, 3, 1, 255, [0,17,255],
             header=b"P2\n# width 999 ignored\n3\t# height\n1\r# max\n255\n"),
        make("p3-raster-comment", 3, 1, 1, 255, [11,22,33], body=b"11 # earth\n22\t33\n"),
        make("p2-raster-comment-digits", 2, 3, 1, 255, [1,2,3], body=b"1 # 19\n2 3\n",
             difference="stock reads the digits in a raster comment", alternate=b"\x01\x13\x02"),
        make("p3-header-six-spaces", 3, 1, 1, 255, [4,9,17], header=b"P3\v1\f1\t255\n",
             difference="stock's header scanner does not treat VT or FF as whitespace"),
        make("p2-header-comment-cr", 2, 2, 1, 255, [9,31], header=b"P2\n# text 900\r2 1\n255\n",
             difference="stock's comment scanner does not stop at CR"),
        make("p5-header-attached-comment", 5, 3, 1, 255, [2,3,4],
             header=b"P5\n3 1\n255#header note 923\n",
             difference="stock stops a header token at the first space inside the comment", alternate=b"not"),
        make("p5-every-raster-delimiter", 5, 9, 1, 255, [9,10,11,12,13,32,35,0,255]),
        make("p6-space-hash-nul", 6, 2, 1, 255, [32,35,0,9,10,13]),
        make("p5-cr-delimiter-first-lf", 5, 3, 1, 255, [10,17,34], header=b"P5\n3 1\n255\r"),
        make("p4-raster-hash", 4, 8, 1, 1, [0,0,1,0,0,0,1,1]),
        make("p4-raster-space", 4, 8, 1, 1, [0,0,1,0,0,0,0,0]),
    ])
    return out


@dataclass(frozen=True)
class Refusal:
    name: str
    wire: bytes
    header_ok: bool | None
    family: str
    fmt: str


def refusals():
    # None means the implementation may discover short raster data in info or in decode.
    return [
        Refusal("empty", b"", False, "pgm", "gray"),
        Refusal("wrong-magic", b"X5\n1 1\n255\nA", False, "pgm", "gray"),
        Refusal("p7-outside-profile", b"P7\nWIDTH 1\nHEIGHT 1\nDEPTH 1\nMAXVAL 255\nTUPLTYPE GRAYSCALE\nENDHDR\nA", False, "pam", "gray"),
        Refusal("magic-token-junk", b"P5x\n1 1\n255\nA", False, "pgm", "gray"),
        Refusal("zero-width", b"P5\n0 1\n255\nA", False, "pgm", "gray"),
        Refusal("negative-height", b"P5\n1 -1\n255\nA", False, "pgm", "gray"),
        Refusal("width-with-sign", b"P5\n+1 1\n255\nA", False, "pgm", "gray"),
        Refusal("width-token-junk", b"P5\n1x 1\n255\nA", False, "pgm", "gray"),
        Refusal("max-zero", b"P5\n2 1\n0\n\x01\x02", False, "pgm", "gray"),
        Refusal("max-too-large", b"P5\n2 1\n65536\n\x01\x02", False, "pgm", "gray"),
        Refusal("decimal-overflow", b"P5\n18446744073709551616 1\n255\nA", False, "pgm", "gray"),
        Refusal("raster-extent-overflow", b"P6\n4294967296 4294967296\n65535\nAB", False, "ppm", "rgb48be"),
        Refusal("missing-max", b"P5\n1 1\n", False, "pgm", "gray"),
        Refusal("missing-separator", b"P5\n1 1\n255", False, "pgm", "gray"),
        Refusal("unterminated-header-comment", b"P5\n# unfinished 99", False, "pgm", "gray"),
        Refusal("p4-empty-raster", b"P4\n1 1\n", False, "pbm", "monow"),
        Refusal("p4-short-tail", b"P4\n9 2\n\x81\xff\x80", None, "pbm", "monow"),
        Refusal("p5-short-word", b"P5\n2 1\n256\n\x00\x01\x00", None, "pgm", "gray16be"),
        Refusal("p6-short-blue", b"P6\n1 1\n255\n\x16\x17", None, "ppm", "rgb24"),
        Refusal("p1-digit-two", b"P1\n3 1\n0 2 1\n", True, "pbm", "monow"),
        Refusal("p2-oversample", b"P2\n2 1\n14\n7 15\n", True, "pgm", "gray"),
        Refusal("p2-negative-sample", b"P2\n2 1\n255\n2 -1\n", True, "pgm", "gray"),
        Refusal("p3-alpha-separator", b"P3\n1 1\n255\n1x2 3\n", True, "ppm", "rgb24"),
        Refusal("p2-two-samples", b"P2\n3 1\n255\n1 2\n", None, "pgm", "gray"),
        Refusal("p2-sample-overflow", b"P2\n2 1\n65535\n2 18446744073709551616\n", True, "pgm", "gray16be"),
        Refusal("p5-oversample", b"P5\n2 1\n14\n\x07\x0f", True, "pgm", "gray"),
        Refusal("p6-oversample16", b"P6\n1 1\n258\n\x00\x2b\x00\x00\x01\x03", True, "ppm", "rgb48be"),
    ]
