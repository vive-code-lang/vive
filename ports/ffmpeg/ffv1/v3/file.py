"""Stream rawvideo to or from a single-stream FFV1 v3 AVI."""
import argparse
import ctypes as C
from fractions import Fraction
from itertools import chain
from pathlib import Path
import struct
import sys

from codec import Codec, Native

SUBSAMPLING = {"410": (2, 2), "411": (2, 0), "420": (1, 1), "422": (1, 0),
               "440": (0, 1), "444": (0, 0)}
BEGIN = C.CFUNCTYPE(C.c_bool, C.c_uint64, C.c_uint64, C.c_void_p, C.c_size_t)
PICTURE = C.CFUNCTYPE(C.c_bool, C.c_void_p, C.c_size_t)
NEXT = C.CFUNCTYPE(C.c_int, C.POINTER(C.c_void_p), C.POINTER(C.c_size_t), C.POINTER(C.c_int))


def decode_avi(native, source, output):
    codec, error = None, None

    @BEGIN
    def begin(w, h, p, n):
        nonlocal codec, error
        try:
            codec = Codec(native, w, h, C.string_at(p, n))
            return True
        except (ValueError, MemoryError) as exc:
            error = exc
            return False

    @PICTURE
    def picture(p, n):
        nonlocal error
        try:
            pixels, _ = codec.decode(C.string_at(p, n))
            output.write(pixels)
            output.flush()
            return True
        except (ValueError, MemoryError, OSError) as exc:
            error = exc
            return False

    fn = native.lib.ffv3_avi_decode
    fn.argtypes, fn.restype = [C.c_int, BEGIN, PICTURE], C.c_char_p
    status = fn(source.fileno(), begin, picture)
    if error is not None:
        raise error
    if status:
        raise ValueError(status.decode())


def write_avi(native, codec, output, rate, packets):
    packets = iter(packets)
    first = next(packets, None)
    if first is None:
        raise ValueError("no raw frames")
    packets = chain((first,), packets)
    avih = struct.pack("<14I", round(1_000_000 / rate), 0, 0, 0, 0, 0, 1, 0,
                       codec.width, codec.height, 0, 0, 0, 0)
    strh = struct.pack("<4s4sIHH8I4h", b"vids", b"FFV1", 0, 0, 0, 0, rate.denominator, rate.numerator,
                       0, 0, 0, 0xffffffff, 0, 0, 0, codec.width, codec.height)
    fmt = struct.pack("<IiiHH4sIiiII", 40 + len(codec.extra), codec.width, codec.height, 1, 24,
                      b"FFV1", codec.framesize(), 0, 0, 0, 0) + codec.extra
    error, loan = None, None

    @NEXT
    def get_packet(p, size, flag):
        nonlocal loan, error
        try:
            item = next(packets, None)
            if item is None:
                return 0
            data, key = item
            loan = C.c_char_p(data)
            p[0], size[0], flag[0] = C.cast(loan, C.c_void_p), len(data), key
            return 1
        except (ValueError, MemoryError, OSError) as exc:
            error = exc
            return -1

    fn = native.lib.ffv3_avi_write
    fn.argtypes = [C.c_int, C.c_void_p, C.c_void_p, C.c_void_p, C.c_size_t, C.c_uint, C.c_uint, NEXT]
    fn.restype = C.c_char_p
    status = fn(output.fileno(), avih, strh, fmt, len(fmt), rate.denominator, rate.numerator, get_packet)
    if error is not None:
        raise error
    if status:
        raise ValueError(status.decode())


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--library", required=True, type=Path)
    ops = p.add_subparsers(dest="op", required=True)
    enc = ops.add_parser("encode")
    enc.add_argument("--width", type=int, required=True)
    enc.add_argument("--height", type=int, required=True)
    enc.add_argument("--subsampling", choices=SUBSAMPLING, default="420")
    enc.add_argument("--depth", type=int, choices=(8, 9, 10, 12, 14, 16), default=8)
    enc.add_argument("--alpha", action="store_true")
    enc.add_argument("--coder", choices=("rice", "range_def", "range_tab"), default="rice")
    enc.add_argument("--grid", type=int, nargs=2, default=(1, 1), metavar=("COLUMNS", "ROWS"))
    enc.add_argument("--context", type=int, choices=(0, 1), default=0)
    enc.add_argument("--crc", type=int, choices=(0, 1), default=1)
    enc.add_argument("--rate", type=Fraction, default=Fraction(25))
    enc.add_argument("--gop", type=int, default=12)
    enc.add_argument("--sar", type=Fraction, default=Fraction(0))
    enc.add_argument("--field-order", choices=("tff", "bff", "progressive"), default="progressive")
    ops.add_parser("decode")
    args = p.parse_args()
    try:
        native = Native(args.library)
        if args.op == "decode":
            decode_avi(native, sys.stdin.buffer, sys.stdout.buffer)
        else:
            if args.gop < 1 or args.rate <= 0 or args.sar < 0:
                raise ValueError("invalid frame rate, sample aspect ratio or GOP")
            codec = Codec(native, args.width, args.height, depth=args.depth, shifts=SUBSAMPLING[args.subsampling],
                          coder=("rice", "range_def", "range_tab").index(args.coder), grid=args.grid,
                          ec=args.crc, intra=int(args.gop == 1), alpha=args.alpha)
            size = codec.framesize()
            def packets():
                frame = 0
                while pixels := sys.stdin.buffer.read(size):
                    key = int(frame % args.gop == 0)
                    yield codec.encode(pixels, key, args.context, (args.sar.numerator, args.sar.denominator),
                                       ("tff", "bff", "progressive").index(args.field_order) + 1), key
                    frame += 1
            write_avi(native, codec, sys.stdout.buffer, args.rate, packets())
    except (ValueError, MemoryError, OSError, struct.error) as exc:
        p.exit(1, str(exc) + "\n")


if __name__ == "__main__":
    main()
