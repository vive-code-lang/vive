"""Check FLAC subframes against constructed RFC 9639 vectors and a pinned FFmpeg encoder."""

import argparse
import json
import os
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from fixtures import verify_reference
from reference import CACHE, ROOT

WRAPPER = """
proc inspect_subframe in src:bytes dst:mutbytes start:word count:word bps:word capacity:word end_pos?:word ok = end_pos err =
  locals samples:owner cur:word i:word value:word at:word k:word byte:word flag:word
  owner.new samples capacity else failed
  lt count capacity -> mark parse
mark:
  owner.store samples count 0x5512ab else broken
parse:
  set cur start
  call flac_subframe src cur count bps samples -> decoded refused
decoded:
  set flag 1
  jump guard
refused:
  eq cur start else broken
  set flag 0
guard:
  lt count capacity -> tail status
tail:
  owner.load value samples count else broken
  eq value 0x5512ab else broken
  drop value
status:
  eq flag 0 -> invalid copy
copy:
  set i 0
  set at 0
sample:
  lt i count -> load done
load:
  owner.load value samples i else broken
  set k 0
write:
  and byte value 255
  bytes.store dst at byte else broken
  shr value value 8
  add at at 1
  add k k 1
  lt k 8 -> write next
next:
  drop value
  add i i 1
  jump sample
done:
  drop samples
  set end_pos cur
  return ok
invalid:
  drop samples
failed:
  return err
broken:
  fault
end
"""

DRIVER = r"""
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
bool vive_inspect_subframe(const uint8_t*,size_t,uint8_t*,size_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t*);
static int deny, attempts;
void *test_calloc(size_t n,size_t w) { return attempts++==deny ? NULL : calloc(n,w); }
int main(int argc,char **argv) {
    if(argc!=7) return 2;
    size_t n=strtoull(argv[1],0,10), count=strtoull(argv[3],0,10), cap=strtoull(argv[5],0,10);
    uint64_t start=strtoull(argv[2],0,10), bps=strtoull(argv[4],0,10), at=UINT64_MAX;
    deny=atoi(argv[6]);
    size_t bytes=count*8;
    uint8_t *src=malloc(n?n:1), *out=malloc(bytes+2);
    memset(out,0xac,bytes+2);
    if(fread(src,1,n,stdin)!=n) return 2;
    bool ok=vive_inspect_subframe(src,n,out+1,bytes,start,count,bps,cap,&at);
    if(out[0]!=0xac || out[bytes+1]!=0xac || (!ok && at!=UINT64_MAX)) return 3;
    if(!ok) for(size_t i=1;i<=bytes;i++) if(out[i]!=0xac) return 4;
    printf("%d %llu\n", ok,(unsigned long long)at);
    if(ok && fwrite(out+1,1,bytes,stdout)!=bytes) return 2;
    free(src);free(out);return 0;
}
"""


class Bits:
    def __init__(self, prefix=0):
        self.text = "0" * prefix

    def put(self, value, width):
        if width:
            self.text += f"{value & ((1 << width) - 1):0{width}b}"

    def unary(self, zeroes):
        self.text += "0" * zeroes + "1"

    def packet(self):
        s = self.text + "0" * (-len(self.text) % 8)
        return bytes(int(s[i:i + 8], 2) for i in range(0, len(s), 8))

    def head(self, kind, wasted):
        self.put(kind * 2 + (wasted != 0), 8)
        if wasted:
            self.unary(wasted - 1)


def run(*args, data=None):
    return subprocess.run(args, input=data, stdout=subprocess.PIPE, check=True).stdout


def build(tmp, native, cc, sanitize):
    wrapper = tmp / "wrapper.vive"
    imp = os.path.relpath(HERE / "flac_subframe.vive", tmp)
    wrapper.write_text(f"import {imp}\n" + WRAPPER)
    src, driver, hooks, exe = (tmp / f for f in ("subframe.c", "driver.c", "hooks.h", "check"))
    src.write_bytes(run(native, "export", wrapper, "inspect_subframe", "vive_inspect_subframe"))
    driver.write_text(DRIVER)
    hooks.write_text("#include <stddef.h>\nvoid *test_calloc(size_t,size_t);\n#define VV_CALLOC test_calloc\n")
    flags = ["-fsanitize=address,undefined", "-fno-omit-frame-pointer"] if sanitize else []
    run(cc, "-std=c11", "-O2", *flags, "-I", ROOT / "core/runtime", "-include", hooks,
        src, driver, "-o", exe)
    return exe


def probe(exe, data, start, count, bps, *, cap=None, deny=-1):
    cap = count + 1 if cap is None else cap
    raw = run(exe, str(len(data)), str(start), str(count), str(bps), str(cap), str(deny), data=data)
    header, decoded = raw.split(b"\n", 1)
    ok, pos = map(int, header.split())
    return bool(ok), pos, [v for v, in struct.iter_unpack("<q", decoded)]


FIXED = [[], [1], [2, -1], [3, -3, 1], [4, -6, 4, -1]]


def prediction(samples, i, coeffs, shift):
    return sum(c * samples[i - j - 1] for j, c in enumerate(coeffs)) >> shift


def predictive(bits, xs, width, coeffs, *, fixed, wasted=0, precision=8, shift=0, method=0, params=(3,)):
    order = len(coeffs)
    bits.head((8 if fixed else 31) + order, wasted)
    for v in xs[:order]:
        bits.put(v, width - wasted)
    if not fixed:
        bits.put(precision - 1, 4)
        bits.put(shift, 5)
        for v in coeffs:
            bits.put(v, precision)
    bits.put(method, 2)
    bits.put(len(params).bit_length() - 1, 4)
    step = len(xs) // len(params)
    for p, param in enumerate(params):
        residuals = [xs[i] - prediction(xs, i, coeffs, shift)
                     for i in range(max(order, p * step), (p + 1) * step)]
        if isinstance(param, tuple):
            width = param[0]
            bits.put((1 << (4 + method)) - 1, 4 + method)
            bits.put(width, 5)
            for r in residuals:
                assert -(1 << (width - 1)) <= r < (1 << (width - 1)) if width else r == 0
                bits.put(r, width)
        else:
            bits.put(param, 4 + method)
            for r in residuals:
                folded = 2 * r if r >= 0 else -2 * r - 1
                bits.unary(folded >> param)
                bits.put(folded, param)


def vectors(exe):
    valid, refused = 0, 0

    def good(b, start, samples, bps):
        nonlocal valid
        got = probe(exe, b.packet(), start, len(samples), bps)
        assert got == (True, len(b.text), samples), (valid, got, samples)
        valid += 1

    def reject(data, start=0, count=8, width=16, **kwargs):
        nonlocal refused
        assert not probe(exe, data, start, count, width, **kwargs)[0], (refused, data, kwargs)
        refused += 1

    for width in (8, 16, 17, 24, 25, 32, 33):
        b = Bits(5); b.head(0, 3); b.put(-7, width - 3)
        good(b, 5, [-56] * 19, width)
        low, high = -(1 << (width - 1)), (1 << (width - 1)) - 1
        b = Bits(1); b.head(1, 0)
        for x in (low, high, -1, 0, 1):
            b.put(x, width)
        good(b, 1, [low, high, -1, 0, 1], width)
    # Exercise signed prediction at the 33-bit stereo side-channel extrema
    # for each implementation of the LPC dot product.
    for order in (1, 8, 9, 32):
        coeffs = [-16383] * order
        for sign in (-1, 1):
            xs = [sign * ((1 << 32) - 77) * (-1 if i % 2 else 1) for i in range(order)]
            xs += [prediction(xs, order, coeffs, 15)]
            b = Bits(); predictive(b, xs, 33, coeffs, fixed=False, precision=15, shift=15, params=((0,),))
            good(b, 0, xs, 33)
    b = Bits(); b.head(1, 15); b.put(-1, 1); b.put(0, 1)
    good(b, 0, [-32768, 0], 16)

    for order, coeffs in enumerate(FIXED):
        for method, params in ((0, (1, (10,), 4, 6)), (1, (15, 22, (10,), 30))):
            xs = [(i * 13 % 37) - 18 for i in range(64)]
            b = Bits(3)
            predictive(b, xs, 17, coeffs, fixed=True, wasted=2, method=method, params=params)
            good(b, 3, [v << 2 for v in xs], 17)
        b = Bits(); xs = [0] * 64
        predictive(b, xs, 16, coeffs, fixed=True, params=((0,), (0,)))
        good(b, 0, xs, 16)

    # FFmpeg can emit a first partition consumed entirely by the warm-up.
    # The partition parameter and any escape width are still present.
    xs = [-3, 5, 4, -1, 0, 9, -2, -1]
    for params in ((2, 3, 4, 5), ((7,), 3, 4, 5)):
        b = Bits(); predictive(b, xs, 16, FIXED[2], fixed=True, params=params)
        good(b, 0, xs, 16)
    for param in (4, (0,)):
        b = Bits(); predictive(b, xs[:2], 16, FIXED[2], fixed=True, params=(param,))
        good(b, 0, xs[:2], 16)
    b = Bits(6); b.head(10, 0)
    for x in xs[:2]:
        b.put(x, 16)
    b.put(0, 2); b.put(0, 4); b.put(15, 4)
    reject(b.packet(), start=6, count=2)  # missing escape width for an empty partition

    for order in range(1, 33):
        xs = [(i * 11 % 59) - 30 for i in range(66)]
        coeffs = ([3, -2, -1, 0] * 8)[:order]
        b = Bits(7)
        predictive(b, xs, 16, coeffs, fixed=False, precision=3, shift=2, method=1, params=(3, 25))
        good(b, 7, xs, 16)

    # The predictor is exactly +2^31. The legal residual -2^31+1 reconstructs
    # 1; the forbidden residual -2^31 would reconstruct an otherwise valid 0.
    for last in (1, 0):
        xs = [-65536, -65536, last]
        b = Bits()
        predictive(b, xs, 17, [-16384, -16384], fixed=False, precision=15, method=1, params=(30,))
        if last:
            good(b, 0, xs, 17)
            reject(b.packet(), count=3, width=17, deny=1)
            reject(b.packet()[:-1], count=3, width=17)
        else:
            reject(b.packet(), count=3, width=17)
    xs = [65535, 65535, 123]
    b = Bits(); predictive(b, xs, 17, [4096, -2048], fixed=False, precision=15, params=((31,),))
    good(b, 0, xs, 17)
    xs = [-65536, -65536, -65536, -1]
    b = Bits(); predictive(b, xs, 17, [16383, 16383, 2], fixed=False, precision=15,
                          method=1, params=(30,))
    good(b, 0, xs, 17)  # predictor = -2^31, legal residual = +2^31-1
    xs = [-2, 3, -2, 0, 1, -1]
    b = Bits(); predictive(b, xs, 16, [-1], fixed=False, precision=1)
    good(b, 0, xs, 16)
    xs = [32767, 32768]
    for fixed in (False, True):
        b = Bits(); predictive(b, xs, 16, [1], fixed=fixed, precision=2)
        reject(b.packet(), count=2)

    for reserved in (2, 7, 13, 31, 64):
        reject(bytes([reserved << 1]) + bytes(30))
    reject(b"\x01\0\0\x80")
    reject(b"\x01\0\0\0")
    reject(b"\x01" + bytes(8192))
    b = Bits(); b.head(8, 0); b.put(1, 2); b.put(0, 4); b.put(30, 5)
    reject(b.packet() + bytes(8192))  # max unary prefix is three zeroes
    reject(b"\0\0\0", start=0xffffffffffffffff)
    reject(b"\0\0\0", count=0)
    reject(b"\0\0\0", count=65536, cap=0)
    reject(b"\0\0\0", width=34)
    reject(b"\0\0\0", cap=7)
    for method, partition, count, order in ((2, 0, 8, 0), (3, 0, 8, 0), (0, 1, 9, 0), (1, 1, 4, 3)):
        b = Bits(); b.head(8 + order, 0)
        for _ in range(order): b.put(0, 16)
        b.put(method, 2); b.put(partition, 4)
        reject(b.packet() + bytes(16), count=count)
    for prec, shift in ((15, 0), (0, -1)):
        b = Bits(); b.head(32, 0); b.put(-3, 16); b.put(prec, 4); b.put(shift, 5)
        reject(b.packet() + bytes(16))
    b = Bits(); b.head(1, 0)
    for _ in range(8): b.put(321, 16)
    for end in range(len(b.packet())):
        reject(b.packet()[:end])
    return valid, refused


def real(exe, ffmpeg, ffprobe, tmp):
    verify_reference(ffmpeg)
    frames, forms = 0, set()
    for channels in (1, 2):
        modes = [(0, None), (5, None), (12, None)] if channels == 1 else [
            (0, "left_side"), (5, "right_side"), (12, "mid_side"), (5, "indep")]
        for level, mode in modes:
            data = bytearray()
            for i in range(7000):
                value = (i * 33 % 20000) - 10000
                for c in range(channels):
                    data.extend(struct.pack("<h", value + (c * (i % 31 - 16))))
            encoded = tmp / f"audio-{channels}-{level}-{mode}.flac"
            run(ffmpeg, "-v", "error", "-y", "-f", "s16le", "-ar", "44100", "-ac", str(channels),
                "-i", "pipe:0", "-compression_level", str(level), "-c:a", "flac",
                *(["-ch_mode", mode] if mode else []), encoded, data=data)
            stock = run(ffmpeg, "-v", "error", "-i", encoded, "-f", "s16le", "-c:a", "pcm_s16le", "pipe:1")
            assert stock == data
            meta = json.loads(run(ffprobe, "-v", "error", "-show_frames", "-show_entries",
                                  "frame=pkt_pos,pkt_size,nb_samples", "-of", "json", encoded))
            encoded_data = encoded.read_bytes(); consumed = 0
            for frame in meta["frames"]:
                pos, size, count = (int(frame[k]) for k in ("pkt_pos", "pkt_size", "nb_samples"))
                packet = encoded_data[pos:pos + size]
                # Skip the variable-length coded frame number, optional block
                # size/sample-rate fields and CRC8; FFprobe identifies frames.
                marker = packet[4]
                coded = 1 if marker < 128 else next(i for i in range(1, 8) if not (marker & (128 >> i)))
                start = 8 * (4 + coded + {6: 1, 7: 2}.get(packet[2] >> 4, 0)
                             + {12: 1, 13: 2, 14: 2}.get(packet[2] & 15, 0) + 1)
                assignment = packet[3] >> 4
                if mode:
                    assert assignment == {"indep": 1, "left_side": 8, "right_side": 9, "mid_side": 10}[mode]
                sequence = [x for x, in struct.iter_unpack("<h", stock[consumed:consumed + 2 * channels * count])]
                consumed += 2 * channels * count
                planes = [sequence[c::channels] for c in range(channels)]
                depths = [16] * channels
                if assignment >= 8:
                    left, right = planes
                    side = [l - r for l, r in zip(left, right)]
                    if assignment == 8: planes, depths = [left, side], [16, 17]
                    elif assignment == 9: planes, depths = [side, right], [17, 16]
                    else: planes, depths = [[(l + r) >> 1 for l, r in zip(left, right)], side], [16, 17]
                for values, width in zip(planes, depths):
                    head = (int.from_bytes(packet[start // 8:start // 8 + 2], "big") >> (8 - start % 8)) & 255
                    forms.add(head >> 1)
                    ok, start, output = probe(exe, packet, start, count, width)
                    assert ok and output == values, (channels, level, frames, assignment, head >> 1)
                assert (start + 7) // 8 == len(packet) - 2
                frames += 1
            assert consumed == len(stock)
    return frames, sorted(forms)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--reference", type=Path, default=CACHE / "build/ffmpeg")
    ap.add_argument("--ffprobe", type=Path)
    ap.add_argument("--native-c", type=Path, default=ROOT / "core/.lake/build/bin/nativeC")
    ap.add_argument("--cc", default=os.environ.get("CC", "cc"))
    ap.add_argument("--sanitize", action="store_true")
    ap.add_argument("--vectors-only", action="store_true")
    args = ap.parse_args()
    with tempfile.TemporaryDirectory(prefix="vive-flac-subframe-") as directory:
        tmp = Path(directory).resolve(); exe = build(tmp, args.native_c.resolve(), args.cc, args.sanitize)
        valid, refused = vectors(exe)
        print(f"FLAC subframes: {valid} constructed decodes, {refused} checked refusals")
        if not args.vectors_only:
            ff = args.reference.resolve()
            n, forms = real(exe, ff, args.ffprobe or ff.with_name("ffprobe"), tmp)
            print(f"{n} upstream-encoded frames matched exactly at levels 0/5/12; subframe types {forms}")


if __name__ == "__main__":
    main()
