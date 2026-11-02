"""Check incremental native MD5 exports against RFC 1321 and FFmpeg FLAC STREAMINFO."""
import argparse
import ctypes as ct
import hashlib
import json
import os
from pathlib import Path
import random
import struct
import subprocess
import sys
import tempfile

CORE = Path(__file__).resolve().parents[2]
PORT = CORE.parent / "ports/ffmpeg"
sys.path.insert(0, str(PORT / "upstream"))
from flac_encode_check import encode, packet_sizes, profile_input, stock_decode, streaminfo
from fixtures import verify_reference
from reference import CACHE, REVISION

RFC = "https://www.rfc-editor.org/rfc/rfc1321#appendix-A.5"
VECTORS = (
    (b"", "d41d8cd98f00b204e9800998ecf8427e"),
    (b"a", "0cc175b9c0f1b6a831c399e269772661"),
    (b"abc", "900150983cd24fb0d6963f7d28e17f72"),
    (b"message digest", "f96b697d7cb7938d525a2f31aaf161d0"),
    (b"abcdefghijklmnopqrstuvwxyz", "c3fcd3d76192e4007dfb496cca67e13b"),
    (b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789", "d174ab98d277d9f5a5611c2c9f419d9f"),
    (b"1234567890" * 8, "57edf4a22be3c955ac49da2e2107b67a"),
)
STATE, DIGEST = 88, 16
WORD, PTR, LEN = ct.c_uint64, ct.c_void_p, ct.c_size_t
SENTINEL = 0x1badc0defeedface


def native_md5(native, cc, temp, *, source=None, runtime=None):
    source = source or CORE / "std/md5.vive"
    runtime = runtime or CORE / "runtime"
    units = []
    for suffix in ("init", "update", "final"):
        entry = "md5_" + suffix
        unit = temp / (entry + ".c")
        with unit.open("wb") as f:
            subprocess.run([native, "export", source, entry, "vive_" + entry], stdout=f, check=True)
        units.append(unit)
    so = temp / "md5.so"
    hook = temp / "no_alloc.h"
    hook.write_text("#include <stdlib.h>\n"
                    "static inline void *unexpected_allocation(void) { abort(); }\n"
                    "#define VV_MALLOC(n) unexpected_allocation()\n"
                    "#define VV_CALLOC(n, size) unexpected_allocation()\n"
                    "#define VV_REALLOC(p, n) unexpected_allocation()\n")
    subprocess.run([cc, "-O2", "-std=c11", "-fPIC", "-shared", "-I", runtime,
                    "-include", hook, *units, "-o", so], check=True)
    lib = ct.CDLL(str(so))
    for suffix, args in (("init", [PTR, LEN]), ("update", [PTR, LEN, PTR, LEN]), ("final", [PTR, LEN, PTR, LEN])):
        fn = getattr(lib, "vive_md5_" + suffix)
        fn.argtypes, fn.restype = [*args, ct.POINTER(WORD)], ct.c_bool
    return lib


def successful(fn, expected, *args):
    result = WORD(SENTINEL)
    assert fn(*args, ct.byref(result)), fn.__name__
    assert result.value == expected, (fn.__name__, result.value, expected)


class Stream:
    def __init__(self, lib):
        self.lib = lib
        self.storage = ct.create_string_buffer(b"~" * (STATE+2), STATE+2)
        self.ctx = ct.addressof(self.storage) + 1  # Byte spans can be unaligned.

    def digest(self, chunks):
        successful(self.lib.vive_md5_init, STATE, self.ctx, STATE)
        assert struct.unpack_from("<4IQ", self.storage, 1) == (0x67452301, 0xefcdab89, 0x98badcfe, 0x10325476, 0)
        n, tail = 0, b""
        for data in chunks:
            successful(self.lib.vive_md5_update, len(data), self.ctx, STATE, data or None, len(data))
            n += len(data)
            tail = (tail + data)[-(n % 64):] if n % 64 else b""
            assert int.from_bytes(self.storage[17:25], "little") == n
            assert self.storage[25:25+len(tail)] == tail
        out = ct.create_string_buffer(b"~" * (DIGEST+2), DIGEST+2)
        successful(self.lib.vive_md5_final, DIGEST, self.ctx, STATE, ct.addressof(out)+1, DIGEST)
        assert self.storage.raw[::STATE+1] == out.raw[::DIGEST+1] == b"~~"
        return out.raw[1:-1].hex()


def refusals(stream):
    lib, ctx, state = stream.lib, stream.ctx, stream.storage
    successful(lib.vive_md5_init, STATE, ctx, STATE)
    successful(lib.vive_md5_update, 3, ctx, STATE, b"abc", 3)
    out = ct.create_string_buffer(b"~" * DIGEST, DIGEST)
    result = WORD(SENTINEL)
    old = state.raw, out.raw, result.value
    into_state = ct.cast(ct.addressof(state) + 8, ct.POINTER(WORD))
    into_out = ct.cast(out, ct.POINTER(WORD))
    cases = [
        ("short init", lib.vive_md5_init, [ctx, STATE-1, ct.byref(result)]),
        ("short update", lib.vive_md5_update, [ctx, STATE-1, b"x", 1, ct.byref(result)]),
        ("short final state", lib.vive_md5_final, [ctx, STATE-1, out, DIGEST, ct.byref(result)]),
        ("short digest", lib.vive_md5_final, [ctx, STATE, out, DIGEST-1, ct.byref(result)]),
        ("input overlaps state", lib.vive_md5_update, [ctx, STATE, ctx+24, 3, ct.byref(result)]),
        ("digest overlaps state", lib.vive_md5_final, [ctx, STATE, ctx+48, DIGEST, ct.byref(result)]),
        ("scalar overlaps state", lib.vive_md5_init, [ctx, STATE, into_state]),
        ("scalar overlaps digest", lib.vive_md5_final, [ctx, STATE, out, DIGEST, into_out]),
    ]
    for name, fn, args in cases:
        assert not fn(*args), name
        assert (state.raw, out.raw, result.value) == old, name
    successful(lib.vive_md5_final, DIGEST, ctx, STATE, out, DIGEST)
    assert out.raw.hex() == VECTORS[2][1]
    return [name for name, _, _ in cases]


def vectors(stream):
    for data, want in VECTORS:
        assert stream.digest([data]) == want
        chunks = [data[i:i+1] for i in range(len(data))]
        assert stream.digest([b"", b"", *chunks, b""]) == want
    splits = 0
    for size in range(55, 66):
        data = bytes((i*123 + size) % 256 for i in range(size))
        want = hashlib.md5(data).hexdigest()
        for cut in range(size+1):
            assert stream.digest([data[:cut], b"", b"", data[cut:]]) == want, (size, cut)
            splits += 1
    rng = random.Random(1321)
    sizes = [119, 120, 121, 127, 128, 129, 255, 256, 257, 4096, 4097]
    sizes += [rng.randrange(32, 4096) for _ in range(24)]
    for size in sizes:
        data = rng.randbytes(size)
        chunks, i = [], 0
        while i < size:
            chunk = data[i:i+rng.randint(1, 173)]
            chunks.extend([b"", chunk])
            i += len(chunk)
        assert stream.digest(chunks) == hashlib.md5(data).hexdigest(), size
    million = stream.digest([b"a"*1000]*1000)
    assert million == "7707d6ae4e027c70eea2a935c2296f21"
    return {"rfc": RFC, "rfc_vectors": len(VECTORS), "million_a": million,
            "native_allocator": "abort at every owned allocation attempt",
            "feed_modes": ["single update", "bytewise with empty updates"],
            "padding_lengths": [55, 65], "two_piece_splits": splits, "random_chunk_seed": 1321,
            "random_chunk_messages": len(sizes)}


def media(stream, ffmpeg, temp):
    version = verify_reference(ffmpeg)
    assert "--enable-libvive" not in "\n".join(version), "use an unmodified FFmpeg encoder"
    rows = []
    for bits, channels, frames, block in [(16, 1, 0, 256), (16, 1, 1, 256), (16, 2, 769, 256),
                                          (24, 1, 65, 64), (24, 2, 787, 256)]:
        path = temp / f"{bits}-{channels}-{frames}.flac"
        pcm = profile_input(channels, frames, "texture", bits)
        proc = encode(ffmpeg, pcm, channels, 44100, block, path, bits)
        assert proc.returncode == 0, proc.stderr.decode()
        file = path.read_bytes()
        info = streaminfo(file)
        assert (info["bits"], info["channels"], info["samples"]) == (bits, channels, frames)
        assert stock_decode(ffmpeg, file, bits) == pcm
        packets = packet_sizes(ffmpeg.parent, path)
        assert len(packets) == (frames+block-1)//block
        stride = block * channels * (bits//8)
        got = stream.digest(pcm[i:i+stride] for i in range(0, len(pcm), stride))
        assert got == info["md5"] == hashlib.md5(pcm).hexdigest(), (path.name, got, info["md5"])
        rows.append({"bits": bits, "channels": channels, "sample_frames": frames, "flac_packets": len(packets),
                     "pcm_bytes": len(pcm), "streaminfo_md5": got})
    return {"ffmpeg": version[0], "ffmpeg_revision": REVISION, "streams": rows}


def default_reference():
    for folder in ("reference-flac-encoder", "vive-flac-encode-release/stock", "vive-flac-encode/stock"):
        path = CACHE / folder / "ffmpeg"
        if path.is_file():
            return path
    return CACHE / "reference-flac-encoder/ffmpeg"


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--native-c", type=Path, default=CORE / ".lake/build/bin/nativeC")
    p.add_argument("--reference", type=Path, default=default_reference())
    p.add_argument("--cc", default=os.getenv("CC", "cc"))
    p.add_argument("--report", type=Path)
    args = p.parse_args()
    with tempfile.TemporaryDirectory(prefix="vive-md5-") as tmp:
        temp = Path(tmp)
        stream = Stream(native_md5(args.native_c.resolve(), args.cc, temp))
        report = {**vectors(stream), "abi_refusals": refusals(stream), **media(stream, args.reference.resolve(), temp)}
    if args.report:
        args.report.write_text(json.dumps(report, indent=2) + "\n")
    print(f"{report['rfc_vectors']} RFC vectors, {report['two_piece_splits']} padding splits, "
          f"{report['random_chunk_messages']} seeded streams, {len(report['abi_refusals'])} refusals and "
          f"{len(report['streams'])} FLAC STREAMINFO digests matched.")


if __name__ == "__main__":
    main()
