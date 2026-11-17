"""Compare CAF input, metadata, codec cookies and partial I/O with original FFmpeg."""
import argparse
import json
from dataclasses import dataclass
from pathlib import Path
import struct
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "upstream"))
from avclient import client_link

FILE = b"caff\x00\x01\x00\x00"
NO_FAULT = 0xffffffff


def chunk(tag, body, length=None):
    return struct.pack(">4sq", tag, len(body) if length is None else length) + body


def desc(tag=b"lpcm", *, hz=44100., hz_bits=None, flags=2, width=2, ticks=1, channels=1, bits=16):
    rate = struct.pack(">d", hz) if hz_bits is None else struct.pack(">Q", hz_bits)
    return FILE + chunk(b"desc", rate + struct.pack(">4s5I", tag, flags, width, ticks, channels, bits))


def metadata(pairs):
    return struct.pack(">I", len(pairs)) + b"".join(k + b"\0" + v + b"\0" for k, v in pairs)


def pakt(count, frames, priming=0, tail=0, lengths=b""):
    return chunk(b"pakt", struct.pack(">QQII", count, frames, priming, tail) + lengths)


def aac_esds(groups, flags, obj=0x40, config=b"\x12\x10"):
    def descriptor(tag, data):
        return bytes([tag] + [0x80 | (len(data) >> (n * 7) & 0x7f) for n in range(groups - 1, 0, -1)]
                     + [len(data) & 0x7f]) + data
    optional = (b"\0\1" if flags & 128 else b"") + (b"\3caf" if flags & 64 else b"") + (
        b"\0\2" if flags & 32 else b"")
    decoder = bytes([obj, 0x15]) + bytes(7) + struct.pack(">I", 72000) + descriptor(5, config)
    return bytes(4) + descriptor(3, b"\0\1" + bytes([flags]) + optional +
                                 descriptor(4, decoder) + descriptor(6, b"\2"))


def cases():
    audio = chunk(b"data", bytes(4) + bytes(range(48)))
    start = desc()
    for cut in range(72):
        yield f"prefix-{cut}", (start + audio)[:cut]
    for offset, changed in ((0, b"x"), (5, b"\x03"), (8, b"free"), (19, b"\x1f")):
        yield f"signature-{offset}", start[:offset] + changed + start[offset + len(changed):] + audio
    for name, fields in (
        ("fractional-rate", dict(hz=47999.875)), ("negative", dict(hz=-1)),
        ("upper", dict(hz=2147483646.875)), ("above", dict(hz=2147483648.)),
        ("plus-inf", dict(hz_bits=0x7ff0000000000000)), ("minus-inf", dict(hz_bits=0xfff0000000000000)),
        ("nan", dict(hz_bits=0x7ff8000000000001)), ("minus-nan", dict(hz_bits=0xfff8000000000001)),
        ("signaling-nan", dict(hz_bits=0x7ff0000000000001)),
        ("negative-signaling-nan", dict(hz_bits=0xfff0000000000001)),
        ("subnormal", dict(hz_bits=1)), ("negative-zero", dict(hz_bits=1 << 63)),
        ("bad-width", dict(width=0x80000002)), ("bad-frames", dict(ticks=0x80000001)),
        ("bad-channels", dict(channels=0xffffffff)), ("extended-rate", dict(width=0x7fffffff, hz=2**31)),
        ("zero-width", dict(width=0)), ("zero-step", dict(ticks=0)), ("empty-layout", dict(channels=0))):
        yield name, desc(**fields) + audio
    for width in (0, 1, 8, 16, 20, 24, 32, 48, 64, 65):
        for flags in (0, 1, 2, 3, 4, 7, 8):
            yield f"pcm-{width}-{flags}", desc(bits=width, flags=flags) + audio
    for tag in (b"alaw", b"ulaw", b"ima4", b"flac", b"alac", b"aac ", b"opus", b"QDM2",
                b"QDMC", b"samr", b"MAC3", b"MAC6", b"Qclp", b"ms\x00\x11", b"none"):
        yield "tag-" + tag.hex(), desc(tag) + audio

    data_shapes = [("known", audio), ("two-data", audio + audio), ("empty", chunk(b"data", bytes(4))),
                   ("unset", chunk(b"data", bytes(4) + bytes(16), -1)),
                   ("short", chunk(b"data", bytes(4), 3)), ("negative", chunk(b"data", bytes(4), -2)),
                   ("too-large", chunk(b"data", bytes(4), 0x7fffffffffffffff))]
    for name, data in data_shapes:
        yield "data-" + name, start + data
    for kind in (b"free", b"appX"):
        for size in (-1, 0, 7, 12, 25, 0x7fffffffffffffff):
            other = chunk(kind, bytes(size if 0 <= size < 100 else 0), size)
            yield f"skip-{kind.decode()}-{size}-early", start + other + audio
            yield f"skip-{kind.decode()}-{size}-late", start + audio + other

    names = {
        "zero": [], "unicode": [(b"title", "λόγος".encode()), (b"artist", "Författare".encode())],
        "duplicates": [(b"Title", b"first"), (b"", b"ignored"), (b"title", b"second"), (b"Artist", b"")],
        "limits": [(b"x" * 31, b"a" * 1023), (b"y" * 32, b"b" * 1024), (b"z" * 40, b"c" * 1030)],
        "collision": [(b"k" * 31 + b"A", b"first"), (b"k" * 31 + b"B", b"last")],
        "across-refill": [(b"", b"v" * 40000), (b"k" * 40000, b"v" * 46000), (b"title", b"next")],
        "many": [(f"key{i}".encode(), f"value{i}".encode()) for i in range(512)],
    }
    for name, pairs in names.items():
        tag = chunk(b"info", metadata(pairs))
        yield "info-early-" + name, start + tag + audio
        yield "info-late-" + name, start + audio + tag
    for body, size in ((b"\xff" * 4, 4), (metadata([(b"x", b"value")]), -1),
                       (b"\x00\x00\x00\x02xy\0z", 8)):
        yield "info-short-" + str(size), start + chunk(b"info", body, size) + audio

    alac = struct.pack(">I6BHIII", 4096, 0, 16, 40, 10, 14, 2, 255, 4096, 192000, 44100)
    old = struct.pack(">I", 12) + b"frmaalac" + struct.pack(">I", 36) + b"alac" + bytes(4) + alac
    flac = bytes(4) + b"dfLa" + bytes(4) + b"\x80\x00\x00\x22" + bytes(range(34))
    cookies = [
        ("alac-old", b"alac", old, None), ("alac-new", b"alac", alac, None),
        ("alac-old-suffix", b"alac", old + bytes(9), None), ("alac-new-suffix", b"alac", alac + bytes(32), None),
        ("alac-bad-old-header", b"alac", old[:30], None), ("alac-short", b"alac", alac[:23], None),
        ("flac-last", b"flac", flac, None), ("flac-first", b"flac", flac[:12] + b"\x00" + flac[13:], None),
        ("opus", b"opus", b"Opus", None), ("amr", b"samr", b"\x00\x00\x00\x0cfrmasamr", None),
        ("qdm2", b"QDM2", b"opaque-codec-cookie\x00", None), ("too-large", b"lpcm", b"", 0x7fffffff),
        ("negative", b"lpcm", b"", -1)]
    for at in (0, 4, 8, 12, 15):
        cookies.append((f"flac-field-{at}", b"flac", flac[:at] + bytes([flac[at] ^ 3]) + flac[at+1:], None))
    for groups, flags in enumerate((0, 128, 64, 224), 1):
        cookies.append((f"aac-es-{groups}", b"aac ", aac_esds(groups, flags, (0x40, 0x66, 0x67, 0x68)[groups - 1]), None))
    cookies.append(("aac-other-object", b"aac ", aac_esds(1, 0, 0x20), None))
    for name, tag, cookie, size in cookies:
        tagbody = chunk(b"kuki", cookie, size)
        head = desc(tag, channels=2)
        yield name, head + tagbody + audio
        if size is None:
            yield name + "-repeat", head + tagbody + tagbody + audio
    for tag, cookie in ((b"alac", old), (b"alac", alac), (b"flac", flac), (b"aac ", aac_esds(4,224))):
        full = desc(tag) + chunk(b"kuki", cookie)
        for cut in (0, 2, 4, 7, 10, 12, 15, 23, len(cookie) - 1):
            yield "truncated-" + tag.decode().strip() + str(len(cookie)) + "-" + str(cut), full[:64+cut]
    for ch in (0, 1, 2, 3, 8):
        head = desc(b"opus", hz=48000., channels=ch, width=4, ticks=960)
        cookie, table = chunk(b"kuki", b"Opus"), pakt(3, 2873, 6, 1)
        yield f"opus-cookie-first-{ch}", head + cookie + table + audio
        yield f"opus-table-first-{ch}", head + table + cookie + audio
    for layout in (0, 0x650002, 0x640001, 0x10000, 0x7fff0002):
        yield f"chan-{layout}", start + chunk(b"chan", struct.pack(">3I", layout, 3, 0)) + audio
    for length in (0, 4, 11, 12, 20):
        yield f"chan-short-{length}", start + chunk(b"chan", bytes(length)) + audio


@dataclass(frozen=True)
class Case:
    name: str
    data: bytes
    chunk: int = 31
    seek: int = 1
    fail_at: int = NO_FAULT
    arm: int = NO_FAULT
    cap: int = NO_FAULT

    def record(self):
        return struct.pack(">6I", len(self.data), self.chunk, self.seek, self.fail_at, self.arm, self.cap) + self.data


def corpus():
    result = []
    for n, (name, wire) in enumerate(cases()):
        chunk_size = (1, 5, 31, 4096)[n % 4]
        for seek in (0, 1):
            result.append(Case(name, wire, chunk_size, seek))
        if name in ("alac-old", "alac-new", "flac-last", "aac-es-4", "opus", "info-early-limits",
                    "info-early-many", "chan-6619138", "skip-appX-12-early"):
            for at in (0, 4, 8, 12, 20, 32, 52, 60, 68, 75, 83, 96, len(wire)-1):
                result.append(Case(name + "-read-fault", wire, 3, 1, fail_at=at))
            for at in (0, 22, 53, 64):
                for cap in (1, 20, 64, 128, 1024, 4096):
                    result.append(Case(name + "-alloc", wire, 2, 1, arm=at, cap=cap))
            result.append(Case(name + "-seek-fault", wire, 1, 3))
    return result


def client(build, target, objects):
    args = client_link(build)
    i = args.index("ffprobe_g")
    src = (build / "src").resolve()
    args[i:i+1] = [target, "-std=c11", "-I", build, "-I", src, "-I", src / "compat/stdbit",
                   HERE / "input_probe.c", *objects]
    subprocess.run(args, cwd=build, check=True)
    return target


def check(stock, candidate, out, objects=(), samples=None):
    out.mkdir(parents=True, exist_ok=True)
    inputs = corpus()
    records = b"".join(case.record() for case in inputs)
    rows = []
    for name, build, linked in (("stock", stock, ()), ("surface", stock if objects else candidate, objects)):
        exe = client(build, out / (name + "-input"), linked)
        output = subprocess.check_output([exe], input=records)
        (out / (name + ".trace")).write_bytes(output)
        rows.append(output.split(b"case ")[1:])
    assert len(rows[0]) == len(rows[1]) == len(inputs)
    for case, old, new in zip(inputs, *rows, strict=True):
        if old != new:
            (out / "different.caf").write_bytes(case.data)
            (out / "different.record").write_bytes(case.record())
            metadata = (case.chunk, case.seek, case.fail_at, case.arm, case.cap)
            raise ValueError(f"{case.name} {metadata}:\nstock {old[:1100]!r}\nSurface {new[:1100]!r}")
    print(f"{len(inputs)} registered CAF header, codec-cookie, metadata, AVIO and allocation histories matched",
          flush=True)
    if samples:
        sample_inputs(stock, candidate, samples, out)


def parts(wire):
    pos = 8
    sections = {}
    while pos + 12 <= len(wire):
        tag, size = struct.unpack_from(">4sq", wire, pos)
        pos += 12
        if size < 0:
            size = len(wire) - pos
        sections[tag] = wire[pos:pos + size]
        pos += size
    return sections


def public_media(programs, path, wire=None):
    source = "pipe:0" if wire is not None else path
    base = ["-v", "error", "-f", "caf", "-i", source]
    fields = ("stream=codec_name,sample_rate,channels,initial_padding,bit_rate,nb_frames,extradata:"
              "format_tags:packet=pts,dts,duration,pos,size,flags:packet_side_data=skip_samples,discard_padding")
    probe = subprocess.check_output([programs / "ffprobe", *base, "-show_data", "-show_entries", fields,
                                     "-of", "json"], input=wire)
    pcm = subprocess.check_output([programs / "ffmpeg", *base, "-map", "0:a:0", "-threads", "1",
                                   "-c:a", "pcm_s16le", "-f", "s16le", "pipe:1"], input=wire)
    return json.loads(probe), pcm


def stream_extra(stock, path):
    raw = subprocess.check_output([stock / "ffprobe", "-v", "error", "-select_streams", "a:0",
                                   "-show_data", "-show_entries", "stream=extradata", "-of", "json", path])
    lines = json.loads(raw)["streams"][0]["extradata"].splitlines()
    return b"".join(bytes.fromhex(line[10:49]) for line in lines if line)


def sample_inputs(stock, candidate, samples, out):
    source_files = {
        "aac": "caf/aac.caf", "opus": "caf/opus.caf", "pcm": "caf/caf-pcm16.caf",
        "alac": "lossless-audio/inside.m4a", "amr": "amrnb/4.75k.amr",
        "qdm2": "qt-surge-suite/surge-2-16-B-QDM2.mov", "flac": "filter/out-of-phase-1000hz.flac",
    }
    layouts = 0
    for codec, relative in source_files.items():
        original = samples / relative
        container = original
        if original.suffix != ".caf":
            container = out / (codec + "-from-source.caf")
            subprocess.run([stock / "ffmpeg", "-v", "error", "-y", "-i", original, "-map", "0:a:0",
                            "-map_metadata", "0", "-c:a", "copy", "-fflags", "+bitexact", "-f", "caf",
                            container], check=True)
        chunks = parts(container.read_bytes())
        default_cookie = chunks.get(b"kuki")
        cookies = [default_cookie]
        if codec == "alac":
            assert default_cookie[4:12] == b"frmaalac" and len(default_cookie) == 48
            cookies.extend((default_cookie[24:], default_cookie[24:] + bytes(12)))
        if codec == "flac":
            streaminfo = stream_extra(stock, original)
            assert len(streaminfo) == 34
            prefix = bytes(4) + b"dfLa" + bytes(4)
            cookies = [prefix + bytes((last, 0, 0, 34)) + streaminfo for last in (0x80, 0)]
        if codec == "aac":
            config = stream_extra(stock, container)
            cookies.extend(aac_esds(n, flags, config=config) for n, flags in
                           enumerate((0, 128, 64, 224), 1))
        if codec == "qdm2" and chunks[b"pakt"][:8] == bytes(8):
            # Its native writer derives the omitted count from the data extent.
            # A packet table preceding data has to state that count explicitly.
            count = subprocess.check_output([stock / "ffprobe", "-v", "error", "-count_packets",
                                             "-select_streams", "a:0", "-show_entries", "stream=nb_read_packets",
                                             "-of", "csv=p=0", original], text=True)
            chunks[b"pakt"] = struct.pack(">Q", int(count.strip())) + chunks[b"pakt"][8:]
        expected_pcm = None
        for i, cookie in enumerate(cookies):
            for flip in range(2 if codec == "opus" else 1):
                file = out / f"{codec}-{i}-{flip}.caf"
                payload = [chunk(k, v) for k, v in chunks.items() if k not in (b"kuki", b"pakt", b"data", b"free")]
                middle = [(b"kuki", cookie), (b"pakt", chunks.get(b"pakt"))]
                for tag, data in (reversed(middle) if flip else middle):
                    if data is not None:
                        payload.append(chunk(tag, data))
                wire = FILE + b"".join(payload) + chunk(b"data", chunks[b"data"])
                file.write_bytes(wire)
                for delivered in (None, wire):
                    a = public_media(stock, file, delivered)
                    b = public_media(candidate, file, delivered)
                    assert a == b and a[1], (codec, i, flip, "pipe" if delivered else "file")
                    if expected_pcm is None:
                        expected_pcm = a[1]
                    assert a[1] == expected_pcm, (codec, i, flip, "cookie changed decoded PCM")
                layouts += 1
    print(f"{len(source_files)} original FATE media sources and {layouts} playable CAF layouts matched "
          "on files and pipes, including packet fields, codec extradata, tags and complete decoded PCM")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--samples", type=Path, help="official FATE sample tree for compressed media")
    parser.add_argument("--object", action="append", default=[], type=Path)
    args = parser.parse_args()
    check(args.stock.resolve(), args.candidate.resolve(), args.out.resolve(), [p.resolve() for p in args.object],
          args.samples.resolve() if args.samples else None)


if __name__ == "__main__":
    main()
