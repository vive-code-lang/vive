"""Compare the shared APEv2 reader and writer, including bytes and AVIO positions."""
import argparse
import json
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent


PREFIX = bytes((37 * i) & 255 for i in range(96))


def field(key, value, flags=0, declared=None):
    return struct.pack("<II", len(value) if declared is None else declared, flags) + key + b"\0" + value


def record(version, size, count, flags):
    return b"APETAGEX" + struct.pack("<4I8x", version, size, count, flags)


def tag(fields=(), *, version=2000, size=None, count=None, flags=0x80000000, leading=True):
    body = b"".join(fields)
    size = len(body) + 32 if size is None else size
    count = len(fields) if count is None else count
    hdr = record(version, size, count, 0xa0000000) if leading else b""
    return PREFIX + hdr + body + record(version, size, count, flags)


def inputs():
    text = field(b"Title", b"Caf\xc3\xa9")
    png = b"\x89PNG\r\n\x1a\n" + bytes(range(48))
    yield "blank", b""
    yield "short", b"APETAGEX" + bytes(23)
    yield "no-tag", bytes(96)
    yield "empty", tag()
    yield "text", tag([text, field(b"Repeat", b"a"), field(b"repeat", b"b")])
    yield "no-header", tag([text], flags=0, leading=False)
    yield "old-version", tag([text], version=1000)
    yield "empty-key", tag([field(b"", b"value")])
    yield "empty-value", tag([field(b"Title", b"")])
    yield "short-text", tag([field(b"Text", b"ab", declared=128)])
    yield "nul-in-text", tag([field(b"Text", b"abc\0def")])
    yield "cover", tag([field(b"Cover Art (Front)", b"front.png\0" + png, 2), text])
    yield "attachment", tag([field(b"Manual", b"notes.bin\0" + bytes(range(200)), 2)])
    yield "filename-only", tag([field(b"Attachment", b"empty.bin\0", 2), text])
    yield "missing-filename", tag([field(b"Binary", b"", 2)])
    yield "long-filename", tag([field(b"Attachment", b"x"*1300 + b".png\0" + png, 2)])
    yield "short-cover", tag([field(b"Art", b"cover.png\0" + png[:10], 2, 112)])
    yield "short-attachment", tag([field(b"Art", b"cover.bin\0abc", 2, 120)])
    yield "mixed-reserved-flags", tag([field(b"URL", b"https://example.invalid", 5), text])
    for name in (b"\x01bad", b"ok\x80", b"x"*1022, b"x"*1023, b"x"*1024):
        yield "key-" + str(len(name)), tag([text, field(name, b"value"), field(b"Trailer", b"present")])
    for arg in ({"version": 2001}, {"size": 0}, {"size": 31}, {"size": 33},
                {"size": 0xffffffff}, {"size": 0x1000020}, {"size": 0x1000021},
                {"count": 65537}, {"count": 0}, {"count": 4}, {"flags": 0xa0000000}):
        yield str(arg), tag([text], **arg)
    yield "oversize-field", tag([field(b"TooBig", b"!", declared=0x7fffffc0)])
    for cut in (1, 8, 23, 31, 32, 74):
        yield f"truncated-{cut}", tag([text])[:-cut]


def batch(clients, mode, fault, cases):
    data = b"".join(struct.pack(">I", len(payload)) + payload for _, payload in cases)
    ref, got = [subprocess.run([exe, mode, fault], input=data, capture_output=True, check=True) for exe in clients]
    if ref.stdout != got.stdout or ref.stderr != got.stderr:
        for name, payload in cases:
            one = struct.pack(">I", len(payload)) + payload
            a, b = [subprocess.run([exe, mode, fault], input=one, capture_output=True, check=True) for exe in clients]
            if a.stdout != b.stdout or a.stderr != b.stderr:
                raise AssertionError((name, mode, fault, a.stdout[:200], b.stdout[:200], a.stderr, b.stderr))
        raise AssertionError((mode, fault, "multi-tag state differed"))
    return got.stdout


def items(entries):
    return b"".join(k + b"\0" + v + b"\0" for k, v in entries)


def serialized(result):
    assert result.startswith(b"write 0\n")
    at = len(b"write 0\n")
    size, = struct.unpack_from(">I", result, at)
    return result[at+4:at+4+size]


def check(clients):
    readers = list(inputs())
    writers = [
        ("none", b""),
        ("ordinary", items([(b"Title", b"Caf\xc3\xa9"), (b"Empty", b"")])),
        ("skip-key", items([(b"\xc3\xa9", b"ignored"), (b"ascii ~", b"kept")])),
        ("all-skipped", items([(b"tab\tkey", b"value")])),
        ("creation", items([(b"creation_time", b"2020-01-04T02:03:04Z"), (b"comment", b"preserve")])),
        ("large", items([(b"key"*341, b"v"*16384)])),
    ]
    for fault in ("normal", "pipe", "deny", "error", "nomem"):
        batch(clients, "read", fault, readers)
    for fault in ("normal", "nomem"):
        batch(clients, "write", fault, writers)
    plain = serialized(batch(clients, "write", "normal", [writers[1]]))
    expected = tag([field(b"Title", b"Caf\xc3\xa9"), field(b"Empty", b"")])[len(PREFIX):]
    if plain != expected:
        raise AssertionError("stock/Surface output did not have the expected header, items and footer")
    if not batch(clients, "read", "normal", [("roundtrip", PREFIX + plain)]).startswith(b"offset 96 "):
        raise AssertionError("reader lost the position of the written APE tag")
    return dict(read_inputs=len(readers), read_scenarios=len(readers)*5, write_scenarios=len(writers)*2,
                serialized_bytes=len(plain))


def build_client(build, target):
    sys.path.insert(0, str(HERE.parents[1]))
    from upstream.avclient import client_link
    command = client_link(build)
    i = command.index("ffprobe_g")
    command[i:i+1] = [target, "-std=c11", "-I", build, "-I", build / "src", HERE / "api.c"]
    subprocess.run(command, cwd=build, check=True)
    return target


def public_tools(programs, samples, directory):
    pcm = b"".join(struct.pack("<h", (i * 411 + i // 13) % 65536 - 32768) for i in range(8192))
    commands = 0
    for fmt, codec, options in (("wv", "wavpack", []), ("tta", "tta", []),
                                ("adts", "aac", ["-write_apetag", "1"])):
        path = directory / ("encoded." + fmt)
        args = ["-v", "error", "-fflags", "+bitexact", "-f", "s16le", "-ar", "44100", "-ac", "2",
                "-i", "pipe:0", "-flags:a", "+bitexact", "-c:a", codec, "-metadata", "Title=Vive",
                "-metadata", "Custom ~ Key=Unicode ☃", *options, "-f", fmt, "-y", path]
        expected = None
        for build in programs:
            subprocess.run([build / "ffmpeg", *args], input=pcm, capture_output=True, check=True)
            encoded = path.read_bytes()
            if not encoded.endswith(b"\0"*8) or encoded[-32:-24] != b"APETAGEX":
                raise AssertionError((fmt, "missing APE footer"))
            if expected is not None and expected != encoded:
                raise AssertionError((fmt, "changed encoded file"))
            expected = encoded
        probe = ["-v", "error", "-show_format", "-show_streams", "-show_packets", "-show_data_hash",
                 "crc32", "-of", "json", path]
        stock, checked = [subprocess.check_output([build / "ffprobe", *probe]) for build in programs]
        info = json.loads(stock)
        tags = {k.lower(): v for k, v in info["format"].get("tags", {}).items()}
        if stock != checked or tags.get("title") != "Vive":
            raise AssertionError((fmt, "metadata or packet mismatch", tags))
        commands += 2
    cover = samples / "cover_art/luckynight_cover.ape"
    read = ["-v", "error", "-i", cover, "-map", "0:v:0", "-c:v", "copy", "-f", "rawvideo", "pipe:1"]
    old, new = [subprocess.check_output([b / "ffmpeg", *read]) for b in programs]
    if not old or old != new:
        raise AssertionError("attached cover bytes differed")
    return dict(registered_tool_comparisons=commands+1, cover_bytes=len(old))


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--clients", type=Path, nargs=2, metavar=("STOCK", "SURFACE"))
    p.add_argument("--programs", type=Path, nargs=2, metavar=("STOCK", "SURFACE"),
                   help="stock and Surface FFmpeg build directories; also build API clients if omitted")
    p.add_argument("--samples", type=Path, help="official FATE samples for the registered cover-art comparison")
    a = p.parse_args()
    with tempfile.TemporaryDirectory() as scratch:
        work = Path(scratch)
        programs = [b.resolve() for b in a.programs or []]
        if not a.clients and not programs:
            p.error("provide --clients or --programs")
        clients = [c.resolve() for c in a.clients] if a.clients else [
            build_client(b, work / ("api-" + str(i))) for i, b in enumerate(programs)]
        summary = check(clients)
        if programs and a.samples:
            summary.update(public_tools(programs, a.samples.resolve(), work))
        print(json.dumps(summary, indent=2))
