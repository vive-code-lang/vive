"""Construct Wave64 chunks around independently written audio and original compressed packets."""
from pathlib import Path
import struct
import subprocess
import sys

from pcm.format.header_fixtures import signal

SUFFIX = bytes.fromhex('f3acd3118cd100c04f8edb8a')
RIFF = b'riff' + bytes.fromhex('2e91cf11a5d628db04c10000')
WAVE = b'wave' + SUFFIX
FMT = b'fmt ' + SUFFIX
DATA = b'data' + SUFFIX
FACT = b'fact' + SUFFIX
SUMMARY = bytes.fromhex('bc945f925a52d21186dc00c04f8edb8a')


def chunk(guid, payload, size=None):
    size = 24 + len(payload) if size is None else size
    return guid + struct.pack('<Q', size) + payload + bytes(-len(payload) % 8)


def document(*chunks, root_size=None):
    body = b''.join(chunks)
    return RIFF + struct.pack('<Q', 40 + len(body) if root_size is None else root_size) + WAVE + body


def entry(key, text):
    body = text.encode('utf-16le') + b'\0\0' if isinstance(text, str) else text
    return key + struct.pack('<I', len(body)) + body


def summary(*entries, count=None):
    return chunk(SUMMARY, struct.pack('<I', len(entries) if count is None else count) + b''.join(entries))


def media(out, gen, original):
    out.mkdir(parents=True, exist_ok=True)
    rows = {}
    def add(name, wire, pcm=None, pipe=None):
        path = out / (name + '.w64')
        path.write_bytes(wire)
        rows[name] = path, {'file': pcm, 'pipe': pcm if pipe is None else pipe}
    for bits, channels in ((8,1),(16,2),(24,1),(32,2)):
        sign = bits != 8
        payload, expected = signal(bits, sign, False, False, channels, 4096)
        align = channels * (bits // 8)
        fmt = struct.pack("<HHIIHH",1,channels,16000,16000*align,align,bits)
        name = "snd-s16le-2" if bits == 16 else "known-pcm-" + str(bits)
        add(name, document(chunk(FMT,fmt),chunk(DATA,payload)), expected)
    rows["fate-w64"] = original, {"file": None, "pipe": None}
    source = rows['snd-s16le-2'][0].read_bytes()
    fmt_at = source.index(FMT)
    size = struct.unpack_from('<Q', source, fmt_at + 16)[0]
    desc = source[fmt_at + 24:fmt_at + size]
    fmt = chunk(FMT, desc)
    data_at = source.index(DATA)
    size = struct.unpack_from('<Q', source, data_at + 16)[0]
    pcm = source[data_at + 24:data_at + size]
    data = chunk(DATA, pcm)
    tags = summary(entry(b'INAM', 'Sony test'), entry(b'IART', 'Téa 🎵'), entry(b'ICMT', 'first'),
                   entry(b'ICMT', 'second'), entry(b'Xtra', 'retained'))
    add('summary-before', document(fmt, tags, data), pcm)
    add('summary-after', document(fmt, data, tags), pcm)
    add('summary-empty-string', document(fmt, summary(entry(b'INAM', '')), data), pcm)
    add('summary-two', document(fmt, tags, summary(entry(b'INAM', 'last')), data), pcm)
    add('summary-no-terminator', document(fmt, summary(entry(b'INAM', 'joined'.encode('utf-16le'))), data), pcm)
    add('summary-odd-string', document(fmt, summary(entry(b'INAM', b'A\0B')), data), pcm)
    add('summary-surrogate', document(fmt, summary(entry(b'INAM', b'\x00\xd8a\0')), data), pcm)
    add('summary-short-count', document(fmt, summary(entry(b'INAM', 'ignored'), count=0), data), pcm)
    add('summary-long-count', document(fmt, summary(entry(b'INAM', 'title'), count=19), data), pcm)
    add('summary-row-zero', document(fmt, summary(entry(b'INAM', b'')), data))
    add('summary-size-uint32', document(fmt, summary(b'INAM' + struct.pack('<I', 0xffffffff)), data))
    add('summary-size-beyond', document(fmt, summary(b'INAM' + struct.pack('<I', 0xfffffffe)), data))
    add('summary-failure', document(fmt, summary(entry(b'FAIL', 'a' * 29), entry(b'INAM', 'intact')), data), pcm)
    for n in (0, 1, 37, 0x7fffffffffffffff, 0x8000000000000000):
        add('fact-' + str(n), document(fmt, chunk(FACT, struct.pack('<Q', n)), data), pcm)
    add('fact-after', document(fmt, data, chunk(FACT, struct.pack('<Q', 37))), pcm)
    unknown = chunk(b'fmt ' + bytes.fromhex('00112233445566778899aabb'), b'12345')
    add('unknown-padded', document(unknown, fmt, data), pcm)
    add('unknown-512', document(unknown * 512, fmt, data), pcm)
    many_tags = summary(*(entry(f'A{i:03}'.encode(), f'Wave64 value {i}') for i in range(200)))
    add('summary-200', document(fmt, many_tags, data), pcm)
    add('unknown-empty', document(chunk(b'JUNK' + SUFFIX, b''), fmt, data))
    add('unknown-after', document(fmt, data, unknown), pcm)
    add('two-fmt', document(fmt, fmt, data), pcm)
    cut = 4080
    add('two-data', document(fmt, chunk(DATA, pcm[:cut]), chunk(DATA, pcm[cut:])), pcm[cut:], pcm)
    add('two-data-with-tag', document(fmt, chunk(DATA, pcm[:cut]), unknown, tags, chunk(DATA, pcm[cut:])), pcm[cut:], pcm)
    tiny = bytearray(desc)
    struct.pack_into('<H', tiny, 12, 1)
    add('repair-align', document(chunk(FMT, tiny), chunk(DATA, pcm * 4)), pcm * 4)
    add('no-data', document(fmt, tags))
    add('fmt-short', document(chunk(FMT, bytes(13)), data))
    add('zero-riff-size', document(fmt, data, root_size=0))
    add('min-riff-size', document(fmt, data, root_size=72), pcm)
    add('huge-riff-size', document(fmt, data, root_size=0xffffffffffffffff), pcm)
    add('wrong-riff', b'R' + source[1:])
    add('wrong-wave', source[:39] + bytes((source[39] ^ 1,)) + source[40:])
    for size in (0, 24, 0x8000000000000000, 0x7fffffffffffffff):
        bad = b'JUNK' + SUFFIX + struct.pack('<Q', size)
        add('bad-before-' + str(size), document(fmt, bad, data))
        add('bad-after-' + str(size), document(fmt, data, bad), pcm)
    for count in (1, 15, 23, 24, 39, 40, 41, 55, 63, 64, 71, 72, 79):
        add('cut-' + str(count), source[:count])
    # Genuine encoded packet geometry uses the same format description callback.
    for codec in ('adpcm_ima_wav', 'adpcm_ms', 'ac3'):
        path = out / ('ffmpeg-' + codec + '.w64')
        result = subprocess.run([gen / 'ffmpeg', '-v', 'error', '-y', '-i', rows['snd-s16le-2'][0],
                                 '-ar', '48000', '-c:a', codec, '-f', 'w64', path], capture_output=True)
        assert result.returncode == 0, (codec, result.stderr)
        rows['ffmpeg-' + codec] = path, dict(file=None, pipe=None)
    return rows
