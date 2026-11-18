"""Exercise actual WAVEFORMAT parameters, AVIO errors and owned codec extradata."""
import argparse
import json
from pathlib import Path
import struct
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "upstream"))
from avclient import client_link


def client(build, target, objects):
    command = client_link(build)
    at = command.index("ffprobe_g")
    src = (build / "src").resolve()
    command[at:at + 1] = [target, "-std=c11", "-I", build, "-I", src,
                          "-I", src / "compat/stdbit", HERE / "descriptor.c", *objects]
    subprocess.run(command, cwd=build, check=True)


def header(tag, channels=2, rate=44100, speed=176400, block=4, bits=16, order='<'):
    return struct.pack(order + 'HHIIHH', tag, channels, rate, speed, block, bits)


def suffix(tag, extra, declared=None, trailing=b'', **options):
    return header(tag, **options) + struct.pack('<H', len(extra) if declared is None else declared) + extra + trailing


def readers():
    standard = bytes.fromhex('00001000800000aa00389b71')
    ambisonic = bytes.fromhex('2107d3118644c8c1ca000000')
    broken = bytes.fromhex('0000000000001000800000aa')
    special = bytes.fromhex('af87fba7022dfb42a4d405cd93843bdd')
    rows = {}
    def add(name, wire, declared=None, big=0):
        rows[name] = (wire, len(wire) if declared is None else declared, big)
    for big, order in [(0, '<'), (1, '>')]:
        basic = header(1, order=order)
        for n in (13, 14, 15, 16, 17, 18):
            add(f'prefix-{n}-{big}', basic + bytes(2), n, big)
        for short in (0, 1, 3, 7, 13, 15):
            add(f'short-{short}-{big}', basic[:short], 16, big)
    for tag, depth in ((1, 8), (1, 12), (1, 24), (1, 40), (3, 32), (3, 64), (17, 8),
                       (17, 4), (0x45, 4), (0x7777, 16)):
        add(f'tag-{tag}-{depth}', header(tag, bits=depth))
    for rate in (0, 0x7fffffff, 0x80000000, 0xffffffff):
        add(f'rate-{rate}', header(1, rate=rate))
    for cb, actual, trailing in ((0, 0, 9), (3, 3, 0), (3, 3, 11), (23, 5, 0)):
        add(f'extra-{cb}-{trailing}', suffix(0x161, bytes(range(actual)), cb, b'X'*trailing))
    raw = suffix(0x161, bytes(range(19)))
    add('short-extra', raw[:22], len(raw))
    for nm, guid, bits, mask, orig in [
        ('standard', struct.pack('<I', 1) + standard, 24, 3, 32),
        ('ambisonic', struct.pack('<I', 3) + ambisonic, 32, 3, 32),
        ('legacy', struct.pack('<I', 1) + broken, 0, 3, 16),
        ('unknown', bytes(range(16)), 16, 3, 16),
        ('typed-eac3', special, 0, 3, 0),
        ('ignored-mask', struct.pack('<I', 1) + standard, 16, 0x3f, 16),
        ('wrong-last-byte', struct.pack('<I', 1) + standard[:-1] + b'q', 16, 3, 16)]:
        extra = struct.pack('<HI', bits, mask) + guid
        add('ext-' + nm, suffix(0xfffe, extra + b'X', bits=orig))
    add('ext-truncated-guid', suffix(0xfffe, struct.pack('<HI', 24, 3) + bytes(range(6)), 22), 40)
    add('ext-under22', suffix(0xfffe, bytes(21)))
    for payload, kind in [(0, 0), (1, 0), (3, 0), (3, 1), (4, 7)]:
        add(f'heaac-{payload}-{kind}', suffix(0x1610, struct.pack('<HHHHI', payload, 0xfe, kind, 0, 0) + b'\x12\x10'))
    add('ext-rifx', header(0xfffe, order='>') + struct.pack('<H', 22) + bytes(22), big=1)
    for n, used in [(1, 1), (2, 2), (2, 1), (0, 1)]:
        extra = bytearray(8 + 20*used)
        struct.pack_into('<H', extra, 4, n)
        struct.pack_into('<I', extra, 12, 32000)
        for i in range(used):
            extra[8 + i*20 + 17] = 1 + i
        add(f'xma-{n}-{used}', struct.pack('<HH', 0x165, 16) + extra)
    for n in (14, 16, 31, 32):
        add(f'xma-prefix-{n}', struct.pack('<HH', 0x165, 16) + bytes(36), n)
    return rows


def writers():
    return [
        ('pcm16', 'pcm_s16le', 1, 44100, 1411200, 2, 3, 16, 4, 0, 16, 0, 0, 0),
        ('pcm16-force', 'pcm_s16le', 1, 44100, 1411200, 2, 3, 16, 4, 0, 16, 0, 1, 0),
        ('pcm16-high', 'pcm_s16le', 1, 96000, 0, 2, 3, 0, 0, 0, 0, 0, 0, 0),
        ('pcm24-5.1', 'pcm_s24le', 1, 48000, 0, 6, 0x3f, 24, 0, 0, 24, 0, 0, 0),
        ('pcm24-no-mask', 'pcm_s24le', 1, 48000, 0, 6, 0x3f, 24, 0, 0, 24, 0, 2, 0),
        ('pcm24-high-mask', 'pcm_s24le', 1, 48000, 0, 2, 0x40001, 24, 0, 0, 24, 0, 0, 0),
        ('pcm24-relax', 'pcm_s24le', 1, 48000, 0, 2, 0x40001, 24, 0, 0, 24, 0, 0, -2),
        ('pcm24-above32', 'pcm_s24le', 1, 48000, 0, 2, 0x10000000001, 24, 0, 0, 24, 0, 0, -2),
        ('float', 'pcm_f32le', 3, 48000, 0, 2, 3, 16, 0, 0, 0, 0, 0, 0),
        ('mp2-stereo', 'mp2', 0x50, 32000, 96000, 2, 3, 0, 0, 1152, 0, 3, 0, 0),
        ('mp2-mono', 'mp2', 0x50, 48000, 128000, 1, 4, 0, 0, 1152, 0, 0, 0, 0),
        ('mp2-zero-rate', 'mp2', 0x50, 32000, 0, 2, 3, 0, 0, 1152, 0, 0, 0, 0),
        ('mp3-low', 'mp3', 0x55, 24000, 64000, 2, 3, 0, 0, 0, 0, 0, 0, 0),
        ('mp3-high', 'mp3', 0x55, 32000, 96000, 2, 3, 0, 0, 0, 0, 0, 0, 0),
        ('gsm', 'gsm_ms', 0x31, 8000, 13000, 1, 4, 0, 65, 0, 0, 0, 0, 0),
        ('g723', 'g723_1', 0x42, 8000, 6300, 1, 4, 0, 0, 0, 0, 0, 0, 0),
        ('g728', 'g728', 0x41, 8000, 16000, 1, 4, 0, 0, 0, 0, 0, 0, 0),
        ('atrac3', 'atrac3', 0x270, 44100, 128000, 2, 3, 0, 384, 0, 0, 5, 0, 0),
        ('ima', 'adpcm_ima_wav', 0x11, 11025, 0, 1, 4, 4, 256, 0, 0, 0, 0, 0),
        ('swf-refused', 'adpcm_swf', 0xfe, 11025, 0, 1, 4, 4, 0, 0, 0, 0, 0, 0),
        ('swf-align', 'adpcm_swf', 0xfe, 11025, 0, 1, 4, 4, 256, 0, 0, 0, 0, 0),
        ('ac3', 'ac3', 0x2000, 48000, 384000, 2, 3, 0, 0, 1536, 0, 0, 0, 0),
        ('eac3', 'eac3', 0x2000, 48000, 384000, 2, 3, 0, 0, 1536, 0, 0, 0, 0),
        ('dfpwm', 'dfpwm', 0xfffe, 48000, 48000, 1, 4, 1, 0, 0, 0, 0, 0, 0),
        ('aac-asf', 'aac', 0x1610, 48000, 96000, 2, 3, 0, 0, 1024, 0, 5, 0, 0),
        ('adts-special', 'aac', 0x1610, 44100, 96000, 2, 3, 0, 0, 1024, 0, 0, 0, 0),
        ('adts-refused', 'aac', 0xff, 44100, 96000, 2, 3, 0, 0, 1024, 0, 0, 0, 0),
        ('aac-asc', 'aac', 0xff, 44100, 96000, 2, 3, 0, 0, 1024, 0, 2, 0, 0),
        ('wmav2-odd', 'wmav2', 0x161, 44100, 96000, 2, 3, 16, 384, 0, 0, 11, 0, 0),
        ('negative-bitrate', 'wmav2', 0x161, 44100, -9, 2, 3, 16, 384, 0, 0, 1, 0, 0),
        ('wide-block', 'wmav2', 0x161, 48000, 96000, 2, 3, 16, 65536, 0, 0, 0, 0, 0),
        ('invalid-tag', 'wmapro', 0x20616d77, 48000, 96000, 2, 3, 24, 0, 0, 0, 18, 1, 0),
        ('absent-tag', 'pcm_u8', 0, 11025, 88200, 1, 4, 8, 1, 0, 0, 0, 0, 0),
    ]


def compare(apps, cmd):
    results = [subprocess.run([app, *map(str, cmd)], capture_output=True, timeout=10) for app in apps]
    for run in results:
        assert not run.returncode and b'Sanitizer' not in run.stderr and b'runtime error:' not in run.stderr, (cmd, run.stderr[-900:])
    assert results[0].stdout == results[1].stdout, (cmd, results[0].stdout[-500:], results[1].stdout[-500:])
    return results[0].stdout.decode().splitlines()


def grade(apps, out):
    rows = {}
    for name, (wire, size, big) in readers().items():
        path = out/(name + '.bin')
        path.write_bytes(wire)
        for cap, chunk, fail, alloc in [(7, 3, -1, 0), (64, 11, -1, 0)]:
            rows['read/'+name+'/'+str(cap)] = compare(apps, ['read', path, size, big, cap, chunk, fail, alloc])
        if name in ('extra-3-0', 'ext-standard', 'heaac-3-0', 'xma-2-2'):
            for pos in (0, 7, 17, 21, 35):
                rows[f'read/{name}/EIO-{pos}'] = compare(apps, ['read', path, size, big, 7, 3, pos, 0])
            rows['read/'+name+'/ENOMEM'] = compare(apps, ['read', path, size, big, 7, 3, -1, 1])
    for name, *settings in writers():
        for cap, direct in ((7, 0), (7, 1), (64, 0)):
            rows[f'write/{name}/{cap}-{direct}'] = compare(apps, ['write', *settings, cap, -1, direct])
        if name in ('aac-asf', 'eac3', 'wmav2-odd', 'pcm24-5.1'):
            for pos in (0, 6, 20, 32):
                rows[f'write/{name}/EIO-{pos}'] = compare(apps, ['write', *settings, 7, pos, 1])
    return rows


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--object", action="append", default=[], type=Path)
    args = parser.parse_args()
    out = args.out.resolve()
    out.mkdir(exist_ok=True, parents=True)
    apps = []
    for name, build, objects in (("stock", args.stock, ()),
                                 ("surface", args.candidate, [p.resolve() for p in args.object])):
        app = out / (name + "-descriptor")
        client(build.resolve(), app, objects)
        apps.append(app)
    matches = [subprocess.check_output([app, "codecs"]) for app in apps]
    assert matches[0] == matches[1] and matches[0]
    rows = grade(apps, out)
    (out / "result.json").write_text(json.dumps(rows, indent=2) + "\n")
    print(f"{len(rows)} WAVEFORMAT, error, AVIO and owned-extradata cases; {len(matches[0]) // 4} codec tag/depth lookups matched")
