"""Compare the registered Ogg codec mappings through FFprobe on files, pipes and seeks."""
import argparse
from pathlib import Path
import json
import struct
import subprocess
import sys

PORT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(PORT))
from ogg.check import page, split


FIELDS = ('stream=index,codec_name,codec_type,time_base,start_pts,duration_ts,width,height,'
          'channels,sample_rate,extradata:stream_tags:chapter:chapter_tags:packet=stream_index,'
          'pts,dts,duration,pos,size,flags,data:packet_side_data:error')


def make_page(serial, sequence, flags, granule, packets):
    laces = [lace for packet in packets for lace in ([255] * (len(packet) // 255) + [len(packet) % 255])]
    return page(serial, sequence, flags, granule, laces, b''.join(packets))


def payload(dump):
    return bytes.fromhex(''.join(line.split(':', 1)[1].split('  ', 1)[0]
                                for line in dump.splitlines() if line))


def inputs(stock, samples, work):
    paths = {name: samples / relative for name, relative in (
        ('vorbis', 'ogg-vorbis/chained-meta.ogg'), ('theora', 'ogg/empty_theora_packets.ogv'),
        ('vp8', 'ogg/videotest.ogv'))}

    def store(name, wire):
        path = work / (name + '.ogg')
        path.write_bytes(wire)
        paths[name] = path

    celt = bytearray(60)
    celt[:8] = b'CELT    '
    struct.pack_into('<I', celt, 28, 0x10203040)
    struct.pack_into('<IIII', celt, 36, 48_000, 2, 960, 128)
    tag = b'TITLE=CELT packet'
    comment = struct.pack('<III', 0, 1, len(tag)) + tag
    tail = make_page(834, 2, 4, 1920, [b'\x80\0', b'\x02'])
    for name, count in (('celt', 0), ('celt-extra', 2), ('celt-wrapped', 0xffffffff)):
        struct.pack_into('<I', celt, 56, count)
        store(name, make_page(834, 0, 2, 0, [celt]) + make_page(834, 1, 0, 0, [comment, comment]) + tail)
    store('celt-repeated', make_page(834, 0, 2, 0, [celt]) + make_page(834, 1, 0, 0, [celt, comment]) + tail)
    store('celt-truncated', make_page(834, 0, 2, 0, [celt[:-1]]) + tail)

    opus = split((samples / 'ogg/intro-partial.opus').read_bytes())
    opus_serial, = struct.unpack_from('<I', opus[0], 14)
    serial = opus_serial ^ 0x1234
    head = b'fishead\0' + struct.pack('<HHQQ', 3, 0, 7, 100) + bytes(36)
    bone = bytearray(52)
    bone[:8] = b'fisbone\0'
    struct.pack_into('<I', bone, 12, opus_serial)
    struct.pack_into('<Q', bone, 36, 1000)
    for name, identification, bones in (
            ('skeleton', head, [bone]), ('skeleton-short', head[:15], [bone]),
            ('skeleton-duplicate', head, [bone, bone]), ('skeleton-truncated-bone', head, [bone[:35]]),
            ('skeleton-missing-target', head, [bone[:12] + struct.pack('<I', serial + 1) + bone[16:]])):
        store(name, make_page(serial, 0, 2, 0, [identification]) + opus[0] + make_page(serial, 1, 0, 0, bones)
              + make_page(serial, 2, 4, 0, [b'']) + b''.join(opus[1:]))

    ogm = b'\x01audio\0\0\0' + b'0001' + struct.pack('<IQQIIIHHI', 52, 1250, 1, 1, 0, 16, 1, 2, 16000)
    tags = b'\x03vorbis' + struct.pack('<II', 0, 0) + b'\x01'
    pcm = bytes(range(256))
    pages = [make_page(43, 0, 2, 0, [ogm]), make_page(43, 1, 0, 0, [tags])]
    for i, granule in enumerate((128, 384, 0xffffffffffffffff, 13, 640)):
        pages.append(make_page(43, i + 2, 4 if i == 4 else 0, granule, [b'\x48\x80' + pcm] * 2))
    store('ogm-discontinuous', b''.join(pages))

    # The legacy DirectShow mapping compares 35 of the 36 signature bytes.
    direct = bytearray(136)
    direct[:36] = b'\x01Direct Show Samples embedded in OgX'
    struct.pack_into('<I', direct, 96, 0x05589f81)
    struct.pack_into('<HHII', direct, 124, 1, 1, 8000, 16000)
    store('ogm-old-prefix', make_page(90, 0, 2, 0, [direct])
          + make_page(90, 1, 4, 128, [b'\x48\x80' + pcm, b'\x48\x80' + pcm]))

    # Reuse the original Dirac coded pictures for both registered granule formats.
    raw = samples / 'dirac/vts.profile-main.drc'
    source = raw.read_bytes()
    identification = source[:int.from_bytes(source[5:9], 'big')]
    probe = subprocess.check_output([stock / 'ffprobe', '-v', 'error', '-show_data', '-show_entries',
                                     'packet=pts,dts,flags,data', '-of', 'json', raw])
    pictures = json.loads(probe)['packets'][:8]
    for legacy in (False, True):
        header = b'KW-DIRAC' + struct.pack('>II', 50, 1) if legacy else identification
        pages = [make_page(87, 0, 2, 0, [header])]
        distance = 0
        for sequence, picture in enumerate(pictures, start=1):
            coded = payload(picture['data'])
            distance = 0 if 'K' in picture['flags'] else distance + 1
            dts, pts = picture['dts'], picture['pts']
            granule = ((2 * dts << 31) | (2 * (pts - dts) << 9) | distance) & 0xffffffffffffffff
            if legacy:
                granule = ((sequence - 1) // 5 * 5 << 30) | ((sequence - 1) % 5)
            pages.append(make_page(87, sequence, 4 if sequence == len(pictures) else 0, granule, [coded]))
        store('dirac-legacy' if legacy else 'dirac', b''.join(pages))

    # VfW wraps the Speex identification packet in a two-byte format prefix.
    avi = samples / 'vp5/potter512-400-partial.avi'
    probe = subprocess.check_output([stock / 'ffprobe', '-v', 'error', '-select_streams', 'a:0',
                                     '-show_data', '-show_entries', 'stream=extradata:packet=data',
                                     '-of', 'json', avi])
    speex = json.loads(probe)
    identification = payload(speex['streams'][0]['extradata'])[2:82]
    frames = [payload(packet['data']) for packet in speex['packets'][:8]]
    store('speex', make_page(56, 0, 2, 0, [identification]) + make_page(56, 1, 0, 0, [comment])
          + make_page(56, 2, 0, 1280, frames[:4]) + make_page(56, 3, 4, 2560, frames[4:]))
    return paths


def compare(stock, checked, samples, work):
    work.mkdir(parents=True, exist_ok=True)
    rows = []
    codecs = {name: name for name in ('celt', 'dirac', 'speex', 'theora', 'vorbis', 'vp8')}
    codecs.update({'skeleton': 'opus', 'dirac-legacy': 'dirac', 'ogm-discontinuous': 'pcm_s16le',
                   'ogm-old-prefix': 'pcm_s16le'})
    for name, path in inputs(stock, samples, work).items():
        for pipe in (False, True):
            data = path.read_bytes() if pipe else None
            for seek in (False, True):
                options = ['-read_intervals', '0.001%+#3'] if seek else []
                arguments = ['-v', 'error', '-show_error', '-show_data', '-show_entries', FIELDS,
                             '-of', 'json', *options, 'pipe:0' if pipe else path]
                observations = [subprocess.run([binary / 'ffprobe', *arguments], input=data,
                                               capture_output=True) for binary in (stock, checked)]
                expected, observed = observations
                if (expected.returncode, expected.stdout) != (observed.returncode, observed.stdout):
                    raise ValueError(f'{name} (pipe={pipe}, seek={seek}) differed from stock')
                report = json.loads(expected.stdout)
                streams = [stream.get('codec_name') for stream in report.get('streams', [])]
                if not pipe and not seek and name in codecs:
                    if expected.returncode or codecs[name] not in streams or not report.get('packets'):
                        raise ValueError(f'{name} did not yield the expected reference stream and packets')
                rows.append(dict(input=name, pipe=pipe, seek=seek, status=expected.returncode,
                                 packets=len(report.get('packets', [])),
                                 streams=streams))
    return rows


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    for argument in ('stock', 'checked', 'samples', 'work'):
        parser.add_argument(argument, type=Path)
    args = parser.parse_args()
    rows = compare(args.stock, args.checked, args.samples, args.work)
    (args.work / 'comparison.json').write_text(json.dumps(rows, indent=2) + '\n')
    print(f'{len(rows)} file, pipe and seek comparisons matched stock')
