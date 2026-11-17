"""Original WAV, Sony Wave64, SMV and IEC61937 audio inputs for packet comparisons."""
import json
from pathlib import Path
import struct
import subprocess
from w64.fixtures import DATA, FMT, SUFFIX, chunk, document


def riff_chunk(tag, data, endian='<', size=None):
    return tag + struct.pack(endian + 'I', len(data) if size is None else size) + data + bytes(len(data) & 1)


def riff(chunks, endian='<'):
    body = b'WAVE' + b''.join(chunks)
    return (b'RIFF' if endian == '<' else b'RIFX') + struct.pack(endian + 'I', len(body)) + body


def media(out, native, samples):
    out.mkdir(exist_ok=True, parents=True)
    files = {
        'fate-wave64': samples / 'w64/w64-pcm16.w64',
        'fate-smv': samples / 'smv/clock.smv',
        'fate-wav-ac3': samples / 'ac3/diatonis_invisible_order_anfos_ac3-small.wav',
        'fate-wav-200828': samples / 'wav/200828-005.wav',
        'fate-wav-flcl': samples / 'wav/FLCL_Ending_My-short.wav',
    }

    def add(name, suffix, data):
        path = out / (name + suffix)
        path.write_bytes(data)
        files[name] = path
        return path

    smv = files['fate-smv'].read_bytes()
    packets = json.loads(subprocess.check_output([native / 'ffprobe', '-v', 'error', '-select_streams', 'v:0',
                                                 '-show_entries', 'packet=pos,size', '-of', 'json', files['fate-smv']]))['packets']
    assert len(packets) == 2
    for which, item in enumerate(packets):
        at, size = int(item['pos']), int(item['size'])
        assert int.from_bytes(smv[at:at+3], 'little') == size
        add('smv-wide-' + str(which), '.smv', smv[:at] + bytes([255])*3 + smv[at+3:])
    at = int(packets[0]['pos'])
    add('smv-zero', '.smv', smv[:at] + bytes(3) + smv[at+3:])
    add('smv-short', '.smv', smv[:at+201])

    original = files['fate-wave64']
    raw = subprocess.check_output([native / 'ffmpeg', '-v', 'error', '-i', original,
                                   '-map', '0:a:0', '-c', 'copy', '-f', 'data', 'pipe:1'])
    assert len(raw) == 37502
    for endian, name in [('<', 'riff'), ('>', 'rifx')]:
        pcm = raw if endian == '<' else b''.join(raw[i:i+2][::-1] for i in range(0, len(raw), 2))
        desc = struct.pack(endian + 'HHIIHH', 1, 1, 11025, 22050, 2, 16)
        fmt = riff_chunk(b'fmt ', desc, endian)
        first = riff_chunk(b'data', pcm[:4096], endian)
        last = riff_chunk(b'data', pcm[4096:], endian)
        odd = riff_chunk(b'junk', b'odd', endian)
        add(name + '-whole', '.wav', riff([fmt, riff_chunk(b'data', pcm, endian)], endian))
        add(name + '-multi', '.wav', riff([fmt, first, last], endian))
        add(name + '-multi-odd', '.wav', riff([fmt, first, odd, last], endian))
        add(name + '-truncated', '.wav', riff([fmt, riff_chunk(b'data', pcm[:157], endian, 8192)], endian))
        add(name + '-zero-end', '.wav', riff([fmt, first, riff_chunk(b'data', b'', endian), last], endian))
        add(name + '-wrong-limit', '.wav', riff([fmt, first, riff_chunk(b'junk', b'abc', endian, 0xfffffff2), last], endian))
        if endian == '<':
            # ID3v2.4 one uninterpreted byte makes the RIFF start at offset 11.
            add('riff-id3-odd', '.wav', b'ID3\x04\0\0\0\0\0\x01\0' + riff([fmt, first, odd, last]))
    fmt = chunk(FMT, struct.pack('<HHIIHH', 1, 1, 11025, 22050, 2, 16))
    a = chunk(DATA, raw[:4096])
    b = chunk(DATA, raw[4096:22096])
    unknown = chunk(b'junk' + SUFFIX, b'odd')
    add('w64-multi', '.w64', document(fmt, a, b))
    add('w64-multi-odd', '.w64', document(fmt, a, unknown, b))
    for n in [0, 24, 25, 0x7ffffffffffffff7, 0x7ffffffffffffff8, 0xffffffffffffffff]:
        add('w64-continuation-' + str(n), '.w64', document(fmt, a, chunk(b'junk' + SUFFIX, b'abc', n), b))
    add('w64-short-guid', '.w64', document(fmt, a, b'partial GUID'))
    add('w64-truncated', '.w64', document(fmt, chunk(DATA, raw[:157], 24 + 8192)))
    for flag in ['always', 'never']:
        path = out / ('ffmpeg-rf64-' + flag + '.wav')
        subprocess.run([native / 'ffmpeg', '-v', 'error', '-y', '-i', original, '-c:a', 'copy', '-rf64', flag,
                        '-fflags', '+bitexact', '-f', 'wav', path], check=True)
        files[path.stem] = path
    radio = files['ffmpeg-rf64-always'].read_bytes()
    assert radio[:4] == b'RF64'
    add('bw64', '.wav', b'BW64' + radio[4:])
    # Carry the exact original AC-3 IEC61937 bursts over a Wave64 data GUID.
    wire = files['fate-wav-ac3'].read_bytes()
    start = wire.index(b'data') + 8
    n = int.from_bytes(wire[start-4:start], 'little')
    spdif_fmt = chunk(FMT, struct.pack('<HHIIHH', 1, 2, 44100, 176400, 4, 16))
    add('w64-spdif-ac3', '.w64', document(spdif_fmt, chunk(DATA, wire[start:start+n])))
    dts = samples / 'dts/dcadec-suite/core_51_24_48_768_0.dtshd'
    bursts = subprocess.check_output([native / 'ffmpeg', '-v', 'error', '-f', 'dts', '-i', dts,
                                      '-c:a', 'copy', '-f', 'spdif', 'pipe:1'])
    assert len(bursts) >= 4096
    # Probe needs several bursts; these are successive copies of one original
    # segment with complete original DTS packets, without re-encoding.
    bursts *= 8
    stereo = struct.pack('<HHIIHH', 1, 2, 48000, 192000, 4, 16)
    add('wave-spdif-dts', '.wav', riff([riff_chunk(b'fmt ', stereo), riff_chunk(b'data', bursts)]))
    add('w64-spdif-dts', '.w64', document(chunk(FMT, stereo), chunk(DATA, bursts)))
    return files
