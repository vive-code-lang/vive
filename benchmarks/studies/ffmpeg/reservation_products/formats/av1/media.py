# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Restore the original six IVF films and serialize their three original wire forms."""
import json
from pathlib import Path
import struct
import urllib.request

HERE = Path(__file__).resolve().parent
FILMS = ('av1-1-b10-23-film_grain-50', 'av1-1-b8-02-allintra', 'av1-1-b8-03-sizedown',
         'decode_model', 'r210-source', 'seq_hdr_op_param_info')
FATE = 'https://raw.githubusercontent.com/luke-cha/fate-suite/2ce757f11e2c5fbf74ff470bb3db71212f2dc7fa/video/av1/'


def leb(value):
    data = bytearray()
    while value >= 128:
        data.append(128 | (value & 127))
        value >>= 7
    data.append(value)
    return bytes(data)


def units(frame):
    pos = 0
    while pos < len(frame):
        start = pos
        pos += 1 + bool(frame[start] & 4)
        header = frame[start:pos]
        length = 0
        shift = 0
        while True:
            byte = frame[pos]
            pos += 1
            length |= (byte & 127) << shift
            if byte < 128:
                break
            shift += 7
        end = pos + length
        yield frame[start:end], bytes([header[0] & ~2]) + header[1:] + frame[pos:end]
        pos = end


def wire_forms(ivf):
    raw, sized, implicit = bytearray(), bytearray(), bytearray()
    pos = 32
    while pos < len(ivf):
        size = int.from_bytes(ivf[pos:pos+4], 'little')
        frame = ivf[pos+12:pos+12+size]
        pos += 12 + size
        raw.extend(frame)
        obus = list(units(frame))
        for target, index in ((sized, 0), (implicit, 1)):
            frame_unit = b''.join(leb(len(pair[index])) + pair[index] for pair in obus)
            temporal_unit = leb(len(frame_unit)) + frame_unit
            target.extend(leb(len(temporal_unit)) + temporal_unit)
    return {'obu': raw, 'annex-sized': sized, 'annex-implicit': implicit}


def restore(directory, inputs):
    directory.mkdir(parents=True, exist_ok=True)
    for film in FILMS:
        ivf = directory / (film + '.ivf')
        if film in inputs:
            data = inputs[film].read_bytes()
        elif ivf.is_file():
            data = ivf.read_bytes()
        elif film == 'r210-source':
            data = (HERE / 'r210-source.ivf').read_bytes()
        else:
            data = urllib.request.urlopen(FATE + film + '.mp4').read()
        ivf.write_bytes(data)
        for form, body in wire_forms(data).items():
            (directory / (film + '-' + form + '.bin')).write_bytes(body)
    for extent, limit in (('whole', None), ('first-2KiB', 2048)):
        records = [(directory / (film + '-obu.bin')).read_bytes()[:limit] for film in FILMS]
        (directory / (extent + '.card')).write_bytes(struct.pack('<I', len(records)) +
            b''.join(struct.pack('<II', 0, len(record)) + record for record in records))
    for role, rows in json.loads((HERE / 'sequence-cards.json').read_text()).items():
        target = directory / role
        target.mkdir(exist_ok=True)
        for name, value in rows.items():
            (target / name).write_bytes(bytes.fromhex(value))
