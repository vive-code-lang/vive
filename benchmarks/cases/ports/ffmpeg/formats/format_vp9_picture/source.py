# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Compile the original parser tape and public AVParser fields into a read-only native workload."""
from pathlib import Path
import struct
import tarfile


def write_source(root, work):
    return Path(__file__).with_name('kernel.vive')


def write_fixtures(root, work, prepared):
    asset = root / 'benchmarks/studies/ffmpeg/reservation_products/formats/vp9-reorder-parser/tapes.tar.xz'
    lines = ['#pragma once', '#include <cstddef>', '#include <cstdint>',
             'struct Picture { std::size_t offset, size; int profile, key; };']
    with tarfile.open(asset) as archive:
        for shape in ('real', 'classes'):
            source = archive.extractfile('parser-' + shape + '.bin')
            gold = archive.extractfile('parser-' + shape + '.records')
            payload, pictures = bytearray(), []
            while header := source.read(28):
                size, _, _, _ = struct.unpack('<Iqqq', header)
                data = source.read(size)
                fields = list(map(int, gold.readline().split()))
                if gold.read(fields[1]) != data or fields[1] != size:
                    raise ValueError((shape, len(pictures), 'original AVParser output differs from input'))
                pictures.append((len(payload), size, fields[3], fields[5]))
                payload += data
            if gold.read():
                raise ValueError((shape, 'extra original parser records'))
            lines.append('static const std::uint8_t ' + shape + '_bytes[] = {')
            for off in range(0, len(payload), 20):
                lines.append('    ' + ', '.join(str(b) for b in payload[off:off+20]) + ',')
            lines.append('};')
            lines.append('static const Picture ' + shape + '_pictures[] = {')
            lines.extend('    {%d, %d, %d, %d},' % p for p in pictures)
            lines.append('};')
    (prepared / 'pictures.hpp').write_text('\n'.join(lines) + '\n')
