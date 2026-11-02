#!/usr/bin/env python3
"""Measure the original generic resampler object and six independently specialized wrappers."""
import argparse
import ctypes as c
import json
from pathlib import Path
import platform
import struct
import subprocess
import sys
import tarfile
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from objects import ROOT, compiler, object_metrics, roles

COST = ROOT / 'core/bench/ieee/cost'
HISTORICAL = 'f48c20ca7404696cc14e44456789ba74cd2b1ce2'
REVISIONS = {'historical': '074e5093265f7db6ff231bdbe16867b93e8ee525',
             'before': 'b5df8260c36f9208b1617c1a51c9fc84aace0bed',
             'after': 'c6014b6e7f871be52ec9aa92c9cd40fdcb63eabd'}
FLAGS = ['-std=gnu11', '-O3', '-march=native', '-frounding-math', '-ffp-contract=off', '-fno-fast-math']
SHAPES = [(width, linear, profile) for width, linear in ((4, 0), (4, 1), (8, 1)) for profile in (0, 5)]


def samples(width, elements, period):
    wire = b''.join(struct.pack('=f' if width == 4 else '=d', ((i * 17 % period) - period // 2) /
                                (period + 0.75)) for i in range(elements))
    return (c.c_uint8 * len(wire)).from_buffer_copy(wire)


def qualified(library):
    checked = 0
    digests = {}
    byte = c.POINTER(c.c_uint8)
    word = c.c_uint64
    signature = [byte, c.c_size_t, byte, c.c_size_t, byte, c.c_size_t, *([word] * 13),
                 c.POINTER(word), c.POINTER(word), c.POINTER(word)]
    for width, linear, profile in SHAPES:
        taps = 32 if linear else 8
        name = f'vive_fixed_{width}_{linear}_{profile}'
        for count in (1, 128):
            observations = []
            for symbol in ('vive_swr_fir_float', name):
                entry = getattr(library, symbol)
                entry.argtypes, entry.restype = signature, c.c_bool
                source = samples(width, count + count // 32 + taps + 4, 131)
                bank = samples(width, (2 + linear) * taps, 251)
                out = (c.c_uint8 * (count * width))()
                cursor = [word() for _ in range(3)]
                ok = entry(source, len(source), bank, len(bank), out, len(out), count, taps, taps, 2, 0,
                           37 if linear else 0, 113, 2, 2 if linear else 0, linear, 0, width, profile,
                           *(c.byref(v) for v in cursor))
                if not ok:
                    raise ValueError(f'{symbol}: refused original {count}-output shape')
                observations.append((bytes(out), tuple(v.value for v in cursor)))
            if observations[0] != observations[1]:
                raise ValueError(f'{name}: output or resampler cursor differs from the generic provider')
            digests[(name, count)] = observations[0]
            checked += len(observations[0][0])
    return digests, checked


def measure(role, core, native, cc, work):
    work.mkdir()
    sources = work / 'source'
    sources.mkdir()
    with tarfile.open(COST / 'inputs/fir.tar.gz') as archive:
        archive.extractall(sources, filter='data')
    if role == 'after':
        for src in (sources / 'clock.vive', sources / 'scalar.vive'):
            src.write_text(src.read_text().replace('import storage\n', '', 1))
    wrapper = sources / 'fixed.vive'
    wrapper.write_text((COST / 'supplement/fixed.vive').read_text().replace(
        '../../ffmpeg-dsp-8184/floating.vive', 'floating.vive'))
    generic = work / 'generic.c'
    with generic.open('wb') as out:
        subprocess.run([native, 'export', sources / 'floating.vive', 'swr_fir_float',
                        'vive_swr_fir_float'], stdout=out, check=True)
    names = [f'fixed_{w}_{l}_{p}' for w,l,p in SHAPES]
    subprocess.run([native, 'export-many', wrapper, work, *[x for n in names for x in (n, 'vive_' + n)]],
                   stdout=subprocess.DEVNULL, check=True)
    rows, objects = {}, []
    for src in [generic, *[work / ('vive_' + n + '.c') for n in names]]:
        obj = src.with_suffix('.o')
        subprocess.run([cc, *FLAGS, '-I', core / 'runtime', '-c', src, '-o', obj], check=True)
        rows[src.stem] = object_metrics(src, obj)
        objects.append(obj)
    library = work / 'observed.so'
    subprocess.run([cc, '-shared', *objects, '-lm', '-o', library], check=True)
    output, count = qualified(c.CDLL(str(library)))
    return {'objects': rows, 'qualified_shapes': len(output), 'qualified_output_bytes': count,
            'fixed_sum_size_text_bytes': sum(rows['vive_' + n]['size_text_bytes'] for n in names)}, output


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--issuer', choices=[*REVISIONS, 'all'], default='all')
    p.add_argument('--core', action='append', default=[], metavar='ROLE=DIR', help='prepared Core source/runtime/nativeC')
    p.add_argument('--cc', default='clang')
    p.add_argument('--lake', default='lake')
    p.add_argument('--cache', type=Path, default=ROOT / '.research-cache/benchmarks/core-footprints')
    p.add_argument('--artifacts', type=Path)
    a = p.parse_args()
    selected = list(REVISIONS) if a.issuer == 'all' else [a.issuer]
    result = {'historical_issuer': HISTORICAL, 'public_issuer_sources': REVISIONS,
              'compiler': subprocess.check_output([a.cc,'--version'],text=True).splitlines()[0],
              'machine': platform.machine(), 'flags': FLAGS, 'arms': {}}
    previous = None
    with tempfile.TemporaryDirectory(prefix='vive-fir-objects-') as temp:
        out = a.artifacts.resolve() if a.artifacts else Path(temp)
        out.mkdir(parents=True, exist_ok=True)
        for role in selected:
            core, native = compiler(role, REVISIONS, roles(a.core), a.cache, a.lake)
            result['arms'][role], checked = measure(role, core, native, a.cc, out / role)
            if previous is not None and previous != checked:
                raise ValueError(f'{role}: finite resampler outputs or cursors differ across issuers')
            previous = checked
        report = json.dumps(result,indent=2) + '\n'
        (out / 'samples.json').write_text(report)
        print(report, end='')


if __name__ == '__main__':
    main()
