#!/usr/bin/env python3
"""Measure the original audio FIFO exports as separate generated C and ELF object files."""
import argparse
import csv
import ctypes as c
from filecmp import cmp
import json
from pathlib import Path
import platform
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from objects import ROOT, compiler, object_metrics, roles

FLAGS = ['-std=c11', '-O2', '-fPIC']
REVISIONS = {'word': 'bbcd01db95efb49106c22a4e55f0eaa814ea00bc',
             'map': '1352bcf87f0ddfeef20f147e0416f3af86f9611b',
             'before': 'b5df8260c36f9208b1617c1a51c9fc84aace0bed',
             'after': 'c6014b6e7f871be52ec9aa92c9cd40fdcb63eabd'}
PORT = Path('ports/ffmpeg/avutil/fifo')
MAP = 'map fifo_bytes u8 u8 word_identity'


def source_tree(work, cohort, issuer):
    src = work / PORT
    std = work / 'core/std'
    src.mkdir(parents=True)
    std.mkdir(parents=True)
    for name in ('byte_io.vive', 'ring_ranges.vive'):
        text = (HERE / 'inputs' / name).read_text()
        if issuer == 'after':
            text = text.replace('import storage\n', '', 1)
        (std / name).write_text(text)
    source = src / 'fifo.vive'
    shutil.copyfile(HERE / 'inputs/fifo.vive', source)
    if cohort == 'b2d4-map':
        subprocess.run(['git','apply','--no-index', HERE / 'inputs/fifo-alias-repair.patch'], cwd=src, check=True)
    if cohort in ('word-local', 'word-library'):
        word = (ROOT / 'core/bench/byte-copy/word.vive').read_text()
        body = word[word.index('proc word_copy '):]
        text = source.read_text()
        if cohort == 'word-local':
            text = text.replace(MAP, body.replace('proc word_copy ', 'proc fifo_bytes ', 1))
        else:
            prefix = '' if issuer == 'after' else 'import storage\n'
            (std / 'byte_copy.vive').write_text(prefix + body.replace('proc word_copy ', 'proc byte_copy ', 1))
            text = 'import ../../../../core/std/byte_copy.vive\n' + text.replace(MAP, '').replace('call fifo_bytes ', 'call byte_copy ')
        source.write_text(text)
    return source


def qualify(lib):
    ptr, word = c.POINTER(c.c_uint8), c.c_uint64
    common = [ptr, c.c_size_t, ptr, c.c_size_t]
    write, peek = lib.vive_fifo_write_data, lib.vive_fifo_peek_data
    write.argtypes, write.restype = [*common, *([word] * 5), c.POINTER(word)], c.c_bool
    peek.argtypes, peek.restype = [*common, *([word] * 6), c.POINTER(word)], c.c_bool
    output_bytes = 0
    shapes = [(4, 5, 3, 4), (1, 9, 8, 7), (8, 5, 3, 4)]
    for width, capacity, head, count in shapes:
        data = bytes((i * 17 + 5) & 255 for i in range(width * count))
        source = (c.c_uint8 * len(data)).from_buffer_copy(data)
        ring = (c.c_uint8 * (width * capacity))(*([165] * (width * capacity)))
        expected = bytearray(bytes(ring))
        for item in range(count):
            off = width * ((head + item) % capacity)
            expected[off:off+width] = data[item*width:(item+1)*width]
        n = word()
        ok = write(source, len(source), ring, len(ring), width, capacity, head, 0, count, c.byref(n))
        if not ok or n.value != count or bytes(ring) != expected:
            raise ValueError('wrapped FIFO write differs from the independent ring model')
        dest = (c.c_uint8 * len(data))()
        ok = peek(ring, len(ring), dest, len(dest), width, capacity, head, count, 0, count, c.byref(n))
        if not ok or n.value != (head + count) % capacity or bytes(dest) != data:
            raise ValueError('wrapped FIFO peek differs from the original complete input')
        if write(source, len(source), ring, len(ring), width, capacity, head, count, capacity, c.byref(n)):
            raise ValueError('oversized FIFO write was accepted')
        if bytes(ring) != expected:
            raise ValueError('refused FIFO write changed its backing')
        output_bytes += len(data) + len(ring)
    return {'wrapped_transfers': len(shapes), 'refused_writes': len(shapes), 'qualified_bytes': output_bytes}


def group(core, native, issuer, cohort, names, cc, work):
    source = source_tree(work, cohort, issuer)
    objects = {}
    for name in names:
        unit = work / (name + '.c')
        obj = work / (name + '.o')
        with unit.open('wb') as out:
            subprocess.run([native, 'export', source, name, 'vive_' + name,
                            '--trust-foreign-module', source], stdout=out, check=True)
        subprocess.run([cc, *FLAGS, '-I', core / 'runtime', '-c', unit, '-o', obj], check=True)
        objects[name] = object_metrics(unit, obj)
    lib = work / 'observed.so'
    subprocess.run([cc, '-shared', work/'fifo_write_data.o', work/'fifo_peek_data.o', '-o', lib], check=True)
    return {'objects': objects, 'qualification': qualify(c.CDLL(str(lib)))}


def units():
    with (HERE / 'history/fifo-units.tsv').open() as handle:
        rows = list(csv.DictReader(handle, delimiter='\t'))
    old = [r['export'] for r in rows if r['revision'] == 'd969']
    new = [r['export'] for r in rows if r['revision'] == 'b2d4']
    return {'d969-map': old, 'b2d4-map': new, 'word-local': old, 'word-library': old}


def pair(root, left, right, names):
    return {name: {ext: cmp(root / left / (name + ext), root / right / (name + ext), shallow=False)
                   for ext in ('.c', '.o')} for name in names}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--issuer', choices=['historical', 'before', 'after', 'all'], default='all')
    p.add_argument('--core', action='append', default=[], metavar='ROLE=DIR',
                   help='prepared word, map, before or after Core compiler/runtime')
    p.add_argument('--cc', default='gcc-13')
    p.add_argument('--lake', default='lake')
    p.add_argument('--cache', type=Path, default=ROOT / '.research-cache/benchmarks/core-footprints')
    p.add_argument('--artifacts', type=Path)
    a = p.parse_args()
    override, names = roles(a.core), units()
    roles_to_run = ['historical','before','after'] if a.issuer=='all' else [a.issuer]
    prepared = {}
    result = {'issuers': REVISIONS, 'flags': FLAGS, 'machine': platform.machine(),
              'compiler': subprocess.check_output([a.cc,'--version'],text=True).splitlines()[0], 'arms': {}}
    with tempfile.TemporaryDirectory(prefix='vive-fifo-objects-') as temp:
        out = a.artifacts.resolve() if a.artifacts else Path(temp)
        out.mkdir(parents=True, exist_ok=True)
        for arm in roles_to_run:
            groups = list(names) if arm == 'historical' else ['d969-map','b2d4-map','word-library']
            result['arms'][arm] = {}
            for cohort in groups:
                issuer = ('word' if cohort.startswith('word-') else 'map') if arm == 'historical' else arm
                if issuer not in prepared:
                    prepared[issuer] = compiler(issuer, REVISIONS, override, a.cache, a.lake)
                result['arms'][arm][cohort] = group(*prepared[issuer], issuer, cohort, names[cohort], a.cc,
                                                     out/arm/cohort)
        if 'historical' in roles_to_run:
            result['word_control_byte_identity'] = pair(out, 'historical/word-local', 'historical/word-library',
                                                        names['word-local'])
        if 'before' in roles_to_run and 'after' in roles_to_run:
            result['unification_byte_identity'] = {g: pair(out,'before/'+g,'after/'+g,names[g])
                                                   for g in result['arms']['before']}
            imports = {}
            for cohort in result['arms']['before']:
                imports[cohort] = {}
                for arm in ('before','after'):
                    imports[cohort][arm] = {}
                    for name in ('fifo_write_data','fifo_peek_data'):
                        symbols = subprocess.check_output(['nm','-u',out/arm/cohort/(name+'.o')],text=True)
                        imports[cohort][arm][name] = [line.split()[-1] for line in symbols.splitlines()]
            result['copy_imports'] = imports
        report = json.dumps(result,indent=2) + '\n'
        (out / 'samples.json').write_text(report)
        print(report, end='')


if __name__ == '__main__':
    main()
