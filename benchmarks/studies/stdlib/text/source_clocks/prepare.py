"""Build the historical and frozen text regions in both measured link placements."""
from pathlib import Path
import json
import re
import shutil
import subprocess

from benchmarks.studies.stdlib.text.history import prepare as history
from benchmarks.toolchain_sources import issuer_lock

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[4]
NATIVE = ROOT / 'benchmarks/cases/stdlib/text'
KERNEL = {'ascii': 'std_text_ascii_case', 'utf16': 'std_text_utf16_conversion'}
SYMBOL = {'ascii': 'vive_ascii_mut_work', 'utf16': 'vive_utf16_work'}
FLAGS = ['-O3', '-march=x86-64-v3']


def clocked_c(family, body):
    names = ('xatu_ascii_edit_region', 'xatu_ascii_copy_region') if family == 'ascii' else ('xatu_decode_region',)
    for name in names:
        call = r'(?m)^(L[0-9]+:) if \(' + name + r'\(([^\n]+?)\)\) goto (L[0-9]+); goto (L[0-9]+);$'
        if family == 'ascii':
            replacement = r'\1 {xatu_clock_begin(); bool ok=' + name + r'(\2);xatu_clock_end();if(ok)goto \3;goto \4;}'
        else:
            replacement = r'\1 {xatu_clock_begin(); bool success=' + name + r'(\2); xatu_clock_end(); if(success)goto \3; goto \4;}'
        body, visits = re.subn(call, replacement, body)
        if visits != 1:
            raise ValueError(f'{name}: expected one original operation call, found {visits}')
    separator = '' if family == 'ascii' else ' '
    return 'extern void xatu_clock_begin(void),' + separator + 'xatu_clock_end(void);\n' + body


def clocked_rust(family, body):
    edits = [('xatu_ascii_edit_region(std::hint::black_box(&mut text),mode);',
              'let view=std::hint::black_box(text.as_mut_str());xatu_clock_begin();xatu_ascii_edit_region(view,mode);xatu_clock_end();'),
             ('xatu_ascii_copy_region(std::hint::black_box(&text),mode)',
              'let view=std::hint::black_box(text.as_str());xatu_clock_begin();let result=xatu_ascii_copy_region(view,mode);xatu_clock_end();result')] if family == 'ascii' else [
             ('xatu_decode_region(black_box(&input),mode!=0).map_or',
              '{ let slice=black_box(&input); xatu_clock_begin(); let value=xatu_decode_region(slice,mode!=0); xatu_clock_end(); value }.map_or')]
    for old, new in edits:
        if body.count(old) != 1:
            raise ValueError(f'Cannot bind original Rust call {old}')
        body = body.replace(old, new)
    return 'unsafe extern "C" { fn xatu_clock_begin(); fn xatu_clock_end(); }\n' + body


def build(args, family, panel, role):
    out = (args.products or args.cache / 'source-clocks') / family / role
    with issuer_lock(out):
        receipt = out / 'build.json'
        if not receipt.exists():
            out.mkdir(parents=True, exist_ok=True)
            driver = out / 'driver.c'
            shutil.copyfile(HERE / 'inputs' / (family + '_driver.c'), driver)
            origin = Path(panel['original_directory'])
            subprocess.run([args.cc, *FLAGS, '-ffile-prefix-map=' + str(driver) + '=' + str(origin / 'driver.c'),
                            '-c', driver, '-o', out / 'driver.o'], check=True)
            subprocess.run([args.cc, '-c', HERE / 'inputs/padding.S', '-o', out / 'padding.o'], check=True)
            objects = []
            if role in ('original', 'selected'):
                pin = panel['stages'][role]
                products = history.products(args, [pin['stage']])[pin['stage']]
                outlined = next(iter(products.values())).parent / 'outlined.c'
                unit = out / 'clocked.c'
                unit.write_text(clocked_c(family, outlined.read_text()))
                core = history.compiler(args, pin['issuer'])
                subprocess.run([args.cc, *FLAGS, '-std=c11', '-I', core / 'runtime', '-c', unit, '-o', out / 'worker.o'], check=True)
                objects.append(out / 'worker.o')
            elif role == 'rust':
                stage = history.DATA['stages'][panel['stages']['selected']['stage']]
                source = history.source(args, stage['harness']) / 'bench' / history.STANDALONE[stage['kind']][2]
                stock = out / 'stock.rs'
                stock.write_text(clocked_rust(family, source.read_text()))
                subprocess.run([args.rustc, '--edition=2021', '--crate-type=staticlib', '-Copt-level=3',
                                '-Ctarget-cpu=x86-64-v3', '-Cpanic=abort', '--remap-path-prefix',
                                str(stock) + '=' + str(origin / 'stock.rs'), stock, '-o', out / 'stock.a'], check=True)
                objects.append(out / 'stock.a')
            else:
                key = KERNEL[family]
                obj = out / 'worker.o'
                if role == 'cpp':
                    api = 'vive_text_ascii_case' if family == 'ascii' else 'vive_text_utf16_conversion'
                    subprocess.run([args.cxx, *FLAGS, '-std=c++17', '-D' + api + '=' + SYMBOL[family],
                                    '-I', NATIVE / 'shared', '-c', NATIVE / key / 'baseline.cpp', '-o', obj], check=True)
                else:
                    unit = args.prepared / 'kernels' / key / (role + '.c')
                    subprocess.run([args.cc, *FLAGS, '-std=c11', '-Dvive_bench_' + key + '=' + SYMBOL[family],
                                    '-I', args.prepared / 'runtime' / role, '-c', unit, '-o', obj], check=True)
                marks = out / 'marks.o'
                subprocess.run([args.cc, *FLAGS, '-std=c11', '-c', HERE / 'inputs/native_marks.c', '-o', marks], check=True)
                objects.extend([obj, marks])
            linker = args.cxx if role == 'cpp' else args.cc
            for layout, prefix in [('first', []), ('padded', [out / 'padding.o'])]:
                subprocess.run([linker, *prefix, out / 'driver.o', *objects, '-pthread', '-ldl', '-lm',
                                '-o', out / layout], check=True)
            receipt.write_text(json.dumps({'role': role, 'source': panel['stages'].get(role, {}),
                'kernel': KERNEL[family], 'tool': args.rustc if role == 'rust' else linker}, indent=2) + '\n')
    return {layout: out / layout for layout in ('first', 'padded')}
