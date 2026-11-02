#!/usr/bin/env python3
"""Build matched C controls for the empty recursive activation-frame call."""
import argparse
import json
from pathlib import Path
import platform
import re
import subprocess

HERE = Path(__file__).resolve().parent
SYMBOL = 'vive_bench_activation_frames'


def products(out):
    suffix = '.dylib' if platform.system() == 'Darwin' else '.so'
    return {name: str((out / (name + suffix)).resolve()) for name in ('zero-shortcut', 'direct-output')}


def check_faults(out):
    return subprocess.check_output([out / 'check-faults'], text=True).strip()


def build(prepared, built, out, cc):
    out.mkdir(parents=True, exist_ok=True)
    darwin = platform.system() == 'Darwin'
    flags = ['-O3', '-mcpu=native' if platform.machine().lower() in ('arm64', 'aarch64') else '-march=native', '-fPIC', '-pthread']
    runtime = prepared / 'runtime/after'
    original_path = prepared / 'kernels/activation_frames/after.c'
    source = original_path.read_text()
    entry = re.search(r'bool ' + SYMBOL + r'\(uint64_t x0, uint64_t \*result\) \{\n(.*?)\n\}', source, re.S)
    if not entry:
        raise ValueError('the emitted activation-frame ABI did not match the recorded root')
    call = re.search(r'if \(!([A-Za-z0-9_]+)\(x0, &[A-Za-z0-9_]+\)\) return false;', entry[1])
    if not call:
        raise ValueError('the selected compiler already renders the observed output transfer differently')
    bodies = {'zero-shortcut': '  if (!x0) { *result = 5; return true; }\n' + entry[1],
              'direct-output': '  return ' + call[1] + '(x0, result);'}
    variants = products(out)
    for name, body in bodies.items():
        unit = out / (name + '.c')
        obj = out / (name + '.o')
        unit.write_text(source[:entry.start(1)] + body + source[entry.end(1):])
        subprocess.run([cc, *flags, '-std=c11', '-I', runtime, '-c', unit, '-o', obj], check=True)
        subprocess.run([cc, '-dynamiclib' if darwin else '-shared', '-pthread', obj, built / 'native/runtime-after.o',
                        '-o', variants[name]], check=True)
    objects = []
    for name, unit in [('original', original_path), ('zero_shortcut', out / 'zero-shortcut.c'),
                       ('direct_output', out / 'direct-output.c')]:
        obj = out / (name + '-check.o')
        subprocess.run([cc, *flags, '-std=c11', '-D' + SYMBOL + '=' + name, '-include', HERE / 'hooks.h',
                        '-I', runtime, '-c', unit, '-o', obj], check=True)
        objects.append(obj)
    check = out / 'check-faults'
    subprocess.run([cc, *flags, HERE / 'zero_compare.c', *objects, built / 'native/runtime-after.o', '-o', check], check=True)
    return variants, check_faults(out)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--prepared', required=True, type=Path)
    parser.add_argument('--built', required=True, type=Path)
    parser.add_argument('--out', required=True, type=Path)
    parser.add_argument('--cc', default='clang')
    args = parser.parse_args()
    products, witness = build(args.prepared, args.built, args.out, args.cc)
    print(witness)
    print(json.dumps(products, indent=2))


if __name__ == '__main__':
    main()
