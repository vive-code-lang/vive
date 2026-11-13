"""Run one whole-message Surface CRC beside bitwise Core, stdlib and native controls."""
import argparse
from dataclasses import replace
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
from benchmarks.build import lake_for
from benchmarks.catalog import Case
from benchmarks.measure import sample


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('source', type=Path, nargs='?', default=ROOT/'surface/tests/algorithms/crc32/candidate.vive')
    parser.add_argument('--out', type=Path)
    parser.add_argument('--built', type=Path, help='bench check crc32-* output')
    parser.add_argument('--entry', default='whole')
    parser.add_argument('--provider', type=Path, default=ROOT/'surface/tests/libraries/borrowed-bytes/helpers/provider.vive')
    args = parser.parse_args()
    if sys.platform == 'darwin':
        os.environ.setdefault('MACOSX_DEPLOYMENT_TARGET', '14.0')
    if args.out:
        directory = args.out.resolve()
        directory.mkdir(parents=True)
    else:
        directory = Path(tempfile.mkdtemp(prefix='vive-crc-'))
    print(f'CRC artifacts in {directory}', flush=True)
    if args.built is None:
        args.built = directory/'controls'
        subprocess.run([ROOT/'benchmarks/bench', 'check', 'crc32-*', '--after', ROOT,
                        '--out', args.built], check=True)
    native = ROOT/'core/.lake/build/bin/nativeC'
    def whole(name, source, entry, provider):
        work = directory/name
        work.mkdir()
        subprocess.run([ROOT/'surface/vive', 'emit-core-export', source, '--entry', entry,
                        '--core-library', provider, '--core-query', 'compiled', '--lake',
                        lake_for(ROOT/'core', None), '--output', work/'surface.vive'], check=True)
        wrapper = work/'adapter.vive'
        # The continuation driver observes unfinalized state. The whole-message shape
        # fixes the seed, and this adapter removes the public final XOR.
        wrapper.write_text("""import surface.vive

proc update in data:bytes seed:word result?:word ok = result err =
  locals tag?:word crc?:word
  call surface_export data tag crc ?
  eq tag 1 ?
  xor result crc 0xffffffff
  return ok
end
""")
        return wrapper

    surface = whole('algorithm', args.source, args.entry, args.provider)
    library = whole('library', HERE/'stdlib.vive', 'whole', HERE/'provider.vive')
    asm = ROOT/'core/std/native/crc32.vive'
    native_options = ['--use-module', ROOT/'core/std/crc32.vive', asm, '--trust-asm-module', asm]
    build = json.loads((args.built/'build.json').read_text())
    product = build['products']['std_crc32'].copy()
    product['arms'] = dict(product['arms'])
    product['arms']['native-core'] = build['products']['std_crc32_native']['arms']['after']
    for name, binding in build['products']['std_crc32_native']['arms'].items():
        if name in ('cpp', 'rust'):
            product['arms']['native-'+name] = binding
    variants = [('surface', surface, 'update', []),
                ('surface-scalar', surface, 'update', ['--without', 'derived-folds']), ('bitwise-core', HERE/'bit_steps.vive', 'update_bits', []),
                ('surface-stdlib', library, 'update', []), ('surface-native', library, 'update', native_options)]
    for name, path, procedure, options in variants:
        unit = directory/(name+'.c')
        lib = directory/(name+'.so')
        with unit.open('w') as out:
            subprocess.run([native, 'export', path, procedure, 'vive_crc', *options], check=True, stdout=out)
        subprocess.run([os.environ.get('CC', 'clang'), '-std=c11', '-O3', '-fPIC', '-shared',
                        '-I', ROOT/'core/runtime', unit, '-o', lib], check=True)
        product['arms'][name] = {'library': str(lib), 'symbol': 'vive_crc'}
    for row in build['cases']:
        case = Case(**row)
        if case.kernel != 'std_crc32':
            continue
        case = replace(case, shape='whole-'+case.shape)
        result = sample(case, product, 12, 2, 20261112)
        (directory/(case.name+'.json')).write_text(json.dumps(result)+'\n')
        print(case.name, result['ns_per_unit'], flush=True)


if __name__ == '__main__':
    main()
