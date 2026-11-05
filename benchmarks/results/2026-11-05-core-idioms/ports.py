"""Compare the same two production callers in two compiler/source checkouts."""
import argparse
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('before', type=Path)
    parser.add_argument('after', type=Path)
    parser.add_argument('output', type=Path)
    parser.add_argument('--before-tools', type=Path)
    parser.add_argument('--cc', default='clang')
    args = parser.parse_args()
    out = args.output.resolve()
    out.mkdir(parents=True, exist_ok=True)
    inputs = [('ffmpeg/opus/packet.vive', 'opus_head', 'header'),
              ('defradb/bootstrap_typed_fields/witness.vive', 'inspect', 'field')]
    clock = ['-std=c11', '-O3']
    hooks = HERE.parent/'2026-11-04-places-variants'/'allocations.h'
    objects = {'runtime': [], 'allocations': []}
    for label, repo in [('before', args.before.resolve()), ('after', args.after.resolve())]:
        tools = args.before_tools if label == 'before' and args.before_tools else repo/'core/.lake/build/bin'
        for source, entry, symbol in inputs:
            unit = out/f'{label}_{symbol}.c'
            with unit.open('w') as f:
                subprocess.run([tools/'nativeC', 'export', repo/'ports'/source, entry,
                                f'vive_{label}_{symbol}'], stdout=f, check=True)
            for mode in objects:
                obj = out/f'{unit.stem}-{mode}.o'
                extra = ['-include', hooks] if mode == 'allocations' else []
                subprocess.run([args.cc, *clock, *extra, '-I', repo/'core/runtime', '-c', unit, '-o', obj], check=True)
                objects[mode].append(obj)
    for lane, inputs in objects.items():
        for order, linked in [('forward', inputs), ('reverse', list(reversed(inputs)))]:
            exe = out/f'{lane}-{order}'
            subprocess.run([args.cc, *clock, HERE/'ports.c', *linked, '-o', exe], check=True)
            with (out/f'{exe.name}.csv').open('w') as report:
                subprocess.run([exe, '1' if lane == 'allocations' else '18'], stdout=report, check=True)


if __name__ == '__main__':
    main()
