"""Compare the linked public AVTree API and the original FFmpeg AVL invariant test."""
import argparse
import os
from pathlib import Path
import shlex
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOTS = {'vive_av_tree_find_value', 'vive_av_tree_change', 'vive_av_tree_walk', 'vive_av_tree_free'}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('build', type=Path)
    p.add_argument('--cc', default=os.environ.get('CC', 'clang'))
    args = p.parse_args()
    build = args.build.resolve()
    with tempfile.TemporaryDirectory() as temp:
        transcripts = []
        for mode in ('stock', 'vive'):
            target = build / mode
            config = dict(line.split('=', 1) for line in (target / 'ffbuild/config.mak').read_text().splitlines() if '=' in line)
            seen = subprocess.check_output(['nm', '-u', target / 'libavutil/tree.o'], text=True)
            refs = {row.split()[-1].lstrip('_') for row in seen.splitlines() if row.split()} & ROOTS
            assert refs == (ROOTS if mode == 'vive' else set()), (mode, refs)
            exe = Path(temp) / mode
            subprocess.run([args.cc, '-std=c17', '-I', str(target), '-I', str(target / config['SRC_PATH']),
                            str(HERE / 'client.c'), str(target / 'libavutil/libavutil.a'), '-L' + str(build / 'link'),
                            *shlex.split(config['EXTRALIBS-avutil']), '-o', exe], check=True)
            transcripts.append(subprocess.check_output([exe]))
            subprocess.run(['make', 'libavutil/tests/tree'], cwd=target, check=True)
            invariant = subprocess.run([target / 'libavutil/tests/tree'], capture_output=True, check=True)
            if b'removal failure' in invariant.stderr or b'FATAL' in invariant.stderr:
                raise AssertionError(invariant.stderr[-500:])
        assert transcripts[0] == transcripts[1]
        print(f'{len(transcripts[0].splitlines())} public result, neighbor, ownership and comparator-call observations matched. Both upstream 10,000-step AVL tests passed.')


if __name__ == '__main__':
    main()
