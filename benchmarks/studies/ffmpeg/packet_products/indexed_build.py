"""Rebuild the measured indexed application, then relink the original matched C writer."""
import argparse
import json
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile
from unittest.mock import patch

PRODUCT = '304904961c76760c7c79b438c233695dea2b5970'
STUDY = 'f9a30c072e0c321762b3f48801b268d346f2004f'


def stage(repo, target):
    target.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryFile() as archive:
        subprocess.run(['git', '-C', repo, 'archive', PRODUCT, 'LICENSE', 'NOTICE', 'core/std',
                        'core/runtime', 'ports/ffmpeg'], stdout=archive, check=True)
        archive.seek(0)
        subprocess.run(['tar', '-xf', '-', '-C', target], stdin=archive, check=True)
    control = target / 'ports/ffmpeg/mkv_mux/bench/control.py'
    control.parent.mkdir(parents=True, exist_ok=True)
    control.write_bytes(subprocess.check_output(['git', '-C', repo, 'show',
        STUDY + ':ports/ffmpeg/mkv_mux/bench/control.py']))
    (target/'revision').write_text(PRODUCT + '\n')


def build(source, out, stock, native, cc):
    upstream = runpy.run_path(str(source/'ports/ffmpeg/reference.py'))['REVISION']

    checked, control = out/'vive', out/'control'
    checked.mkdir(parents=True, exist_ok=True)
    control.mkdir(exist_ok=True)
    driver = source / 'ports/ffmpeg/build.py'
    commands = []
    run = subprocess.run

    def record(argv, **kwargs):
        result = run(argv, **kwargs)
        commands.append(dict(argv=list(map(str, argv)), cwd=str(kwargs.get('cwd', Path.cwd()))))
        return result

    argv = [driver, '--cc', cc, '--out', checked, '--native-c', native,
            '--ffmpeg-build', stock, '--parallel-recode']
    with patch.object(sys, 'argv', list(map(str, argv))), patch.object(subprocess, 'run', record):
        runpy.run_path(str(driver), run_name='__main__')
    journal = out / 'commands.json'
    journal.write_text(json.dumps({'commands':commands}, indent=2) + '\n')
    run([sys.executable, source/'ports/ffmpeg/mkv_mux/bench/control.py',
         '--build-journal', journal, '--output', control/'vive-ffmpeg',
         '--receipt', control/'writer-link.json'], check=True)
    for directory, profile in [(checked, 'indexed checked writer'), (control, 'matched FFmpeg C writer')]:
        receipt = dict(ffmpeg_revision=upstream, vive_revision=PRODUCT, profile=profile,
                       study_revision=STUDY, native_c=str(native), ffmpeg_build=str(stock))
        (directory/'registered.json').write_text(json.dumps(receipt, indent=2) + '\n')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('action', choices=['stage','build'])
    parser.add_argument('--sources', type=Path, required=True)
    parser.add_argument('--repo', type=Path, default=Path.cwd())
    parser.add_argument('--cache', type=Path)
    parser.add_argument('--stock-build', type=Path)
    parser.add_argument('--native-c', type=Path)
    parser.add_argument('--cc', default='clang')
    args = parser.parse_args()
    target = args.sources.resolve()/'indexed-mkv'
    if args.action == 'stage':
        stage(args.repo, target)
    else:
        if not all((args.cache, args.stock_build, args.native_c)):
            parser.error('build needs --cache, --stock-build and --native-c')
        build(target, args.cache.resolve()/'historical/indexed-mkv', args.stock_build.resolve(),
              args.native_c.resolve(), args.cc)


if __name__ == '__main__':
    main()
