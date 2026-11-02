"""Stage archived source and build the registered filters with their original drivers."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

UPSTREAM = '239f2c733de417201d7ad3b3b8b0d9b63285b2b1'
PROFILES = {
    'h264-annexb': ('514ba02ae', 'h264_annexb'),
    'h264-baseline': ('c1985a1ad', 'h264_annexb'),
    'hevc-annexb': ('d723c42f8', 'hevc_annexb'),
    'vvc-annexb': ('d4251cf18', 'vvc_annexb'),
    'mjpega': ('416bf1dca', 'mjpegadump'),
    'jfif': ('e016635d8', 'mjpeg2jpeg'),
    'jfif-previous': ('e016635d8^', 'mjpeg2jpeg'),
    'imx': ('c402682fc', ''),
}


def unpack(repo, target, revision, paths):
    present = subprocess.check_output(['git', '-C', repo, 'ls-tree', '--name-only', revision, *paths],
                                      text=True).splitlines()
    if present:
        with tempfile.TemporaryFile() as archive:
            subprocess.run(['git', '-C', repo, 'archive', revision, *present], stdout=archive, check=True)
            archive.seek(0)
            subprocess.run(['tar', '-xf', '-', '-C', target], stdin=archive, check=True)


def stage_runtime(repo, target, recovery, name, snapshot):
    receipt = target / 'runtime-revision'
    if receipt.is_file() and receipt.read_text().strip() == snapshot['revision']:
        return
    with tempfile.TemporaryDirectory(dir=target) as temporary:
        tree = Path(temporary)
        unpack(repo, tree, snapshot['runtime_base'], ['core/runtime'])
        subprocess.run(['git', 'apply', '--whitespace=nowarn', recovery / (name + '-runtime.patch')],
                       cwd=tree, env=dict(os.environ, GIT_CEILING_DIRECTORIES=str(tree.parent)), check=True)
        shutil.copytree(tree / 'core/runtime', target / 'core/runtime', dirs_exist_ok=True)
    receipt.write_text(snapshot['revision'] + '\n')


def stage(repo, sources, name):
    recovery = Path(__file__).resolve().parent / 'recovery'
    restored = name in ('h264-annexb', 'h264-compiler', 'h264-baseline', 'h264-external-compiler')
    if restored:
        snapshot = json.loads((recovery/'revisions.json').read_text())[name]
        revision = snapshot['revision']
    else:
        revision = subprocess.check_output(['git', '-C', repo, 'rev-parse', PROFILES[name][0]], text=True).strip()
    target = sources / name
    target.mkdir(parents=True, exist_ok=True)
    if restored and 'runtime_base' in snapshot:
        stage_runtime(repo, target, recovery, name, snapshot)
    receipt = target / 'revision'
    if receipt.is_file() and receipt.read_text().strip() == revision:
        return
    if restored:
        if 'based_on' in snapshot:
            parent = snapshot['based_on']
            stage(repo, sources, parent)
            for relative in snapshot['files']:
                (target/relative).parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(sources/parent/relative, target/relative)
        for public, paths in snapshot['public_sources'].items():
            unpack(repo, target, public, paths)
        subprocess.run(['git', 'apply', '--whitespace=nowarn', recovery/(name+'.patch')], cwd=target,
                       env=dict(os.environ, GIT_CEILING_DIRECTORIES=str(target.parent)), check=True)
        for relative in snapshot.get('records', []):
            shutil.copyfile(recovery/Path(relative).name, target/relative)
    else:
        paths = ['LICENSE', 'NOTICE', 'core/std', 'core/runtime', 'ports/ffmpeg/bsf',
                 'ports/ffmpeg/upstream', 'ports/ffmpeg/avutil/local_exports.py', 'ports/ffmpeg/avutil/local_exports.h',
                 'ports/ffmpeg/reference.py', 'ports/ffmpeg/fixtures.py',
                 'ports/ffmpeg/native_exports.py', 'ports/ffmpeg/pipe_test.py']
        unpack(repo, target, revision, paths)
    receipt.write_text(revision + '\n')


def build(args, item):
    name, arm = item.split('/')
    _, family = PROFILES[name]
    source = args.sources / name
    core = source / 'core'
    local = family and name != 'h264-baseline' and not args.external
    directory = name+'-external' if args.external and name != 'h264-baseline' else name
    out = args.cache / 'historical' / directory
    out.mkdir(parents=True, exist_ok=True)
    common = ['--archive', args.archive, '--core', core, '--out', out, '--cc', args.cc, '-j', args.jobs]
    if family:
        flags = [arm, *common, '--native', args.native_c]
        if arm == 'vive' and local:
            flags.append('--local-exports')
    else:
        compiler = core / '.lake/build/bin/nativeC'
        compiler.parent.mkdir(parents=True, exist_ok=True)
        if arm == 'vive' and compiler.resolve() != args.native_c:
            compiler.unlink(missing_ok=True)
            compiler.symlink_to(args.native_c)
        flags = ['--mode', arm, *common]
    driver = source / 'ports/ffmpeg/bsf' / family / 'build.py'
    log = out / (arm + '.log')
    print(f'{name}/{arm} → {log}', flush=True)
    with log.open('w') as stream:
        status = subprocess.run(list(map(str, [sys.executable, driver, *flags])),
                                stdout=stream, stderr=subprocess.STDOUT).returncode
    if status == 0:
        receipt = dict(ffmpeg_revision=UPSTREAM, vive_revision=(source/'revision').read_text().strip(),
                       profile='upstream' if arm == 'stock' else 'registered caller-local' if local else 'registered external')
        (out / arm / 'registered.json').write_text(json.dumps(receipt, indent=2) + '\n')
    return status


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('action', choices=['stage', 'build'])
    parser.add_argument('items', nargs='+', help='profile for stage, profile/{stock,vive} for build')
    parser.add_argument('--repo', type=Path, default=Path.cwd())
    parser.add_argument('--sources', type=Path, required=True)
    parser.add_argument('--cache', type=Path)
    parser.add_argument('--archive', type=Path)
    parser.add_argument('--native-c', type=Path)
    parser.add_argument('--external', action='store_true', help='build the historical external checked archive')
    parser.add_argument('--cc', default='clang')
    parser.add_argument('--jobs', type=int, default=6)
    parser.add_argument('--parallel', type=int, default=2)
    args = parser.parse_args()
    args.sources = args.sources.resolve()
    if args.action == 'stage':
        for name in args.items:
            stage(args.repo, args.sources, name)
        return
    if not all((args.cache, args.archive, args.native_c)):
        parser.error('build needs --cache, --archive and --native-c')
    args.cache, args.archive, args.native_c = (p.resolve() for p in (args.cache, args.archive, args.native_c))
    with ThreadPoolExecutor(max_workers=args.parallel) as pool:
        statuses = list(pool.map(lambda item: build(args, item), args.items))
    raise SystemExit(any(statuses))


if __name__ == '__main__':
    main()
