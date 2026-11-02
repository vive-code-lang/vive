"""Build the historical image Core exporter from its Git-based Lean source reconstruction."""
from pathlib import Path
import fcntl
import json
import os
import subprocess
import tempfile

from reservation_products.prepare import stage_snapshot

HERE = Path(__file__).resolve().parent/'issuers'


def stage(repo, directory, revision):
    catalog = json.loads((HERE/'sources.json').read_text())
    name, issuer = next((n, s) for n, s in catalog['issuers'].items() if s['revision'] == revision)
    target = directory/name
    if (target/'revision').is_file() and (target/'revision').read_text().strip() == revision:
        return target
    snapshot = dict(files=catalog['files'], revision=revision)
    directory.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=directory) as scratch:
        tree = stage_snapshot(repo,Path(scratch),name,catalog['base'],snapshot,HERE/catalog['common'],with_ffmpeg=False)
        if 'patch' in issuer:
            subprocess.run(['git','apply','--whitespace=nowarn',HERE/issuer['patch']],cwd=tree,
                           env=os.environ|dict(GIT_CEILING_DIRECTORIES=str(tree.parent)),check=True)
        tree.rename(target)
    return target


def exporter(args, revision):
    if 'exporter' in args.tools:
        return args.tools['exporter']
    directory = args.sources/'reservation-products/image-issuers'
    directory.mkdir(parents=True, exist_ok=True)
    with (directory/(revision+'.lock')).open('w') as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        tree = stage(args.repo,directory,revision)
        binary = tree/'core/.lake/build/bin/nativeC'
        if not binary.is_file():
            lake = args.tools.get('lake', 'lake')
            env = os.environ.copy()
            if 'lake' in args.tools:
                env['PATH'] = str(Path(lake).parent) + os.pathsep + env['PATH']
            subprocess.run([lake, 'build', 'nativeC'], cwd=tree/'core', env=env, check=True)
    return binary
