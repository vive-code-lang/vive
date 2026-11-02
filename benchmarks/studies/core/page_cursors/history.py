"""Restore the three nativeC issuers that qualified local byte cursors."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[3]
BASE = 'a0559ad92ca021b372a21837f83d87053c74d618'
PARENT = '0ecfb9c84520adbd842984539fb3a367c74511d7'
SELECTED = 'e0973beb73320a4bab64dbb70f20cee0c45a2a31'
PUBLIC = '400cf892cb6e374065caf2701b89e1e4a0a052eb'
ROLES = ('parent', 'broad', 'selected')


def archive(repo, revision, paths, destination):
    destination.mkdir(parents=True, exist_ok=True)
    source = subprocess.run(['git', '-C', repo, 'archive', revision, *paths], check=True, stdout=subprocess.PIPE)
    subprocess.run(['tar', '-x', '-C', destination], input=source.stdout, check=True)


def port_sources(repo):
    paths = subprocess.check_output(['git', '-C', repo, 'ls-tree', '-r', '--name-only',
                                     PUBLIC, 'ports', 'core/std'], text=True).splitlines()
    return [p for p in paths if p.endswith('.vive')]


def restore(repo, cache):
    parent = cache / 'parent'
    if not (parent / 'revision').exists():
        roots = ['core/Vive', 'core/Vive.lean', 'core/NativeMain.lean', 'core/lake-manifest.json',
                 'core/lakefile.toml', 'core/lean-toolchain', 'core/runtime', 'core/std']
        archive(repo, BASE, roots, parent)
        subprocess.run(['patch', '-s', '-p1', '-i', HERE / 'history/page-parent.patch'], cwd=parent, check=True)
        (parent / 'revision').write_text(PARENT + '\n')
    for role in ('selected', 'broad'):
        root = cache / role
        if (root / 'revision').exists():
            continue
        shutil.copytree(parent / 'core', root / 'core', dirs_exist_ok=True, ignore=shutil.ignore_patterns('.lake'))
        subprocess.run(['patch', '-s', '-p1', '-i', HERE / 'history/local-cursors.patch'], cwd=root, check=True)
        revision = SELECTED
        if role == 'broad':
            path = root / 'core/Vive/Values/Native/PostTestedSpans.lean'
            gate = '  if s.fields.length == 2 && slots.length == 1 then return []\n'
            path.write_text(path.read_text().replace(gate, ''))
            revision = PARENT + ' + original broad cursor lowering'
        (root / 'revision').write_text(revision + '\n')


def products(repo, cache, packet, lake, roles=ROLES):
    restore(repo, cache)
    if packet:
        archived = {'parent': packet / 'parent/final-nativeC', 'broad': packet / 'evidence/cursor-nativeC',
                    'selected': packet / 'evidence/selected-nativeC'}
        return {role: (archived[role], cache / role / 'core/runtime') for role in roles}
    tools = {}
    for role in roles:
        core = cache / role / 'core'
        native = core / '.lake/build/bin/nativeC'
        if not native.exists():
            subprocess.run([lake, 'build', 'nativeC'], cwd=core, check=True,
                           env=os.environ | {'VIVE_STDLIB': str(core / 'std')})
        tools[role] = native, core / 'runtime'
    return tools


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--repo', type=Path, default=REPO)
    cli.add_argument('--cache', type=Path, required=True)
    cli.add_argument('--lake', default='lake')
    cli.add_argument('--source-only', action='store_true')
    cli.add_argument('--role', choices=ROLES, action='append')
    args = cli.parse_args()
    if args.source_only:
        restore(args.repo, args.cache.resolve())
    else:
        products(args.repo, args.cache.resolve(), None, args.lake, args.role or ROLES)


if __name__ == '__main__':
    main()
