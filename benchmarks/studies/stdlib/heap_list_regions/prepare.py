"""Restore each historical provider and build its original marked programs."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[3]
sys.path.insert(0, str(REPO))
from benchmarks.source_patches import apply_patch
from benchmarks.toolchain_sources import archive, issuer_lock, prepare_core, restore_program

PANELS = json.loads((HERE / 'panels.json').read_text())
SOURCES = {
    'heap': ('core/bench/heap-storage', 'probe.vive', 'profile_iterator.py',
             ['check_iterator.py', 'iterator.rs', 'iterator_cost.c']),
    'list': ('core/bench/linked-list', 'clear_cost.vive', 'profile_clear.py',
             ['check_clear.py', 'clear_cost.rs']),
}
CACHE = Path(os.environ.get('XDG_CACHE_HOME', Path.home() / '.cache')) / 'vive-bench/heap-list-regions'


def restore(panel, repo, cache):
    root = cache / 'sources' / panel['name']
    directory, entry, operator, helpers = SOURCES[panel['family']]
    with issuer_lock(root):
        if not root.is_dir():
            revision = panel.get('base', panel['source'])
            with tempfile.TemporaryDirectory(dir=root.parent) as tmp:
                tree = Path(tmp) / 'tree'
                restore_program(repo, revision, f'{directory}/{entry}', tree)
                files = [f'{directory}/{name}' for name in [operator, *helpers]]
                if panel['family'] == 'list':
                    files.append('core/bench/utf8-owned-bytes/meter.c')
                archive(repo, revision, files, tree)
                if panel.get('patch'):
                    apply_patch(tree, HERE / panel['patch'])
                apply_patch(tree, HERE / (panel['family'] + '-prepare.patch'))
                tree.rename(root)
    return root / directory / operator


def prepare(panel, repo, cache, issuer_cache, lake, cc, rustc):
    products = cache / 'products' / panel['name']
    with issuer_lock(products):
        if products.is_dir():
            return products
        operator = restore(panel, repo, cache)
        core = prepare_core(repo, issuer_cache, panel['issuer'])
        with issuer_lock(core / '.lake/build/bin/nativeC'):
            if not (core / '.lake/build/bin/nativeC').is_file():
                subprocess.run([lake, 'build', 'nativeC'], cwd=core, check=True)
        with tempfile.TemporaryDirectory(dir=products.parent) as tmp:
            output = Path(tmp) / 'products'
            environment = os.environ | {'CC': cc, 'RUSTC': rustc, 'VIVE_PREPARE_REGIONS': '1'}
            command = ('import runpy,sys; from pathlib import Path; sys.argv.pop(0); '
                       'sys.path.insert(0,str(Path(sys.argv[0]).parent)); '
                       'runpy.run_path(sys.argv[0],run_name="__main__")')
            subprocess.run([sys.executable, '-I', '-S', '-c', command, operator, core, output],
                           env=environment, check=True)
            output.rename(products)
    return products


def arguments(parser):
    parser.add_argument('--repo', type=Path, default=REPO)
    parser.add_argument('--cache', type=Path, default=CACHE)
    parser.add_argument('--issuers', type=Path, help='cache containing issuers/<revision>/core')
    parser.add_argument('--lake', default='lake')
    parser.add_argument('--cc', default='clang-18')
    parser.add_argument('--rustc', default='rustc')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    arguments(parser)
    parser.add_argument('--source-only', action='store_true')
    args = parser.parse_args()
    for panel in PANELS:
        if args.source_only:
            print(restore(panel, args.repo.resolve(), args.cache.resolve()))
        else:
            print(prepare(panel, args.repo.resolve(), args.cache.resolve(),
                          (args.issuers or args.cache).resolve(), args.lake, args.cc, args.rustc))


if __name__ == '__main__':
    main()
