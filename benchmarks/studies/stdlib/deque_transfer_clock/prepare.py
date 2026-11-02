"""Rebuild the original two checked exports and their independent Rust programs."""
import argparse
import importlib.util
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
from benchmarks.toolchain_sources import archive, issuer_lock, prepare_core

SOURCE = json.loads((HERE / 'sources.json').read_text())
CACHE = Path(os.environ.get('XDG_CACHE_HOME', Path.home() / '.cache')) / 'vive-bench/deque-transfer-clock'
KINDS = {'ring_word': False, 'ring_owner': True}


def restore(repo, cache):
    target = cache / 'source'
    with issuer_lock(target):
        if not target.is_dir():
            with tempfile.TemporaryDirectory(dir=target.parent) as tmp:
                root = Path(tmp) / 'tree'
                root.mkdir()
                for role in SOURCE['roles']:
                    archive(repo, role['revision'], role['files'], root)
                apply_patch(root, HERE / 'measured-deque.patch')
                apply_patch(root, HERE / 'staged-source-label.patch')
                (root / 'source-revision').write_text(SOURCE['source'] + '\n')
                root.rename(target)
    return target


def operator(root):
    file = root / 'core/bench/deque-transfer/measure.py'
    spec = importlib.util.spec_from_file_location('ring_transfer_measure', file)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module, sys.modules['paired_lifecycle']


def build(repo, cache, issuers, lake, cc, rustc):
    root = restore(repo, cache)
    products = cache / 'products'
    with issuer_lock(products):
        if not products.is_dir():
            core = prepare_core(repo, issuers, SOURCE['issuer'])
            native = core / '.lake/build/bin/nativeC'
            with issuer_lock(native):
                if not native.is_file():
                    subprocess.run([lake, 'build', 'nativeC'], cwd=core, check=True)
            for relative, provider in (('.lake/build/bin/nativeC', native), ('runtime', core / 'runtime')):
                link = root / 'core' / relative
                link.parent.mkdir(parents=True, exist_ok=True)
                if not link.exists():
                    link.symlink_to(provider)
            source, lifecycle = operator(root)
            os.environ.update(CC=cc, RUSTC=rustc)
            with tempfile.TemporaryDirectory(dir=products.parent) as tmp:
                output = Path(tmp) / 'products'
                output.mkdir()
                environment = lifecycle.build(output, source.HERE, KINDS)
                (output / 'environment.json').write_text(json.dumps(environment, indent=2) + '\n')
                output.rename(products)
    return root, products


def arguments(parser):
    parser.add_argument('--repo', type=Path, default=REPO)
    parser.add_argument('--cache', type=Path, default=CACHE)
    parser.add_argument('--issuers', type=Path)
    parser.add_argument('--lake', default='lake')
    parser.add_argument('--cc', default='clang-18')
    parser.add_argument('--rustc', default='rustc')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    arguments(parser)
    parser.add_argument('--source-only', action='store_true')
    args = parser.parse_args()
    if args.source_only:
        print(restore(args.repo.resolve(), args.cache.resolve()))
    else:
        print(build(args.repo.resolve(), args.cache.resolve(), (args.issuers or args.cache).resolve(),
                    args.lake, args.cc, args.rustc)[1])


if __name__ == '__main__':
    main()
