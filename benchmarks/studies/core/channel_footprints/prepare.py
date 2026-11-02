"""Restore the public compiler base, its two historical source changes and the original clients."""
from pathlib import Path
import subprocess
import tempfile

from benchmarks.source_patches import apply_patch, source_cache
from benchmarks.toolchain_sources import archive, issuer_lock, prepare_core

HERE = Path(__file__).resolve().parent
BASE = 'ecc84913b5a0ae70dce7a4c86e442deeb3f90e81'
PROTECTED = '73bde4444577a3df5368b75767f8a66edf3f3568'
SESSION = '6a02edfb91091f36d43c369db8f0dc7eaaadd10b'
WORD = 'b728584090b75bf14b57a75e95706a3f4c767c56'
REPORT = '7248d3c4281880aa5342c5dde389692683e76004'
FIRST_REPORT = '937caf9bca0533c90a8807eb7d3e062b3854484a'
CHOICE_REPORT = '904a86cbce6aad56e3f085dc07ca733155024442'
CHOICE_PARENT = '07792f6db13fe13dd6ad50cdb73853e8dcd395a9'
CHOICE = '9650898dcc530157b77d82f314136f71a684839d'
BEFORE = 'b5df8260c36f9208b1617c1a51c9fc84aace0bed'
AFTER = 'c6014b6e7f871be52ec9aa92c9cd40fdcb63eabd'
DELEGATE = '662d51a4ddcf48327cd3d418e3178bcb5a644c3d'
DELEGATE_ISSUER = '1881f4d78b6e560d9bd3fb94c1a8848f10ca681e'
TYPED = 'core/bench/concurrency/typed-wire'
CASE = 'core/bench/concurrency/owned-channel'
WIRE = 'core/bench/concurrency/wire-choice'


def issuer(args, revision, role):
    supplied = {'before': args.before_core, 'after': args.core}.get(role)
    if supplied:
        core = supplied.resolve()
    elif revision == PROTECTED:
        core = prepare_core(args.repo, args.issuer_cache, revision, base=BASE, patch=HERE / 'history/protected.patch')
    else:
        core = prepare_core(args.repo, args.issuer_cache, revision)
    missing = [name for name in ('nativeC', 'vive') if not (core / '.lake/build/bin' / name).is_file()]
    if missing:
        with issuer_lock(core.parent / 'channel-footprint-build'):
            subprocess.run(['lake', 'build', *missing], cwd=core, check=True)
    return core


def client_view(args, source, role, core):
    cache = args.cache
    if core == args.issuer_cache / 'source-reissues' / 'issuers' / PROTECTED / 'core':
        cache = cache / 'source-reissues'
    target = cache / 'sessions' / source / role
    if args.worker_placement == 'reverse':
        target = target.with_name(role + '-reversed')
    if source == SESSION:
        relative = target.relative_to(cache)
        cache = source_cache(cache, "channel-session", [(target, HERE / 'history/session.patch')])
        target = cache / relative
    fixture = TYPED if source == DELEGATE else CASE
    with issuer_lock(target):
        if target.is_dir():
            return target / 'core'
        with tempfile.TemporaryDirectory(dir=target.parent) as scratch:
            root = Path(scratch) / 'source'
            root.mkdir()
            if source == SESSION:
                archive(args.repo, BASE, ['core/std'], root)
                apply_patch(root, HERE / 'history/session.patch')
                archive(args.repo, FIRST_REPORT, [CASE + '/projection.py'], root)
            else:
                archive(args.repo, source, [fixture, 'core/std'], root)
            if role == 'after':
                for program in (root / 'core').rglob('*.vive'):
                    body = program.read_text()
                    if 'import storage\n' in body:
                        program.write_text(body.replace('import storage\n', ''))
                # The unified compiler names its C ABI header vive_core.h.
                for host in (root / fixture).rglob('*'):
                    if host.suffix in ('.c', '.h'):
                        body = host.read_text()
                        if '#include "values.h"' in body:
                            host.write_text(body.replace('#include "values.h"', '#include "vive_core.h"'))
            if args.worker_placement == 'reverse':
                # Exchange the two disjoint workers and their left/right-only outcomes.
                program = root / fixture / ('delegate_receiver.vive' if source == DELEGATE else 'session.vive')
                text = program.read_text()
                statement, = (line for line in text.splitlines() if line.lstrip().startswith('parallel '))
                indent = statement[:len(statement) - len(statement.lstrip())]
                workers, exits = statement.strip().removeprefix('parallel ').split(' -> ')
                left, right = workers.split(' | ')
                both, left_only, right_only, neither, unstarted = exits.split()
                reverse = f'{indent}parallel {right} | {left} -> {both} {right_only} {left_only} {neither} {unstarted}'
                program.write_text(text.replace(statement, reverse))
            if source == DELEGATE:
                tools = root / 'core/.lake/build/bin'
                tools.mkdir(parents=True)
                for name in ('vive', 'nativeC'):
                    (tools / name).symlink_to(core / '.lake/build/bin' / name)
            (root / 'core/runtime').symlink_to((core / 'runtime').resolve(), target_is_directory=True)
            root.rename(target)
    return target / 'core'


def provider(args, revision):
    target = args.cache / 'wire-providers' / revision
    with issuer_lock(target):
        if not target.is_dir():
            with tempfile.TemporaryDirectory(dir=target.parent) as scratch:
                root = Path(scratch) / 'source'
                root.mkdir()
                archive(args.repo, revision, ['core/runtime'], root)
                source = AFTER if revision == AFTER else CHOICE_REPORT
                archive(args.repo, source, [WIRE + '/size-data.c'], root)
                root.rename(target)
    return target / 'core'
