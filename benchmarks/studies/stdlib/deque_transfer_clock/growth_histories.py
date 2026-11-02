"""Run the measured providers through the original content, ownership and refusal observers."""
from contextlib import redirect_stdout
import importlib.util
import io
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from prepare import HERE
from benchmarks.source_patches import apply_patch
from benchmarks.toolchain_sources import archive, issuer_lock, prepare_core

EXISTING = ['core/bench/deque-gap/check.py', 'core/bench/deque-gap/audit.c',
            'core/bench/deque-gap/pending.vive', 'core/bench/owned-vector/owner_trace.h',
            'core/std/sparse_gap.vive']
TRANSFER = [f'core/bench/deque-transfer/{name}' for name in ('check.py', 'audit.c', 'stock.rs', 'transfer.vive')]


def observe(args, sources, original, output):
    compiler = prepare_core(args.repo, args.issuers or args.cache, original['issuer'])
    native, frontend = [compiler / '.lake/build/bin' / name for name in ('nativeC', 'vive')]
    with issuer_lock(native):
        if not native.is_file() or not frontend.is_file():
            subprocess.run([args.lake, 'build', 'vive', 'nativeC'], cwd=compiler, check=True)
    rows = {}
    os.environ.update(CC=args.cc, RUSTC=args.rustc)
    for role in ('preserve', 'full', 'spare'):
        with tempfile.TemporaryDirectory() as scratch:
            root = Path(scratch) / 'source'
            root.mkdir()
            core = root / 'core'
            names = EXISTING if args.family == 'existing' else [*TRANSFER, 'core/bench/owned-vector/owner_trace.h']
            archive(args.repo, original['public'], names, root)
            if args.family == 'transfer':
                apply_patch(root, HERE / 'growth-transfer-histories.patch')
            (core / 'std').mkdir(exist_ok=True)
            shutil.copyfile(sources / role / 'core/std/owned_deque.vive', core / 'std/owned_deque.vive')
            (core / 'runtime').symlink_to(compiler / 'runtime', target_is_directory=True)
            bins = core / '.lake/build/bin'
            bins.mkdir(parents=True)
            (bins / 'nativeC').symlink_to(native)
            (bins / 'vive').symlink_to(frontend)
            work = Path(scratch) / 'check'
            work.mkdir()
            if args.family == 'existing':
                path = core / 'bench/deque-gap/check.py'
                spec = importlib.util.spec_from_file_location('deque_growth_existing_history', path)
                observer = importlib.util.module_from_spec(spec)
                spec.loader.exec_module(observer)
                observer.rejects(work)
                refusals = sorted(path.stem for path in work.glob('*.vive'))
                count, reference = observer.check(path.with_name('pending.vive'), 'ring_trace',
                                                  observer.ring_cases(), observer.ring, False, work)
                rows[role] = {'native_allocation_histories': count, 'reference_histories': reference,
                              'source_refusals': len(refusals), 'refusal_fixtures': refusals}
            else:
                path = core / 'bench/deque-transfer/check.py'
                spec = importlib.util.spec_from_file_location('deque_growth_transfer_history', path)
                observer = importlib.util.module_from_spec(spec)
                spec.loader.exec_module(observer)
                stdout = io.StringIO()
                with redirect_stdout(stdout):
                    observer.check(work, False)
                text = stdout.getvalue()
                (output / (role + '.stdout')).write_text(text)
                quantities = [int(v) for v in re.findall(r'\b\d+\b', text)]
                fields = ('original_payloads', 'resident_moves', 'takes', 'relocations', 'refused_grows',
                          'stock_histories', 'native_allocation_histories', 'reference_histories', 'source_refusals')
                rows[role] = dict(zip(fields, quantities, strict=True))
            if args.artifacts:
                shutil.copytree(work, output / 'checked-programs' / role)
    (output / 'report.json').write_text(json.dumps({'source': original['roles'], 'family': args.family,
                                                    'roles': rows}, indent=2) + '\n')
