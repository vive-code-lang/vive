#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Measure descending encodes alone or with a committed SQLite posting build."""
import argparse
import collections
import hashlib
import json
import math
from pathlib import Path
import platform
import random
import shutil
import sqlite3
import statistics
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT / 'surface/tests/concurrency/traversal-selector-trial'))
from descending import REV, producer

CHINOOK = '7651ba378ac2fcd0dfc3c66fb101f7a7eed3ba39a612ec642b96e20702061f15'
ARMS = ['stock', 'vive_serial', 'vive_scoped_split', 'rust_fused']
SEEDS = [37, 91, 173]


def digest(path):
    with path.open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


def call(*args, text=None):
    return subprocess.run(args, input=text, check=True, stdout=subprocess.PIPE, text=True, timeout=120).stdout


def inputs(db, repo):
    if digest(db) != CHINOOK:
        raise ValueError('wrong Chinook database revision')
    with sqlite3.connect(db.resolve().as_uri() + '?immutable=1', uri=True) as conn:
        for table, col in [('Track', 'Name'), ('Album', 'Title'), ('Artist', 'Name')]:
            yield table, [row[0] for row in conn.execute(f'SELECT CAST({col} AS BLOB) FROM {table} ORDER BY {table}Id')]
    # CountersIndexes requests in the upstream 4-writer profile, not the
    # distribution of committed mutations after conflicts. by_label is ASC there.
    def git(path):
        return call('git', '-C', repo, 'show', f'{REV}:benches/benches/{path}')
    src = git('write_baseline/workload.rs')
    for required in ['format!("writer-{writer}-operation-{operation}")', 'for writer in 0..writers',
                     'for operation in 0..operations', 'Some("by_label")', 'descending: false']:
        if required not in src:
            raise ValueError('writer fixture changed: ' + required)
    if 'positive("DEFRA_BASELINE_OPERATIONS", 256)' not in git('write_baseline.rs'):
        raise ValueError('writer request count changed')
    yield 'WriterLabel', [f'writer-{w}-operation-{i}'.encode() for w in range(4) for i in range(256)]


def observed(values):
    ordered = sorted(values)
    return dict(zip(('min', 'p50', 'p95', 'p99', 'max'),
                    [ordered[0], *(ordered[math.ceil(len(ordered)*q)-1] for q in (.5, .95, .99, 1))]))


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    for arg in ['chinook', 'rust-source', 'tools-core', 'output']:
        ap.add_argument('--' + arg, type=Path, required=True)
    ap.add_argument('--rustc', default='rustc')
    ap.add_argument('--cc', default='clang')
    mode = ap.add_mutually_exclusive_group()
    mode.add_argument('--batch', action='store_true', help='compare ordered serial and split batches of track names')
    mode.add_argument('--postings', action='store_true', help='include ordered posting inserts and a SQLite commit')
    args = ap.parse_args()
    c = args.tools_core.resolve(); bin_dir = c / '.lake/build/bin'
    arms = ['serial_batch', 'split_batch'] if args.batch or args.postings else ARMS
    report = {'defradb': REV, 'chinook_sha256': CHINOOK, 'seeds': SEEDS, 'arms': arms,
              'unit': 'one complete descending field encode, including prefix construction, output allocation and drop',
              'host': platform.uname().release + ' ' + platform.machine(), 'rustc': call(args.rustc, '--version').strip(),
              'cc': call(args.cc, '--version').splitlines()[0], 'compiler_sha256': {}, 'cohorts': {}}
    if args.batch:
        report['unit'] = 'one field in an ordered batch, including output container, optional worker, join and drop'
    with tempfile.TemporaryDirectory(prefix='vive-descending-key-sizes-') as tmp:
        w = Path(tmp); ir = w / 'generated.vive'; obj = w / 'generated.o'; exe = w / 'measure'
        for name in ['surfaceCompiler', 'nativeC']:
            report['compiler_sha256'][name] = digest(bin_dir / name)
        call(bin_dir / 'surfaceCompiler', 'emit-core-export', HERE / 'complement.vive', '--entry', 'complement',
             '--export-name', 'complement', '--output', ir)
        code = w / 'generated.c'; code.write_text(call(bin_dir / 'nativeC', 'export', ir, 'complement', 'vive_complement'))
        report['core_sha256'], report['native_c_sha256'] = digest(ir), digest(code)
        call(args.cc, '-std=c11', '-O2', '-I', c / 'runtime', '-c', code, '-o', obj)
        (w / 'stock.rs').write_text(producer(args.rust_source))
        shutil.copyfile(HERE / 'measure.rs', w / 'measure.rs')
        flags = []
        if args.postings:
            report['unit'] = 'one posting in a whole-track batch including BEGIN, encoding, insert, drop and COMMIT'
            report['storage'] = 'SQLite WITHOUT ROWID, DELETE journal, FULL synchronous'
            report['filesystem'] = call('stat', '-f', '-c', '%T', w).strip()
            call(args.cc, '-std=c11', '-O2', '-c', HERE / 'postings.c', '-o', w / 'postings.o')
            flags = ['--cfg', 'postings', '-C', f'link-arg={w / "postings.o"}', '-C', 'link-arg=-lsqlite3']
        call(args.rustc, '--edition=2021', '-O', w / 'measure.rs', '-C', f'link-arg={obj}', *flags, '-o', exe)
        if args.postings:
            report['sqlite'] = call(exe, '--sqlite-version').strip()
        populations = ((n, c, None) for n, c in inputs(args.chinook, args.rust_source))
        if args.batch:
            table, tracks, _ = next(populations)
            populations = ((f'{table}/{width}', tracks, width) for width in (16, 128, 512, len(tracks)))
        elif args.postings:
            table, tracks, _ = next(populations)
            populations = ((f'{table}/postings', tracks, w / 'postings.sqlite'),)
        for name, corpus, width in populations:
            # Independent oracle for the complete encoded bytes, escape zero first.
            records = [(v, bytes.fromhex('a5000707') + bytes(255-x for x in v.replace(b'\0', b'\0\xff') + b'\0\1')) for v in corpus]
            lengths = [len(d)-4 for _, d in records]; samples = []
            for seed in SEEDS:
                order = records.copy(); random.Random(seed).shuffle(order)
                rows = call(exe, *([str(width)] if width else []), text=''.join(f'{v.hex()}:{d.hex()}\n' for v, d in order))
                for line in rows.splitlines():
                    block, arm, ns, ops = map(int, line.split())
                    samples.append([seed, block, arms[arm], ns, ops])
            by_arm = {arm: {(seed, block): ns/ops for seed, block, a, ns, ops in samples if a == arm} for arm in arms}
            keys = {(s, b) for s in SEEDS for b in range(4)}
            if len(samples) != len(keys)*len(arms) or any(rows.keys() != keys for rows in by_arm.values()):
                raise ValueError('incomplete paired samples')
            ratios = {a: [by_arm[a][k]/by_arm[arms[0]][k] for k in sorted(keys)] for a in arms[1:]}
            report['cohorts'][name] = {'rows': len(records), 'raw_bytes': observed(map(len, corpus)),
                'encoded_tail_bytes': observed(lengths), 'tail_histogram': sorted(collections.Counter(lengths).items()),
                'median_ns_per_key': {a: round(statistics.median(d.values()), 2) for a, d in by_arm.items()},
                'paired_ratio_min_median_max': {a: [round(f(v), 4) for f in (min, statistics.median, max)] for a, v in ratios.items()},
                'samples_seed_block_arm_ns_operations': samples}
    args.output.write_text(json.dumps(report, separators=(',', ':')) + '\n')
    for n, v in report['cohorts'].items():
        print(n, v['rows'], v['encoded_tail_bytes'], v['median_ns_per_key'], v['paired_ratio_min_median_max'])


if __name__ == '__main__':
    main()
