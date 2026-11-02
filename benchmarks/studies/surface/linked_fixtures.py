#!/usr/bin/env python3
"""Measure the original complete O0, O2 and sanitized Surface executables."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from contextlib import nullcontext
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

TOOLS = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(TOOLS))
from benchmarks.studies.defradb.fifo_build import git_archive
from benchmarks.studies.surface.history_source import historical_view
from benchmarks.toolchain_sources import issuer_lock

ROOT = Path(os.environ.get('VIVE_BENCH_CHECKOUT', TOOLS))
RESULTS = ROOT/'docs/research/results'
FAMILIES = {
    'temporary-words': ('baseline','candidate','postmerge-loops','singletons','consumed-ok','consumed-err','consumed-both'),
    'lazy-scalar-locals': ('baseline','helpers','singletons','loops','consumed-ok','consumed-err','consumed-both','alias'),
    'output-slot-budget': ('repaired-loops','repaired-singletons','repaired-consumed-ok','repaired-consumed-err','repaired-consumed-both'),
    'conversion-guards': ('before','after'),
}
EARLIER = {'11389f237','29b461a91','876e0878a','8fa988b96','ceb812f2f'}
ISSUERS = ('8fa988b96','11bdac21b')


def prepare(repo, cache, representative, lake, jobs):
    source = cache/'issuers'/representative
    with issuer_lock(source):
        if not (source/'core/lean-toolchain').is_file():
            with TemporaryDirectory(dir=source.parent) as tmp:
                staged = Path(tmp)/'source'
                git_archive(repo, representative, staged, 'core')
                staged.rename(source)
        core = source/'core'
        if not all((core/'.lake/build/bin'/name).is_file() for name in ('nativeC','vive','declarations')):
            subprocess.run([lake,'build','nativeC','vive','declarations'], cwd=core, check=True,
                           env=os.environ | {'LEAN_NUM_THREADS':str(jobs)})
    return core


def products(record):
    return [row for row in record.get('entries', record.get('runs', [])) if row.get('sizes')]


def run_case(args, case, directory, issuers):
    record = json.loads((RESULTS/args.family/(case+'.json')).read_text())
    pin = record['source_revision']
    representative = ISSUERS[0] if pin[:9] in EARLIER else ISSUERS[1]
    with historical_view(ROOT, pin, ('core','surface','docs/research/results')) as tree:
        target = tree/'core/.lake'
        target.mkdir(exist_ok=True)
        for item in (issuers[representative]/'.lake').iterdir():
            (target/item.name).symlink_to(item, target_is_directory=item.is_dir())
        conversions = args.family == 'conversion-guards'
        script = tree/('surface/tests/conversions/check.py' if conversions else 'surface/tests/temporary-words/check.py')
        cmd = [sys.executable, '-I', '-S', '-B', script, '--artifacts', directory, '--core-tools-built-from', pin]
        if not conversions:
            cmd += ['--lake', args.lake, '--emitter', record['emitter']]
            if record.get('suite'):
                cmd += ['--suite', record['suite']]
        directory.parent.mkdir(parents=True, exist_ok=True)
        with directory.with_suffix('.log').open('w') as log:
            subprocess.run(cmd, cwd=tree, stdout=log, stderr=subprocess.STDOUT, check=True)
        fresh = json.loads((directory/'report.json').read_text())
    expected = products(record)
    actual = products(fresh)
    if len(expected) != len(actual):
        raise ValueError(f'{case}: the original admitted product count changed')
    rows = []
    for old, new in zip(expected, actual, strict=True):
        identity = {key:old[key] for key in ('entry','strategy','calls') if key in old}
        if any(new[key] != value for key,value in identity.items()):
            raise ValueError(f'{case}: the original entry or lowering changed')
        rows.append(dict(**identity, original=old['sizes'], measured=new['sizes'],
                         source_bytes={key:new[key] for key in ('core_bytes','c_bytes') if key in new},
                         original_source_bytes={key:old[key] for key in ('core_bytes','c_bytes') if key in old}))
    return dict(source=pin, issuer_source=representative, suite=record.get('suite'),
                emitter=record.get('emitter'), products=rows)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('family', choices=FAMILIES)
    parser.add_argument('--case', action='append')
    parser.add_argument('--original', action='store_true')
    parser.add_argument('--cache',type=Path,default=Path('/tmp/vive-surface-linked-fixtures'))
    parser.add_argument('--artifacts',type=Path)
    parser.add_argument('--lake', default=os.environ.get('LAKE',shutil.which('lake') or 'lake'))
    parser.add_argument('--jobs', type=int, default=2)
    args = parser.parse_args()
    args.lake = shutil.which(args.lake) or args.lake
    cases = args.case or (FAMILIES[args.family] if args.original else [FAMILIES[args.family][0]])
    if not set(cases) <= set(FAMILIES[args.family]):
        parser.error('unknown case for this source family')
    required = set()
    for case in cases:
        pin = json.loads((RESULTS/args.family/(case+'.json')).read_text())['source_revision']
        required.add(ISSUERS[0] if pin[:9] in EARLIER else ISSUERS[1])
    issuers = {key:prepare(ROOT,args.cache.resolve(),key,args.lake,args.jobs) for key in required}
    with (nullcontext(args.artifacts) if args.artifacts else TemporaryDirectory(prefix='vive-linked-fixtures-')) as tmp:
        directory = Path(tmp).resolve()
        directory.mkdir(parents=True, exist_ok=True)
        with ThreadPoolExecutor(max_workers=min(args.jobs,len(cases))) as pool:
            data = dict(zip(cases,pool.map(lambda case: run_case(args,case,directory/case,issuers),cases)))
        result = dict(family=args.family, compiler='clang-18', products=data)
        (directory/'result.json').write_text(json.dumps(result,indent=2)+'\n')
        print(json.dumps({case:len(row['products']) for case,row in data.items()}))


if __name__ == '__main__':
    main()
