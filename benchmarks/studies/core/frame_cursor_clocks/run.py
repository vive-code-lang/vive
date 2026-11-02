"""Replay the original DefraDB frame/cursor clocks, including the linked placement and language controls."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0,str(ROOT))
from benchmarks.studies.core.footprints.objects import git_files,issuer_source,roles
from benchmarks.studies.core.frame_cursor_clocks.bounded import replay,tsv

SOURCES = json.loads((HERE/'sources.json').read_text())
DRIVER_PATHS = ['core/bench/read-span/timing','core/bench/owned-vector/alloc_audit.c','core/runtime','core/std/search.vive',
                *('core/bench/optimizer/fixed-loads/'+name for name in ('measure_fixed.py','check.py','reads.vive'))]
PORT_PATHS = ['ports/defradb/native_query/borrowed.vive','ports/defradb/limit/native.vive','ports/defradb/limit/limit.vive',
              'ports/defradb/cursor/native.vive','ports/defradb/cursor/backward_next.vive']
TABLES = ['native.tsv','native.json','controls.tsv','controls.json','allocations.tsv','layout.tsv']


def stage(family,repo,cache,overrides):
    spec = SOURCES[family]
    cores = {role:overrides[role] if role in overrides else issuer_source(role,spec[role],cache/'issuers',repo)
             for role in ('parent','candidate')}
    driver = cache/'drivers'/spec['source_revision']
    evidence = Path('core/bench/optimizer')/family/'results'
    if not (driver/evidence/'native.tsv').is_file():
        git_files(repo,spec['source_revision'],[*DRIVER_PATHS,spec['source'],*(str(evidence/n) for n in TABLES)],driver)
    app = cache/'ports'/spec['port']
    if not (app/PORT_PATHS[0]).is_file():
        git_files(repo,spec['port'],PORT_PATHS,app)
    return cores,driver,app/'ports/defradb',driver/evidence


def compare(expected_path,actual_path,ignored=()):
    expected,actual = tsv(expected_path),tsv(actual_path)
    columns = [c for c in expected[0] if c not in ignored]
    first = next((i for i,(x,y) in enumerate(zip(expected,actual)) if any(x[c]!=y[c] for c in columns)),None)
    if len(expected)!=len(actual) or first is not None:
        raise ValueError(f'{actual_path.name} changes historical work, participant order, output or entry placement at row {first}')
    return len(actual)


def replay_full(args,spec,cores,driver,ports,original,out,cpu):
    environment = os.environ|{'CC':args.cc,'CXX':args.cxx,'RUSTC':args.rustc}
    argv = ['--ports',ports,'--cpu',str(cpu),
            '--parent-revision',spec['parent'],'--candidate-revision',spec['candidate'],'--port-revision',spec['port']]
    phases = {}
    for phase in args.phase or ('placement','controls'):
        if phase=='placement':
            script = driver/'core/bench/optimizer/fixed-loads/measure_fixed.py'
            extras = ['--short-frames'] if spec['short_frames'] else []
            previous = original/'native.tsv'
        else:
            script = driver/'core/bench/read-span/timing/measure.py'
            extras = []
            previous = original/'controls.tsv'
        compilers = cores if phase=='placement' else {role:core/'.lake/build/bin/nativeC' for role,core in cores.items()}
        dest = out/phase
        subprocess.run([sys.executable,script,'--parent',compilers['parent'],'--candidate',compilers['candidate'],
                        *argv,'--out',dest,*extras],cwd=driver/'core',env=environment,check=True)
        count = compare(previous,dest/'timings.tsv',('elapsed_ns','cpu'))
        result = {'timings':count,'work_order_digest_match':True}
        if phase=='placement':
            result['placements'] = compare(original/'layout.tsv',dest/'layout.tsv',('public_text_bytes',))
            sizes = [(x['arm'],x['case'],x['padding'],x['public_text_bytes'],y['public_text_bytes']) for x,y in zip(tsv(original/'layout.tsv'),tsv(dest/'layout.tsv')) if x['public_text_bytes']!=y['public_text_bytes']]
            result['different_symbol_extents'] = sizes
        else:
            result['allocation_receipts'] = compare(original/'allocations.tsv',dest/'allocations.tsv')
        phases[phase] = result
    return phases


def run(args):
    spec = SOURCES[args.family]
    cores,driver,ports,original = stage(args.family,args.repo,args.cache,roles(args.core))
    if args.stage_only:
        return
    for core in cores.values():
        if not (core/'.lake/build/bin/nativeC').is_file():
            subprocess.run([args.lake,'build','nativeC'],cwd=core,check=True)
    available = os.sched_getaffinity(0)
    cpu = args.cpu if args.cpu is not None else (68 if 68 in available else min(available))
    out = (args.out or args.cache/'reports'/args.family).resolve()
    out.mkdir(parents=True,exist_ok=True)
    runner = replay_full if args.full else replay
    report = dict(study=spec['id'],source_revision=spec['source_revision'],cpu=cpu,
                  profile='full' if args.full else 'bounded',
                  phases=runner(args,spec,cores,driver,ports,original,out,cpu))
    (out/'qualification.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report,indent=2))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('family',choices=SOURCES)
    parser.add_argument('--repo',type=Path,default=ROOT)
    parser.add_argument('--cache',type=Path,default=Path(tempfile.gettempdir())/'vive-frame-cursor-clocks')
    parser.add_argument('--out',type=Path)
    parser.add_argument('--stage-only',action='store_true')
    parser.add_argument('--full',action='store_true',help='run the complete original placement and language schedules')
    parser.add_argument('--phase',choices=('placement','controls'),action='append')
    parser.add_argument('--core',action='append',default=[],help='source-built parent or candidate Core directory, ROLE=PATH')
    parser.add_argument('--cpu',type=int)
    parser.add_argument('--lake',default='lake')
    parser.add_argument('--cc',default='clang-18')
    parser.add_argument('--cxx',default='clang++-18')
    parser.add_argument('--rustc',default='rustc')
    args = parser.parse_args()
    args.repo = args.repo.resolve()
    args.cache = args.cache.resolve()
    run(args)


if __name__=='__main__':
    main()
