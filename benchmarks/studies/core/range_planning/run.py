"""Measure whole nativeC exports and the isolated checked range planning pass."""
import argparse
from collections import defaultdict
from contextlib import ExitStack
import fcntl
import gzip
import json
import math
import os
from pathlib import Path
import random
import re
import statistics
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0,str(ROOT))
from benchmarks.studies.core.compiler_clock import measure
from benchmarks.studies.core.range_planning import distance, loops, prepare
from benchmarks.studies.ffmpeg.sibling_ticks import sample, sibling_of


def history():
    with gzip.open(HERE/'history.json.gz','rt') as stream:
        return json.load(stream)


def summarize(rows, *, same_score):
    pairs = defaultdict(dict)
    for row in rows:
        if not row['warm']:
            pairs[row['kind'],row['case'],row['trial']][row['arm']] = row
    cases = defaultdict(list)
    for (kind,case,trial), arms in pairs.items():
        left,right = arms['parent'],arms['candidate']
        if left['order'] != trial % 2 or right['order'] == left['order']:
            raise ValueError((kind,case,trial,'pair order'))
        if kind == 'pass':
            fields = ('score','rounds','procedures') if same_score else ('rounds','procedures')
            if any(left[f] != right[f] for f in fields):
                raise ValueError((case,trial,'pass witness'))
        cases[kind,case].append((left,right))
    cells = []
    for (kind,case), pairs in sorted(cases.items()):
        if kind == 'pass':
            values = [(a['pass_ns'],b['pass_ns']) for a,b in pairs]
        else:
            values = [(a['wall_ns'],b['wall_ns']) for a,b in pairs]
        ratios = [right/left for left,right in values]
        q1,_,q3 = statistics.quantiles(ratios,n=4,method='inclusive') if len(ratios)>1 else ratios*3
        cells.append(dict(instrument=kind,case=case,pairs=len(values),
            parent_ms=statistics.median(a for a,_ in values)/1e6,
            candidate_ms=statistics.median(b for _,b in values)/1e6,
            paired_ratio=statistics.median(ratios),q1=q1,q3=q3,
            whole_child_cpu_ratio=statistics.median(b['cpu_ns']/a['cpu_ns'] for a,b in pairs),
            peak_rss_delta_kib=statistics.median(b['peak_kib']-a['peak_kib'] for a,b in pairs)))
    return cells


def grade(stage):
    record = history()['captures'][stage]
    rows = record['rows']
    if len({r['pid'] for r in rows}) != len(rows):
        raise ValueError('A recorded process occurs twice.')
    for r in rows:
        if r['exit'] or r['stderr'] or r['cpus'] != [record['plan']['cpu']] or r['wall_ns'] != r['mono'][1]-r['mono'][0]:
            raise ValueError((r['pid'],'original whole process'))
    cells = summarize(rows,same_score=True)
    saved = {(r['instrument'],r['case']):r for r in record['original_table']}
    for row in cells:
        source = saved[row['instrument'],row['case']]
        for field,value in row.items():
            if field in ('instrument','case'):
                continue
            original = float(source[field])
            if abs(value-original)>max(math.ulp(value),math.ulp(original)):
                raise ValueError((stage,row['case'],field,value,original))
    return dict(stage=stage,children=len(rows),warmups=sum(r['warm'] for r in rows),cells=cells)


def selected(record, args):
    kinds = {'compiler','pass'} if args.phase in ('costs','all') else {args.phase}
    rows = [r for r in record['rows'] if r['kind'] in kinds]
    if args.case:
        rows = [r for r in rows if r['case'] in args.case]
        missing = set(args.case) - {r['case'] for r in rows}
        if missing:
            raise ValueError(f'No {args.phase} measurement for {sorted(missing)}')
    elif not (args.full or args.all_cases):
        rows = [r for r in rows if (r['kind'],r['case']) in (('compiler','byte_compare'),('pass','scan_8'))]
    if not args.full:
        rows = [r for r in rows if r['trial'] < 2]
    if args.seed is None:
        return rows
    by_trial = defaultdict(lambda: defaultdict(list))
    for row in rows:
        by_trial[row['kind'],row['trial']][row['case']].append(row)
    streams = {kind: random.Random(args.seed) for kind in kinds}
    shuffled = []
    for (kind,_), cases in by_trial.items():
        for name in streams[kind].sample(sorted(cases), len(cases)):
            shuffled.extend(cases[name])
    return shuffled


def checked_outputs(programs, sources, config, schedule, roles):
    results = []
    for name in sorted({r['case'] for r in schedule if r['kind']=='compiler'}):
        item = config['compiler'][name]
        emitted = []
        for role in roles:
            command = [programs[role],*item['prefix'],sources[role]/item['path'],*item['suffix']]
            run = subprocess.run(command,capture_output=True)
            if run.returncode or run.stderr:
                raise ValueError((role,name,run.returncode,run.stderr.decode()))
            emitted.append(run.stdout)
        same = emitted[0] == emitted[1]
        if roles[0] in ('parent','after') and not same:
            raise ValueError((name,'source treatment changed emitted C'))
        results.append(dict(case=name,emitted_bytes=[len(data) for data in emitted],identical=same))
    return results


def costs(args, record, cores, sources, config, roles, cpu, sibling):
    schedule = selected(record,args)
    programs = {role:core/'.lake/build/bin/nativeC' for role,core in cores.items()}
    passes = {}
    if any(row['kind']=='pass' for row in schedule):
        passes = {role:prepare.pass_actor(args.repo,args.cache,role,core,args.lake) for role,core in cores.items()}
    checks = checked_outputs(programs,sources,config,schedule,roles)
    rows=[]
    for source in schedule:
        kind,name,arm = source['kind'],source['case'],source['arm']
        role = roles[0 if arm=='parent' else 1]
        item = config[kind][name]
        suffix = list(item['suffix'])
        if kind=='pass' and not args.full:
            suffix[-1]=str(min(int(suffix[-1]),32))
        command=[(passes if kind=='pass' else programs)[role],*item['prefix'],sources[role]/item['path'],*suffix]
        before=sample(sibling)
        result=measure(command,cpu=cpu,cwd=cores[role],capture=kind=='pass')
        after=sample(sibling)
        if result['exit'] or result['stderr'] or result['cpus'] != [cpu]:
            raise ValueError((name,role,result))
        if kind=='pass':
            result['pass_ns'],result['score'],result['rounds'],result['procedures']=map(int,result.pop('stdout').split())
        result.pop('argv')
        rows.append(dict(kind=kind,case=name,arm=arm,role=role,trial=source['trial'],order=source['order'],
                         warm=source['warm'],sibling_busy_ticks=after[0]-before[0] if before and after else None,**result))
    return dict(children=len(rows),warmups=sum(r['warm'] for r in rows),cells=summarize(rows,same_score=roles[0]!='before'),
                emitted=checks,processes=rows)


def solve_counts(args, cores, sources, config, roles, out):
    expected = {r['case']:{} for r in history()['solves']}
    for r in history()['solves']:
        expected[r['case']][r['arm']] = int(r['solves']),int(r['c_bytes'])
    names = sorted(expected) if args.full or args.all_cases else ['byte_compare']
    if args.case:
        names = [case for case in sorted(expected) if case in args.case]
        if not names:
            raise ValueError(f'No solver count for {args.case}')
    rows=[]
    for role in roles:
        source=(HERE/'count-solves.gdb').read_text()
        if role in ('after','slot-mask'):
            source=source.replace('l_Vive_Values_Range_Rule_solve','l_Vive_Core_Range_Rule_solve')
        script=out/(role+'.gdb')
        script.write_text(source)
        for name in names:
            item=config['compiler'][name]
            argv=[cores[role]/'.lake/build/bin/nativeC','export',sources[role]/item['path'],item['suffix'][0],'vive_probe']
            ordinary=subprocess.run(argv,stdout=subprocess.PIPE,stderr=subprocess.PIPE)
            seen=subprocess.run(['gdb','--batch','-nx','-x',script,'--args',*argv],stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
            (out/f'{role}-{name}.log').write_bytes(seen.stdout)
            result=re.search(rb'^exit_arg=(\d+) rule_solves=(\d+)$',seen.stdout,re.M)
            if ordinary.returncode or ordinary.stderr or seen.returncode or result is None or result[1]!=b'0' or ordinary.stdout not in seen.stdout:
                raise ValueError((role,name,seen.stdout[-650:]))
            observed=int(result[2]),len(ordinary.stdout)
            if args.stage=='indexed' and observed != expected[name]['parent' if role=='parent' else 'candidate']:
                raise ValueError((role,name,'historical count/bytes',observed,expected[name]))
            rows.append(dict(case=name,role=role,solves=observed[0],emitted_c_bytes=observed[1],
                             compiler_exit=ordinary.returncode,debugger_exit=seen.returncode,identical_emission=True))
    return rows


def run(args,out):
    if args.stage == 'loops':
        return loops.compare(args,out)
    if args.stage in ('distance', 'identity', 'ssa'):
        return distance.compare(args,out)
    histories=history()['captures']
    if args.history:
        return dict(study='core-indexed-range-planning',captures=[grade(s) for s in ('first','indexed')],
                    solve_counts=history()['solves'])
    record=histories['first' if args.stage=='first' else 'indexed']
    if args.list_cases:
        return dict(compiler=record['plan']['compiler_cases'],isolated_pass=record['plan']['pass_cases'],
                    solve_counts=sorted({r['case'] for r in history()['solves']}))
    roles={'shipping':('before','after'), 'slot-mask':('after','slot-mask')}.get(args.stage,('parent',args.stage))
    overrides={k:Path(v) for k,v in (a.split('=',1) for a in args.issuer)}
    if args.before_core: overrides['before']=args.before_core
    if args.core: overrides['after']=args.core
    cores={role:overrides.get(role) or prepare.source_role(args.repo,args.cache,role,args.lake) for role in roles}
    sources={}
    for role in roles:
        sources[role],config=prepare.inputs(args.repo,args.cache,unified=role in ('after','slot-mask'))
    if args.prepare_only:
        return dict(study='core-indexed-range-planning',compilers={r:str(c) for r,c in cores.items()},
                    pass_actors={r:str(prepare.pass_actor(args.repo,args.cache,r,c,args.lake)) for r,c in cores.items()})
    cpu=args.cpu if args.cpu is not None else min(os.sched_getaffinity(0))
    sibling=sibling_of(cpu)
    result=dict(study='core-indexed-range-planning',stage=args.stage,roles=roles,cpu=cpu,sibling=sibling,
                seed=args.seed if args.seed is not None else record['plan']['random_seed'],
                input_revisions={'programs':prepare.BASE, 'scan_generator':prepare.PUBLISHED})
    if 'after' in roles:
        result['input_revisions']['after_frame_adapters'] = {
            name:item['after_source'] for name,item in config['compiler'].items() if 'after_source' in item}
    if args.phase in ('costs','compiler','pass','all'):
        lockdir=Path('/tmp/vive-perf-history');lockdir.mkdir(exist_ok=True)
        pair=sorted({cpu,sibling if sibling is not None else cpu})
        with (lockdir/f'cpu-{pair[0]}-{pair[-1]}.lock').open('a+') as lock:
            fcntl.flock(lock,fcntl.LOCK_EX)
            result['costs']=costs(args,record,cores,sources,config,roles,cpu,sibling)
    if args.phase in ('all','solves'):
        result['solve_counts']=solve_counts(args,cores,sources,config,roles,out)
    if args.phase=='instructions':
        from benchmarks.studies.core.range_planning.profile import collect
        result['instructions']=collect(args,cores,sources,config,roles,cpu,out)
    return result


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--repo',type=Path,default=ROOT)
    parser.add_argument('--cache',type=Path,default=ROOT/'.research-cache/indexed-range-planning')
    parser.add_argument('--stage',choices=('first','indexed','shipping','slot-mask','distance','identity','ssa','loops'),default='indexed')
    parser.add_argument('--phase',choices=('costs','compiler','pass','solves','instructions','decisions','export-stages','all'),default='costs')
    parser.add_argument('--case',action='append')
    parser.add_argument('--issuer',action='append',default=[],metavar='ROLE=CORE')
    parser.add_argument('--core',type=Path);parser.add_argument('--before-core',type=Path)
    parser.add_argument('--lake',default='lake');parser.add_argument('--cpu',type=int)
    parser.add_argument('--seed',type=int,help='Shuffle cases inside each balanced AB/BA trial.')
    parser.add_argument('--full',action='store_true');parser.add_argument('--all-cases',action='store_true')
    mode=parser.add_mutually_exclusive_group()
    mode.add_argument('--history',action='store_true');mode.add_argument('--prepare-only',action='store_true')
    mode.add_argument('--list-cases',action='store_true')
    parser.add_argument('--report',type=Path);parser.add_argument('--artifacts',type=Path)
    args=parser.parse_args()
    with ExitStack() as stack:
        out=args.artifacts or Path(stack.enter_context(TemporaryDirectory()))
        out.mkdir(parents=True,exist_ok=True);result=run(args,out)
    text=json.dumps(result,indent=2)+'\n'
    if args.report:
        args.report.parent.mkdir(parents=True,exist_ok=True);args.report.write_text(text)
    else:sys.stdout.write(text)


if __name__=='__main__':
    main()
