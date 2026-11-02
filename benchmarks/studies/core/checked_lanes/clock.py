"""Time the complete checked square-root map or guarded byte-add call."""
import argparse
from collections import Counter, deque
from dataclasses import dataclass
import fcntl
import gzip
import itertools
import json
import os
from pathlib import Path
import random
import statistics
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
from benchmarks.studies.core.checked_lanes import maps
from benchmarks.studies.core.checked_lanes.products import cc, command
from benchmarks.studies.core.checked_lanes.run import prepared
from benchmarks.studies.ffmpeg.sibling_ticks import sample, sibling_of

FP = 'core-ieee-map-clock'
BYTE = 'core-checked-byte-clock'
ARMS = 'VCRN'
FAMILIES = ('clang','gcc')
SCENARIOS = {FP: ('finite',), BYTE: ('full','middle','first')}


@dataclass(frozen=True)
class Actor:
    program: Path
    reference: Path
    library: Path
    symbol: str
    scenario: str

    def argv(self, cpu, ready, gate):
        prefix = [self.program, self.reference, self.library, self.symbol]
        if self.scenario != 'finite':
            prefix.append(self.scenario)
        return [*prefix, str(cpu), str(ready), str(gate)]


def actors(args, products, family, scenario):
    floating = args.study == FP
    source = maps.IEEE/'map_clock.c' if floating else maps.BYTE/'byte_clock.c'
    flags = [] if args.full else ['-DMAP_REPETITIONS=512','-DSUM_REPETITIONS=512','-DEARLY_REPETITIONS=65536']
    def build(target):
        command([cc(family),'-std=c11','-O2',*flags,source,'-ldl',*(['-lm'] if floating else []),'-o',target])
    extent = 'full' if args.full else 'bounded'
    client = products.artifact(f'clocks/{family}/{source.stem}-{extent}',build)
    if floating:
        issue = lambda role: maps.floating_library(products,family,role)
        reference = issue(maps.FP_ROLES['pre'])
        controls = maps.floating_controls(products,family)
        selected, root, independent = maps.FP_ROLES['new'],'vive_roots32',('avx_roots32','rust_roots32')
    else:
        issue = lambda role: maps.byte_library(products,family,role,'sum')
        reference = issue(maps.BYTE_ROLES['pre'])
        controls = maps.byte_controls(products,family)
        selected, root, independent = maps.BYTE_ROLES['new'],'vive_combine',('checked_cpp_sum','checked_rust_sum')
    bindings = dict(V=(issue('after' if args.shipping else selected),root),
                    C=(controls,independent[0]), R=(controls,independent[1]),
                    N=(issue('before'),root) if args.shipping else (controls,independent[1]))
    return {arm:Actor(client,reference,lib,name,scenario) for arm,(lib,name) in bindings.items()}


def holders(cpu, sibling, allocation):
    held = []
    pair = {cpu,sibling}
    for task in Path('/proc').glob('[0-9]*/task/[0-9]*'):
        tid = int(task.name)
        try:
            mask = os.sched_getaffinity(tid)
        except (ProcessLookupError, FileNotFoundError, PermissionError):
            continue
        if mask & pair and not allocation <= mask:
            held.append(dict(tid=tid,mask=sorted(mask)))
    return held


def idle_screen(cpu, sibling, allocation, full):
    start = {n:sample(n) for n in (cpu,sibling)}
    active = holders(cpu,sibling,allocation)
    time.sleep(1 if full else .04)
    end = {n:sample(n) for n in start}
    active += holders(cpu,sibling,allocation)
    ticks = {n:[b-a for a,b in zip(start[n],end[n])] for n in start}
    quiet = all(busy <= .02*(idle+busy) and (not full or idle+busy >= 80) for busy,idle in ticks.values())
    return dict(admitted=not active and quiet,holders=active,ticks=ticks)


def child(actor, arm, cpu, sibling):
    ready, notify = os.pipe()
    wait, gate = os.pipe()
    argv = actor.argv(cpu,notify,wait)
    with subprocess.Popen(argv,stdout=subprocess.PIPE,stderr=subprocess.PIPE,text=True,pass_fds=(notify,wait),
                          preexec_fn=lambda:os.sched_setaffinity(0,{cpu})) as process:
        os.close(notify)
        os.close(wait)
        try:
            if os.read(ready,1) != b'R':
                _, err = process.communicate()
                raise RuntimeError(f'{actor.program} could not prepare its checked inputs: {err}')
            mask = sorted(os.sched_getaffinity(process.pid))
            tids = sorted(int(p.name) for p in Path('/proc',str(process.pid),'task').iterdir())
            before = sample(sibling)
            os.write(gate,b'G')
            stdout, stderr = process.communicate(timeout=60)
            after = sample(sibling)
        finally:
            os.close(ready)
            os.close(gate)
    if process.returncode or stderr:
        raise RuntimeError((actor.program,process.returncode,stderr))
    observed = json.loads(stdout)
    if mask != [cpu] or tids != [process.pid] or observed['pid'] != process.pid or observed['cpu'] != cpu:
        raise ValueError('The timer left its recorded thread or CPU.')
    parked = after[0] - before[0]
    admitted = not parked and not observed['voluntary'] and observed['thread_ns'] >= .99*observed['wall_ns']
    return dict(arm=arm,**observed,parked_busy=parked,admitted=admitted)


def summarize(rows):
    accepted = [row for row in rows if row['admitted']]
    groups = {}
    for case in sorted({(r['compiler'],r['scenario']) for r in accepted}):
        sample_rows = [r for r in accepted if (r['compiler'],r['scenario']) == case]
        clocks = [{c['arm']:c['wall_ns'] for c in row['children']} for row in sample_rows]
        groups['-'.join(case)] = dict(admitted=len(clocks),orders=dict(Counter(r['order'] for r in sample_rows)),
            median_ns={a:statistics.median(c[a] for c in clocks) for a in ARMS},
            median_ratio_to_rust={a:statistics.median(c[a]/c['R'] for c in clocks) for a in ARMS})
    return dict(attempted_groups=len(rows),admitted_groups=len(accepted),children=4*len(rows),cells=groups)


def grade(study):
    with gzip.open(HERE/'clock-history.json.gz','rt') as stream:
        record = json.load(stream)[study]
    results=[]
    for capture in record['captures']:
        rows = capture['attempts']
        pids = [c['pid'] for r in rows for c in r['children']]
        if len(set(pids)) != len(pids):
            raise ValueError('Repeated native process in the original capture.')
        for row in rows:
            scenario = row['scenario']
            for observation in row['children']:
                expected_repetitions = 1048576 if scenario == 'first' else 8192
                if observation['elements'] != 8192 or observation['repetitions'] != expected_repetitions:
                    raise ValueError('Original elapsed geometry disagrees with its source.')
                if study == BYTE:
                    written = {'full':8192, 'middle':4096, 'first':0}[scenario]
                    if observation['written'] != written or observation['ok'] != (scenario == 'full'):
                        raise ValueError('Original byte map changed the wrong prefix.')
                elif observation['bytes'] != 32768:
                    raise ValueError('Original square-root map produced the wrong byte count.')
            measured = all(not c['parked_busy'] and not c['voluntary'] and c['thread_ns'] >= .99*c['wall_ns']
                           for c in row['children'])
            if row['window_clear'] is not None:
                measured &= row['window_clear']
            if measured != row['admitted']:
                raise ValueError('Original physical admission disagrees with its child records.')
        results.append(dict(capture=capture['capture'],source=capture['source'],complete=capture['complete'],
                            **summarize(rows)))
    return dict(study=study,source_record=record['post'],captures=results)


def measure(args):
    products = prepared(args)
    cases = [(c,s) for c in FAMILIES for s in SCENARIOS[args.study]]
    if args.case:
        cases = [case for case in cases if '-'.join(case) in args.case]
    elif not (args.full or args.all_cases):
        cases = [cases[0]]
    if not cases:
        raise ValueError('No selected timer geometry.')
    programs = {case:actors(args,products,*case) for case in cases}
    if args.prepare_only:
        return dict(study=args.study,programs={f'{c}-{s}':str(arms['V'].program) for (c,s),arms in programs.items()})
    allocation = os.sched_getaffinity(0)
    cpu = args.cpu if args.cpu is not None else min(allocation)
    sibling = sibling_of(cpu)
    if sibling is None or cpu not in allocation:
        raise ValueError('Choose an available physical CPU with an SMT sibling.')
    rng = random.Random(args.seed)
    if args.full:
        orders = list(itertools.permutations(ARMS))*2
    else:
        orders = [ARMS[i:]+ARMS[:i] for i in range(4)]
    targets = [(case,''.join(order)) for case in cases for order in orders]
    rng.shuffle(targets)
    pending = deque(targets); attempts=[]; audits=[]
    lock_dir = Path('/tmp/vive-perf-history')
    lock_dir.mkdir(exist_ok=True)
    lock = lock_dir / f'cpu-{min(cpu,sibling)}-{max(cpu,sibling)}.lock'
    stop = time.monotonic()+args.max_seconds
    with lock.open('a+') as file:
        fcntl.flock(file,fcntl.LOCK_EX)
        while pending:
            if time.monotonic() > stop:
                raise RuntimeError('The reserved pair did not complete the admitted elapsed schedule in time.')
            if not audits or (args.full and args.study == BYTE):
                screen = idle_screen(cpu,sibling,allocation,args.full)
                if not screen['admitted']:
                    continue
            else:
                screen = dict(holders=holders(cpu,sibling,allocation))
                if screen['holders']:
                    continue
            batch=[]
            for _ in range(min(12,len(pending))):
                case,order = pending.popleft()
                observations = [child(programs[case][arm],arm,cpu,sibling) for arm in order]
                batch.append(dict(compiler=case[0],scenario=case[1],order=order,children=observations))
            end = holders(cpu,sibling,allocation)
            audits.append(dict(screen=screen,end=end))
            for row in batch:
                row['window_clear'] = not end
                row['admitted'] = not end and all(c['admitted'] for c in row['children'])
                if not row['admitted']:
                    pending.append(((row['compiler'],row['scenario']),row['order']))
                attempts.append(row)
    return dict(study=args.study,seed=args.seed,cpu=cpu,sibling=sibling,extent='original' if args.full else 'bounded',
                arms=dict(V='post-unification' if args.shipping else 'original selected compiler',
                          N='pre-unification' if args.shipping else 'repeat Rust',C='explicit AVX C++' if args.study==FP else 'C++',
                          R='Rust'),**summarize(attempts),audits=audits,attempts=attempts)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('study',choices=(FP,BYTE))
    parser.add_argument('--cache',type=Path,default=ROOT/'.research-cache/checked-lanes')
    parser.add_argument('--repo',type=Path,default=ROOT)
    parser.add_argument('--issuer-root',type=Path)
    parser.add_argument('--issuer',action='append',default=[])
    parser.add_argument('--before-core',type=Path);parser.add_argument('--core',type=Path)
    parser.add_argument('--ffmpeg-source',type=Path);parser.add_argument('--ffmpeg-build',type=Path)
    parser.add_argument('--rustc');parser.add_argument('--lake',default='lake')
    parser.add_argument('--case',action='append')
    parser.add_argument('--full',action='store_true');parser.add_argument('--all-cases',action='store_true')
    parser.add_argument('--shipping',action='store_true');parser.add_argument('--cpu',type=int)
    parser.add_argument('--max-seconds',type=float,default=1200);parser.add_argument('--seed',type=int,default=20261028)
    group=parser.add_mutually_exclusive_group()
    group.add_argument('--history',action='store_true');group.add_argument('--prepare-only',action='store_true')
    parser.add_argument('--report',type=Path)
    args=parser.parse_args()
    result=grade(args.study) if args.history else measure(args)
    text=json.dumps(result,indent=2)+'\n'
    if args.report:
        args.report.parent.mkdir(parents=True,exist_ok=True);args.report.write_text(text)
    else:
        sys.stdout.write(text)


if __name__=='__main__':
    main()
