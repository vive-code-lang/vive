"""Measure borrowed host entries against copy-first, scalar, Rust and C++ calls."""
import argparse
from bisect import bisect_left, bisect_right
import csv
from datetime import datetime, timezone
from functools import cache
import itertools
import json
import os
from pathlib import Path
import platform
import random
import subprocess

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[2]
CLOCK = CORE / 'bench/owned-vector'
TASKS = ('limit', 'cursor', 'lower', 'upper', 'binary')
EXPORTS = ('limit_action', 'backward_next', 'lower_bound', 'upper_bound', 'binary_search')
STORAGE = CORE / 'std/search.vive'
MASK = 2**64 - 1
SEED = 20261026


def run(*args, env=None):
    return subprocess.run(args, env=env, check=True, capture_output=True, text=True)


def scalar_limit(source):
    text = source.read_text().split('# Rust retains the deque.')[0]
    fields = ('bounded', 'limit', 'offset', 'row', 'returned')
    params = ' '.join(name + ':word' for name in fields)
    text = text.replace('frame:span action?:word', params + ' action?:word')
    return '\n'.join(line for line in text.splitlines() if not line.startswith(('  locals ', '  span.load '))) + '\n'


def build(args, out):
    cc, cxx, rust = (os.environ.get(k,v) for k,v in [('CC','clang'),('CXX','clang++'),('RUSTC','rustc')])
    flags = ['-O3', '-march=x86-64-v3']
    rflags = ['--edition=2021', '--crate-type=staticlib', '-Copt-level=3', '-Ctarget-cpu=x86-64-v3', '-Cpanic=abort']
    cflags = [*flags, '-std=c11', '-I', CORE / 'runtime']
    def obj(source, name, *extra):
        run(cc,*cflags,*extra,'-c',source,'-o',out/name)
    obj(CLOCK/'alloc_audit.c','audit.o')
    obj(HERE/'clock.c','clock.o')
    obj(HERE/'clock.c','clock-audit.o','-DAUDIT')
    obj(CORE/'runtime/runtime.c','runtime.o','-pthread')
    borrowed = args.ports / 'native_query/borrowed.vive'
    (out/'limit-scalar.vive').write_text(scalar_limit(borrowed))
    arms = {}
    for task_id, (task, export) in enumerate(zip(TASKS, EXPORTS)):
        fixed = task_id < 2
        arms[task] = (['copy','scalar'] if fixed else []) + ['span','rust','cpp','rust-checked','cpp-checked']
        for language in ('rust','cpp'):
            if language == 'cpp':
                run(cxx,*flags,'-std=c++20',f'-DTASK={task_id}','-c',HERE/'controls.cpp','-o',out/f'{task}-cpp.o')
            else:
                run(rust,*rflags,HERE/'controls.rs','-o',out/f'{task}-rust.a',
                    env={**os.environ,'VIVE_WORD_TASK':task})
        for arm in arms[task]:
            link = cc
            argspec = 'const uint64_t *p, size_t n, uint64_t key, uint64_t *out'
            header = '#include "vive_core.h"\n'
            if arm in ('span','copy','scalar'):
                native, source, name = args.candidate, borrowed if fixed else STORAGE, export
                if arm == 'copy':
                    native = args.parent
                    source, name = [(args.ports/'limit/native.vive','limit_export'),
                                    (args.ports/'cursor/native.vive','backward_next_export')][task_id]
                if arm == 'scalar':
                    source = (out/'limit-scalar.vive') if task == 'limit' else (HERE/'cursor_scalar.vive')
                unit = out/f'{task}-{arm}.c'
                unit.write_text(run(native,'export',source,name,'vive_entry').stdout)
                obj(unit,f'{task}-{arm}.o')
                library = out/f'{task}-{arm}.o'
                if arm == 'scalar':
                    count = 5 if task == 'limit' else 4
                    decl = ', '.join(['uint64_t'] * count + ['uint64_t *'])
                    passed = ', '.join([f'p[{i}]' for i in range(count)] + ['out'])
                    body = f'if (n < {count}) return false; return vive_entry({passed});'
                elif fixed:
                    decl, body = 'const uint64_t *, size_t, uint64_t *', 'return vive_entry(p,n,out);'
                else:
                    decl, body = argspec, 'return vive_entry(p,n,key,out);'
                header += f'extern bool vive_entry({decl});\n'
            else:
                language = arm.split('-')[0]
                library = out/(f'{task}-rust.a' if language == 'rust' else f'{task}-cpp.o')
                link = cxx if language == 'cpp' else cc
                header += f'extern bool host_control({argspec});\n'
                guard = ('size_t b; if (!vv_byte_range_valid(out,sizeof *out) || !vv_rt_word_span_size(p,n,&b) || '
                         '!vv_byte_range_valid(p,b) || vv_byte_ranges_overlap(p,b,out,sizeof *out)) return false;\n')
                body = (guard if arm.endswith('-checked') else '') + 'return host_control(p,n,key,out);'
            bridge = out/f'{task}-{arm}-bridge.c'
            bridge.write_text(header + f'bool bench_call({argspec}) {{ {body} }}\n')
            obj(bridge,f'{task}-{arm}-bridge.o')
            for audit in (False,True):
                suffix = '-audit' if audit else ''
                run(link,out/f'clock{suffix}.o',out/f'{task}-{arm}-bridge.o', library,
                    *([out/'runtime.o'] if arm == 'copy' else []),*([out/'audit.o'] if audit else []),
                    '-pthread','-lm','-ldl','-o',out/f'{task}-{arm}{suffix}')
    env = dict(cc=run(cc,'--version').stdout.splitlines()[0],cxx=run(cxx,'--version').stdout.splitlines()[0],
               rust=run(rust,'--version','--verbose').stdout.strip(),c_flags=flags,rust_flags=rflags,
               kernel=platform.platform(),cpu=args.cpu,seed=SEED,parent=args.parent_revision,
               candidate=args.candidate_revision,ports=args.port_revision,
               compiler_commands=[str(args.parent),str(args.candidate)],ports_directory=str(args.ports))
    return arms, env


@cache
def expected(task, n, count):
    state = 82733
    def next_word():
        nonlocal state
        state ^= (state << 13) & MASK
        state ^= state >> 7
        state ^= (state << 17) & MASK
        return state
    data = [(i // 3) * 2 for i in range(n)]
    terms = []
    for _ in range(1024):
        raw = [next_word() for _ in range(5)]
        a,b,c,d,e = (MASK if r & 31 == 31 else r & 7 for r in raw)
        key = next_word() % (2*(n//3+1))
        if task == 'limit':
            out = 0 if a and e >= b else 1 if ((d+1)&MASK) <= c else 2
        elif task == 'cursor':
            out = (int(not c) if not a else 3 if b == 1 else None if b else 2 if d else 3)
        elif task == 'upper':
            out = bisect_right(data,key)
        else:
            out = bisect_left(data,key)
            if task == 'binary' and (out == n or data[out] != key): out = None
        terms.append(MASK if out is None else 17+out)
    digest = 0
    for t in itertools.islice(itertools.cycle(terms),count):
        digest = (33*digest+t)&MASK
    return digest


def orders(arms, rng):
    # Rotations of a permutation and its reverse balance position and adjacent order.
    p = rng.sample(arms,len(arms))
    return [q[i:]+q[:i] for q in (p,list(reversed(p))) for i in range(len(p))]


def main(args):
    os.sched_setaffinity(0,{args.cpu})
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    arms, env = build(args,out)
    cases = [(t,n) for t in TASKS for n in ((5,) if t=='limit' else (4,) if t=='cursor' else (64,4096,65536))]
    def call(task,n,arm,count,audit=False):
        name = f"{task}-{arm}{'-audit' if audit else ''}"
        r = run(out/name,str(TASKS.index(task)),str(n),str(count))
        ns,d = map(int,r.stdout.split())
        assert d == expected(task,n,count),(task,n,arm,d)
        return ns,d,r.stderr
    with (out/'allocations.tsv').open('w') as f:
        w=csv.writer(f,delimiter='\t',lineterminator='\n')
        w.writerow(['task','n','arm','calls','allocations','frees','digest'])
        for task,n in cases:
            for arm in arms[task]:
                _,d,raw = call(task,n,arm,1024,True)
                m,c,a,free,resize,_ = map(int,raw.split())
                assert not resize and m+c+a == free == (1024 if arm == 'copy' else 0),(task,arm,raw)
                w.writerow([task,n,arm,1024,m+c+a,free,d])
                call(task,n,arm,8192)
    rng = random.Random(SEED)
    blocks = {}
    for task,n in cases:
        schedules = []
        for _ in range(2 if task in ('limit','cursor') else 3):
            cycle = orders(arms[task],rng)
            rng.shuffle(cycle)
            schedules.extend(cycle)
        blocks[task,n]=schedules
    env['started']=datetime.now(timezone.utc).isoformat()
    with (out/'timings.tsv').open('w',buffering=1) as f:
        w=csv.writer(f,delimiter='\t',lineterminator='\n')
        w.writerow(['trial','task','n','position','arm','cpu','calls','elapsed_ns','digest'])
        for trial in range(max(map(len,blocks.values()))):
            for task,n in rng.sample(cases,len(cases)):
                if trial >= len(blocks[task,n]): continue
                count = 131072 if task in ('limit','cursor') else 32768
                for pos,arm in enumerate(blocks[task,n][trial]):
                    ns,d,_=call(task,n,arm,count)
                    w.writerow([trial,task,n,pos,arm,args.cpu,count,ns,d])
    env['finished']=datetime.now(timezone.utc).isoformat()
    (out/'environment.json').write_text(json.dumps(env,indent=2)+'\n')


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    for name in ('parent','candidate','ports','out'): p.add_argument('--'+name,required=True,type=Path)
    for name in ('parent','candidate','port'): p.add_argument('--'+name+'-revision',required=True)
    p.add_argument('--cpu',type=int,required=True)
    main(p.parse_args())
