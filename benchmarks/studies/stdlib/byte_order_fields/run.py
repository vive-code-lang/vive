"""Replay the individually marked byte-order fields from the original warmed caller."""
import argparse
import gzip
import json
import os
from pathlib import Path
import random
import re
import shutil
import statistics
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
from benchmarks.measure import median_interval, orders
from benchmarks.studies.defradb.regolith_order.products import framed_sources, invoke
from benchmarks.studies.defradb.regolith_order.run import bind, pinned_rust
from benchmarks.toolchain_sources import issuer_lock

ORIGINAL = json.loads(gzip.decompress((HERE / "original.json.gz").read_bytes()))
GEOMETRY = {(n, mode) for n in ORIGINAL['geometry']['lengths'] for mode in range(5) if n or not mode}
HISTORICAL = ('held', 'rust', 'cpp', 'selected')
FROZEN = ('before', 'rust', 'cpp', 'after')


def prepare(args, role, timed):
    folder = args.cache / 'named-byte-order' / (role + ('-clock' if timed else ''))
    program = folder / 'subject'
    with issuer_lock(folder):
        if not program.exists():
            folder.mkdir(parents=True, exist_ok=True)
            body, runtime, objects = framed_sources(args, role, folder)
            host = HERE / 'source/warm.c'
            flags = []
            if timed:
                host = folder / 'clock.c'
                host.write_text((HERE / 'source/warm.c').read_text().replace('#include <valgrind/callgrind.h>', '#include "clock.h"'))
                flags = ['-D_POSIX_C_SOURCE=200809L', '-I', HERE / 'source']
            temporary = folder / 'linked'
            invoke(folder, 'link', [args.cc, '-O3', '-std=c11', '-I', runtime, *flags, body, host, *objects, '-o', temporary])
            os.replace(temporary, program)
    return program


def read_dump(path, pid):
    text = path.read_text()
    actual = int(re.search(r'^pid: (\d+)$', text, re.M)[1])
    if actual != pid or not re.search(r'^events: Ir$', text, re.M):
        raise ValueError(f'{path} is not the measured child’s Ir profile')
    return (re.search(r'^desc: Trigger: (.+)$', text, re.M)[1],
            int(re.search(r'^totals: (\d+)$', text, re.M)[1]),
            int(re.search(r'^summary: (\d+)$', text, re.M)[1]))


def run_child(args, role, index, reverse, subject, output, alias):
    bind(subject, alias)
    name = f'{index}-{role}'
    profile = output / (name + '.cg')
    command = [str(alias)]
    if args.events == 'instructions':
        command = [shutil.which(args.valgrind), '--tool=callgrind', '--instr-atstart=no',
                   '--callgrind-out-file=' + str(profile), *command]
    # The original three-byte-offset stack arrays select different aligned libc loops.
    env = {'SCAN_REVERSE': str(int(reverse)), 'VIVE_FIELD_STACK_PADDING': 'x' * args.stack_padding}
    process = subprocess.Popen(command, stdout=subprocess.PIPE, stderr=subprocess.PIPE, env=env)
    stdout, stderr = process.communicate()
    (output / (name+'.stdout')).write_bytes(stdout)
    (output / (name+'.stderr')).write_bytes(stderr)
    if process.returncode or b'61 checked cells' not in stdout:
        raise ValueError(f'{role} failed its 1,952 orders: {stderr[-600:]!r}')
    fields, termination = [], None
    if args.events == 'instructions':
        for path in output.glob(profile.name+'.*'):
            label, ir, summary = read_dump(path, process.pid)
            n, mode = map(int, re.fullmatch(r'Client Request: (\d+)-(\d+)', label).groups())
            fields.append({'n':n,'mode':mode,'guest_Ir':ir,'summary_Ir':summary})
        label, ir, summary = read_dump(profile, process.pid)
        if label != 'Program termination':
            raise ValueError(label)
        termination = {'guest_Ir':ir,'summary_Ir':summary}
    elif args.events == 'elapsed':
        fields = [{'n':int(n),'mode':int(mode),'ns':int(ns)} for n,mode,ns in
                  re.findall(rb'^clock (\d+)-(\d+) (\d+)$', stdout, re.M)]
    geometry = {(row['n'], row['mode']) for row in fields}
    if args.events in ('instructions', 'elapsed') and (geometry != GEOMETRY or len(fields) != len(geometry)):
        raise ValueError(f'{role} did not measure the 61 original inputs')
    return {'role':role,'index':index,'reverse':bool(reverse),'pid':process.pid,'calls_checked':61*32,
            'argv':command,'fields':sorted(fields,key=lambda r:(r['n'],r['mode'])),'termination':termination}


def compare_original(children):
    original = {(row['role'], row['rep'], row['n'], row['mode']): row for row in ORIGINAL['marks']}
    terminations = {(row['role'], row['rep']): row for row in ORIGINAL['terminations']}
    fields, residuals, differences = 0, 0, []
    for child in children:
        role, rep = child['role'], child['index']
        if (role, rep) not in terminations:
            continue
        for field in child['fields']:
            key = (role, rep, field['n'], field['mode'])
            archived = original[key]
            fields += 1
            if field['guest_Ir'] != archived['guest_Ir'] or field['summary_Ir'] != archived['summary_Ir']:
                differences.append({'role': role, 'rep': rep, 'n': field['n'], 'mode': field['mode'],
                                    'archived_Ir': archived['guest_Ir'], 'fresh_Ir': field['guest_Ir']})
        source = terminations[role, rep]
        if all(child['termination'][name] == source[name] for name in ('guest_Ir', 'summary_Ir')):
            residuals += 1
    return {'compared_named_fields': fields, 'matching_named_fields': fields - len(differences),
            'matching_termination_dumps': residuals, 'differences': differences}


def elapsed_rows(children, roles):
    times = {(c['index'],c['role'],row['n'],row['mode']):row['ns'] for c in children for row in c['fields']}
    blocks = max(c['index'] for c in children)+1
    reference = 'after' if 'after' in roles else 'selected' if 'selected' in roles else roles[0]
    result=[]
    for n,mode in sorted(GEOMETRY):
        by_role = {r:[times[i,r,n,mode] for i in range(blocks)] for r in roles}
        comparisons = {}
        for role in roles:
            if role != reference:
                ratios = [x/y for x,y in zip(by_role[reference],by_role[role])]
                comparisons[role] = {'median':statistics.median(ratios),'interval95':median_interval(ratios)}
        result.append({'n':n,'mode':mode,'ns_per_call':{r:statistics.median(v)/32 for r,v in by_role.items()},
                       'reference':reference,'reference_over':comparisons})
    return result


def run(args, output):
    output.mkdir(parents=True, exist_ok=True)
    result = {'events': args.events, 'calls_per_field': 32, 'stack_padding_bytes': args.stack_padding,
              'children': []}
    if args.events == 'regrade':
        for role in HISTORICAL:
            for rep in (0, 1):
                fields = [row for row in ORIGINAL['marks'] if (row['role'], row['rep']) == (role, rep)]
                if len(fields) != len(GEOMETRY) or {(row['n'], row['mode']) for row in fields} != GEOMETRY:
                    raise ValueError(f'archived input grid is incomplete for {role} order {rep}')
        result.update(original_fields=len(ORIGINAL['marks']), original_terminations=ORIGINAL['terminations'])
    else:
        allowed = FROZEN if args.frozen else HISTORICAL
        roles = tuple(args.role or (allowed if args.frozen or args.original else ('selected','rust')))
        if any(role not in allowed for role in roles):
            raise ValueError(f'available roles: {allowed}')
        if 'rust' in roles:
            args.control_rustc = pinned_rust(args.control_rustc, '1.97.1')
        timed = args.events in ('elapsed','prepare-clock')
        subjects = {role:prepare(args,role,timed) for role in roles}
        result['products']={r:str(p) for r,p in subjects.items()}
        if args.events not in ('prepare','prepare-clock'):
            schedules = (roles, roles[::-1]) if args.original else (roles,)
            if timed:
                schedules = orders(roles, args.blocks, random.Random(args.seed))
            with tempfile.TemporaryDirectory(prefix='vive-byte-order-', dir='/tmp') as temporary:
                root = Path(temporary).resolve()
                alias = root / ('s' * (ORIGINAL['argv0_bytes'] - len(str(root)) - 1))
                for index,schedule in enumerate(schedules):
                    for role in schedule:
                        result['children'].append(run_child(args,role,index,index%2,subjects[role],output,alias))
        if args.events == 'instructions':
            result['archive_comparison'] = compare_original(result['children'])
        if args.events == 'elapsed':
            result.update(seed=args.seed, blocks=args.blocks, elapsed=elapsed_rows(result['children'], roles))
    (output/'result.json').write_text(json.dumps(result,indent=2)+'\n')
    if args.events == 'regrade':
        print(f"{result['original_fields']} archived fields and {len(result['original_terminations'])} residual dumps")
    else:
        print(f"{len(result['children'])} children, {sum(len(c['fields']) for c in result['children'])} named {args.events} fields")


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--events',choices=('instructions','elapsed','check','prepare','prepare-clock','regrade'),default='instructions')
    p.add_argument('--original',action='store_true',help='run all four actors in both original geometry orders')
    p.add_argument('--frozen',action='store_true',help='use before/after Core with the original Rust and Clang++ controls')
    p.add_argument('--role',action='append')
    p.add_argument('--stack-padding', type=int, default=16,
                   help='bytes added to the guest environment to select the original libc alignment')
    p.add_argument('--blocks',type=int,default=16)
    p.add_argument('--seed',type=int,default=20261102)
    p.add_argument('--repo',type=Path,default=Path(os.environ.get('VIVE_BENCH_CHECKOUT',ROOT)))
    p.add_argument('--cache',type=Path,default=Path(tempfile.gettempdir())/'vive-regolith-order')
    p.add_argument('--artifacts',type=Path)
    p.add_argument('--before-core',type=Path)
    p.add_argument('--after-core',type=Path)
    p.add_argument('--cc',default=os.environ.get('CC','clang-18'))
    p.add_argument('--cxx',default=os.environ.get('CXX','clang++-18'))
    p.add_argument('--control-rustc',type=Path)
    p.add_argument('--lake',default=os.environ.get('LAKE','lake'))
    p.add_argument('--valgrind',default='valgrind')
    args = p.parse_args()
    args.cache = args.cache.resolve()
    if args.artifacts:
        run(args, args.artifacts.resolve())
    else:
        with tempfile.TemporaryDirectory(prefix='vive-byte-fields-') as temporary:
            run(args, Path(temporary))

if __name__ == '__main__':
    main()
