"""Measure the original checked byte classifier, projected region and cutoff solver."""
import argparse
from collections import defaultdict
from contextlib import ExitStack
import gzip
import json
import os
from pathlib import Path
import re
import statistics
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0,str(ROOT))
from benchmarks.studies.core.predicate_solver import prepare
from benchmarks.studies.core.optimizer.instructions import guest_instructions

FAST = {'classifier':'json','region':'json-digits','cutoff':'periodic-mask'}


def schedule(spec, args):
    original = spec['original']
    cases = args.case or (list(spec['inputs']) if args.full or args.all_cases else [FAST[args.family]])
    if missing := set(cases)-spec['inputs'].keys():
        raise ValueError(f'Unknown {args.family} cases: {sorted(missing)}')
    rows = [row for row in original if row['case'] in cases]
    if args.full:
        return rows
    counts = sorted({row['repetitions'] for row in original})
    return [dict(row,repetitions=counts.index(row['repetitions'])+1) for row in rows if row['order']==0]


def witness(lines, repetitions):
    match = re.fullmatch(r'queries (\d+) repeats (\d+) total (\d+)',lines[-1])
    if not match or int(match[2]) != repetitions or int(match[3]) % repetitions:
        raise ValueError(lines[-1])
    return (lines[:-1],int(match[1]),int(match[3])//repetitions)


def marginal(rows):
    pairs = defaultdict(dict)
    for row in rows:
        pairs[row['case'],row['role'],row['order']][row['repetitions']] = row['ir']
    values = defaultdict(list)
    for (case,role,_), pair in pairs.items():
        lo,hi = sorted(pair)
        values[case,role].append((pair[hi]-pair[lo])/(hi-lo))
    return [dict(case=case,role=role,ir_per_repeat=statistics.median(samples),orders=samples)
            for (case,role),samples in values.items()]


def child(args, command, base, stdlib):
    if not args.check_only:
        command = [args.valgrind,'--quiet','--tool=callgrind','--instr-atstart=no',
                   '--callgrind-out-file='+str(base),*command]
    with subprocess.Popen(command,stdout=subprocess.PIPE,stderr=subprocess.PIPE,
                          env=os.environ|{'VIVE_STDLIB':str(stdlib)}) as process:
        stdout,stderr = process.communicate()
    if process.returncode:
        raise ValueError((process.returncode,stderr.decode()[-1000:]))
    return process.pid,stdout.decode().splitlines()


def marked_row(args, source, lines, expected, pid, mark):
    case,role,reps,order = (source[k] for k in ('case','role','repetitions','order'))
    values,queries,score = witness(lines,reps)
    if (values,queries,score) != expected:
        raise ValueError((case,role,'checked classifier or admission witness differs'))
    row = dict(case=case,role=role,repetitions=reps,order=order,pid=pid,queries=queries,score_per_repeat=score)
    if not args.check_only:
        text = mark.read_text()
        if 'Client Request: solve' not in text or f'pid: {pid}\n' not in text or 'events: Ir\n' not in text:
            raise ValueError((case,role,'missing original solve mark'))
        row['ir'] = guest_instructions(mark)
        if args.full:
            row['original_ir'] = source['ir']
    return row


def execute(args, spec, out):
    if args.list_cases:
        return spec['inputs']
    if args.history:
        return dict(study=args.family,original_marks=len(spec['original']),marginal=marginal(spec['original']))
    core = prepare.issuer(args)
    binary = prepare.actor(args,core)
    paths,stdlib = prepare.inputs(args,spec['inputs'])
    if args.prepare_only:
        return dict(issuer=spec['issuer'],core=str(core),program=str(binary),inputs={k:str(p) for k,p in paths.items()})
    expected = {r['case']:witness(r['output'],r['repetitions']) for r in spec['original']}
    rows = []
    selection = schedule(spec,args)
    if args.full:
        for source in selection:
            case,role,reps,order = (source[k] for k in ('case','role','repetitions','order'))
            base = out/f'{case}-{role}-{order}-{reps}.cg'
            command = [binary,role,str(reps),paths[case],spec['inputs'][case]['procedure']]
            pid,lines = child(args,command,base,stdlib)
            rows.append(marked_row(args,source,lines,expected[case],pid,Path(str(base)+'.1')))
    else:
        by_case = defaultdict(dict)
        for source in selection:
            by_case[source['case']][source['role'],source['repetitions']] = source
        for case, cells in by_case.items():
            base = out/(case+'-panel.cg')
            command = [binary,paths[case],spec['inputs'][case]['procedure']]
            pid,lines = child(args,command,base,stdlib)
            prefix,results = lines[:-len(cells)],lines[-len(cells):]
            for i,result in enumerate(results,1):
                role,summary = result.split(' ',1)
                reps = int(summary.split()[3])
                rows.append(marked_row(args,cells[role,reps],[*prefix,summary],expected[case],pid,Path(str(base)+'.'+str(i))))
    result = dict(study=args.family,issuer=spec['issuer'],public_programs=prepare.PUBLIC,core=str(core),program=str(binary),
                  full=args.full,processes=len({r['pid'] for r in rows}),observations=rows,
                  witnesses={case:expected[case][0] for case in dict.fromkeys(r['case'] for r in rows)})
    if not args.check_only:
        result['marginal'] = marginal(rows)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('family',choices=('classifier','region','cutoff'))
    parser.add_argument('--repo',type=Path,default=ROOT)
    parser.add_argument('--cache',type=Path,default=ROOT/'.research-cache/predicate-solver')
    parser.add_argument('--core',type=Path,help='Already built historical Core SDK for this solver.')
    parser.add_argument('--lake',default='lake');parser.add_argument('--cc',default='clang-18')
    parser.add_argument('--valgrind',default='valgrind')
    parser.add_argument('--case',action='append');parser.add_argument('--all-cases',action='store_true')
    parser.add_argument('--full',action='store_true')
    modes=parser.add_mutually_exclusive_group()
    for name in ('list-cases','history','check-only','prepare-only'):
        modes.add_argument('--'+name,action='store_true')
    parser.add_argument('--artifacts',type=Path);parser.add_argument('--report',type=Path)
    args=parser.parse_args()
    args.cache,args.repo=args.cache.resolve(),args.repo.resolve()
    if args.core: args.core=args.core.resolve()
    with gzip.open(HERE/'history.json.gz','rt') as stream:
        spec=json.load(stream)[args.family]
    with ExitStack() as stack:
        out=args.artifacts or Path(stack.enter_context(TemporaryDirectory()))
        out.mkdir(parents=True,exist_ok=True); result=execute(args,spec,out)
    text=json.dumps(result,indent=2)+'\n'
    if args.report:
        args.report.parent.mkdir(parents=True,exist_ok=True);args.report.write_text(text)
    else:sys.stdout.write(text)


if __name__=='__main__':
    main()
