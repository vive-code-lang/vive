"""Compare compiler revisions on every production lift and its original native callers."""
import argparse
import concurrent.futures
import json
import os
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[4]
sys.path.insert(0,str(ROOT))
from benchmarks.studies.core.compiler_exports.mixed_packages import instructions
from benchmarks.studies.core.surface_lift import qualify
from benchmarks.studies.core.surface_lift.consumers import caller_targets


def save(path, result):
    path.write_text(json.dumps(result,indent=2)+'\n')


def entries(archive):
    # Use the same input population, tagged source and retained-frame observers as the original qualification.
    paths = qualify.git('ls-files','core/std/*.vive','ports/**/*.vive').splitlines()
    return qualify.candidates(archive, paths)


def prepare(args):
    area = args.output.resolve()
    area.mkdir(parents=True)
    programs = entries(args.lift_base)
    compiler = args.compiler.resolve()
    for row in programs:
        row['base'] = args.lift_base
    qualify.build(programs,area,args.cc,compiler,arms=('surface',))
    def export(target):
        i, (path,name) = target
        c = area/f'caller-{i}.c'
        result = subprocess.run([compiler,'export',ROOT/path,name,'vive_caller'],capture_output=True)
        if result.returncode:
            return dict(index=i,path=path,name=name,status=result.returncode,diagnostic=result.stderr.decode().strip())
        c.write_bytes(result.stdout)
        subprocess.run([args.cc,'-std=c11','-O3','-fPIC','-I',ROOT/'core/runtime','-c',c,'-o',c.with_suffix('.o')],check=True)
        return dict(index=i,path=path,name=name,status=0)
    with concurrent.futures.ThreadPoolExecutor() as pool:
        callers = list(pool.map(export, enumerate(caller_targets(args.lift_base))))
    save(area/'catalog.json',dict(revision=args.revision, entries=[[r['path'],r['name']] for r in programs], callers=callers))
    print(f'{len(programs)} procedures; {sum(c["status"]==0 for c in callers)} of {len(callers)} caller exports',flush=True)


def compare(args):
    lhs,rhs,out = args.before.resolve(),args.after.resolve(),args.output.resolve()
    out.mkdir(parents=True)
    before,after = (json.loads((p/'catalog.json').read_text()) for p in (lhs,rhs))
    programs = entries(args.lift_base)
    if before['entries'] != after['entries'] or after['entries'] != [[r['path'],r['name']] for r in programs]:
        raise ValueError('published cohorts differ')
    objects = {}
    for side,area in [('core',lhs),('surface',rhs)]:
        os.symlink(area/'surface.so',out/(side+'.so'))
        for i in range(len(programs)):
            objects[side,i] = instructions(area/'surface'/f'vive_case_{i}.o',out/f'{side}-{i}.text')
    results = qualify.compare(programs,out,objects,args.rounds,args.calls)
    save(out/'entries.json',dict(before=before['revision'],after=after['revision'],cases=results))
    if any(row['mismatch'] for row in results):
        raise ValueError('native value, refusal, caller witness or timed tape differs; see entries.json')
    callers=[]
    for left,right in zip(before['callers'],after['callers'],strict=True):
        if (left['path'],left['name'],left['status']) != (right['path'],right['name'],right['status']):
            raise ValueError(('caller admission changed',left,right))
        row=dict(left)
        if not row['status']:
            i=row['index']
            text=[]
            for side,area in [('core',lhs),('surface',rhs)]:
                c=area/f'caller-{i}.c'
                (out/f'{i}-{side}.c').symlink_to(c)
                text.append(instructions(c.with_suffix('.o'),out/f'caller-{i}-{side}.text'))
            row.update(identical=text[0]==text[1],text_bytes=list(map(len,text)))
        callers.append(row)
    save(out/'callers.json',dict(callers=callers))
    if any(row.get('identical') is False for row in callers):
        subprocess.run([sys.executable,ROOT/'benchmarks/studies/core/surface_lift/caller_runtime.py',
                        '--callers',out/'callers.json','--work',out,'--output',out/'caller-native.json'],check=True)
    print(json.dumps(dict(entries=len(results),identical_entries=sum(r['identical'] for r in results),
            observations=sum(sum(r['observations'].values()) for r in results),
            callers=sum(not r['status'] for r in callers), identical_callers=sum(r.get('identical',False) for r in callers))))


def main():
    p=argparse.ArgumentParser(description=__doc__)
    commands=p.add_subparsers(dest='command',required=True)
    arm=commands.add_parser('prepare')
    arm.add_argument('--revision',required=True)
    arm.add_argument('--compiler',type=Path,required=True)
    arm.add_argument('--cc',default='clang')
    pair=commands.add_parser('compare')
    pair.add_argument('--before',type=Path,required=True)
    pair.add_argument('--after',type=Path,required=True)
    pair.add_argument('--rounds',type=int,default=15)
    pair.add_argument('--calls',type=int,default=250000)
    for sub in (arm,pair):
        sub.add_argument('--output',type=Path,required=True)
        sub.add_argument('--lift-base',default=qualify.BASE)
    args=p.parse_args()
    (prepare if args.command=='prepare' else compare)(args)


if __name__=='__main__':
    main()
