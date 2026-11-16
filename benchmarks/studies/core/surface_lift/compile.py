"""Measure normal Core checks, C export, Clang, and package rebuilds on landed bodies."""
import argparse
import collections
import json
import statistics
import subprocess
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[4]
sys.path.insert(0, str(ROOT))
from benchmarks.studies.core.surface_lift.qualify import BASE, PROC, git


def timed(argv, *, output=subprocess.PIPE):
    start=time.perf_counter_ns()
    proc=subprocess.run(argv,capture_output=False,stdout=output,stderr=subprocess.PIPE,check=True)
    return (time.perf_counter_ns()-start)/1e6,proc.stdout


def procedures(paths, base, authored=None):
    rows=[]
    for p in paths:
        text=git('show',f'{authored}:{p}') if authored else (ROOT/p).read_text()
        if '\nsurface -> ' not in text and '\nsurface {' not in text:
            continue
        old={m[2]:m for m in PROC.finditer(git('show',f'{base}:{p}'))}
        for m in PROC.finditer(text):
            if m[3].startswith(('surface {','surface -> ')):
                if m[1]!=old[m[2]][1]:
                    raise ValueError(f'{p}: changed frame')
                rows.append((p,m[2],old[m[2]][0],m[0]))
    return rows


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--work',type=Path,required=True)
    p.add_argument('--output',type=Path,required=True)
    p.add_argument('--rounds',type=int,default=5)
    p.add_argument('--base',default=BASE)
    p.add_argument('--authored',help='hold the authored Surface cohort fixed when comparing compiler revisions')
    a=p.parse_args()
    paths=git('ls-files','core/std/*.vive','ports/**/*.vive').splitlines()
    rows=procedures(paths,a.base,a.authored)
    # Public names from different real modules can coincide. Here every body has
    # no procedure dependencies, so qualifying its local name preserves the graph.
    independent=[row for row in rows if not any(line.strip().startswith('call ') for line in row[2].splitlines())]
    names=[f'bench_procedure_{i}' for i in range(len(independent))]
    outputs={'core':{},'surface':{}}
    vive=ROOT/'core/.lake/build/bin/vive'
    native=ROOT/'core/.lake/build/bin/nativeC'
    for idx,arm in enumerate(outputs):
        directory=a.work/arm
        directory.mkdir(parents=True,exist_ok=True)
        app=directory/'lib.vive'
        parts=[]
        for (path,n,old,new),name in zip(independent,names):
            body=(old,new)[idx]
            head,_,tail=body.partition('\n')
            suffix = head.partition('proc '+n+' in ')[2]
            parts.append('proc '+name+' in '+suffix+'\n'+tail)
        app.write_text('\n'.join(parts)+'\n')
        # Cold export includes the common checked graph and native planning for
        # every selected procedure. Do not include the separate Clang process.
        args=[v for i,(n,row) in enumerate(zip(names,independent)) if '?:word' in row[2].splitlines()[0]
              for v in (n,f'vive_out_{i}')]
        cdir=directory/'generated'
        trials=collections.defaultdict(list)
        for i in range(a.rounds):
            for key,cmd in [('check',[vive,'check',app]),('export_all_fresh',[native,'export-many',app,cdir,*args])]:
                elapsed,_=timed(cmd)
                trials[key].append(elapsed)
        m=directory/'vive.toml'
        m.write_text('[package]\nname="lift"\nversion="1"\nsources=["lib.vive"]\n[exports]\n'+f'{args[0]}="vive_lift"\n')
        # Change a single exported helper while the production bodies occupy a sibling file.
        versions={'core':('  set result 10','  set result 11'),
                  'surface':('  return 10;','  return 11;')}
        helper=directory/'helper.vive'
        first='proc preference in result?:word ok = result err =\n'+(
              '  set result 10\n  return ok' if arm=='core' else 'surface {\n  return 10;\n}')+'\nend\n'
        helper.write_text(first)
        app.write_text('import helper.vive\n'+app.read_text())
        m.write_text(m.read_text()+'preference="vive_preference"\n')
        rows_stats=[]
        for i in range(a.rounds):
            cache=directory/f'build-{i}-{time.time_ns()}'
            cmd=[ROOT/'vive','package','build',m,'--cache',cache,'-o',directory/'lib.so']
            helper.write_text(first)
            for key in ('package_cold','package_noop','package_edit'):
                if key=='package_edit':
                    helper.write_text(first.replace(*versions[arm]))
                elapsed,raw=timed(cmd)
                trials[key].append(elapsed)
                state=json.loads(raw)
                rows_stats.append(dict(mode=key,checked=state.get('checked',[]),
                    cache_hit=state.get('cache_hit',False),objects=state.get('objects',[])))
        # Clang compiles each freshly exported C worker as its own translation unit.
        from concurrent.futures import ThreadPoolExecutor
        sources=sorted(cdir.glob('*.c'))
        def cc(file):
            subprocess.run(['clang','-O3','-std=c11','-I',ROOT/'core/runtime','-c',file,'-o',file.with_suffix('.o')],
                           check=True,capture_output=True)
        for i in range(a.rounds):
            t=time.perf_counter_ns()
            with ThreadPoolExecutor() as pool:
                list(pool.map(cc,sources))
            trials['clang_all_fresh'].append((time.perf_counter_ns()-t)/1e6)
        outputs[arm]=dict(trials_ms=trials,package_stats=rows_stats)
        print(arm,{k:round(statistics.median(v),2) for k,v in trials.items()},flush=True)
    a.output.write_text(json.dumps(dict(revision=git('rev-parse','HEAD').strip(),base=git('rev-parse',a.base).strip(),
        authored=git('rev-parse',a.authored or 'HEAD').strip(),procedures=len(independent),linked_procedures=len(rows)-len(independent),
        fresh_exports=len(args)//2,results=outputs),indent=2)+'\n')


if __name__=='__main__':
    main()
