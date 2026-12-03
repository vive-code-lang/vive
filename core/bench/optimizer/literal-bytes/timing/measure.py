"""Measure unchanged media source with two Vive compilers and checked Rust/C++ controls."""
import argparse
import csv
import itertools
import json
import os
from pathlib import Path
import platform
import random
import subprocess

HERE=Path(__file__).resolve().parent
EXPORTS=(('wav_stream_start','wav_stream.vive','wav',1),
         ('png_file_header','png_file.vive','png',2),
         ('md5_init','md5.vive','md5',3))
ARMS=('parent','candidate','rust','cpp')
PADS=(0,16,32)
MODES=('full','truncated','bad','mixed')
SEED=20261026

def run(*args):
    return subprocess.run(args,check=True,stdout=subprocess.PIPE,text=True).stdout

def table(path,columns):
    out=path.open('w')
    writer=csv.writer(out,delimiter='\t',lineterminator='\n')
    writer.writerow(columns)
    return out,writer

def build(args, exports=EXPORTS, controls=HERE, clock_source=HERE/"clock.c", per_core_std=False, adapter=None):
    out=args.out
    flags=('-O3','-march=x86-64-v3','-ffunction-sections')
    layout_file,layout=table(out/'layout.tsv',
        ('arm','export','address_mod64','entry_address','public_text_bytes','all_text_bytes'))
    for name,filename,cfg,kind in exports:
        source=args.candidate_core/'std'/filename if cfg=='md5' else args.ports/filename
        clock=out/(name+'-clock.o')
        run(args.cc,'-std=c11',*flags,f'-DTARGET={kind}','-c',clock_source,'-o',clock)
        for arm in ARMS:
            obj=out/(arm+'-'+name+'.o')
            if arm in ('parent','candidate'):
                core=args.parent_core if arm=='parent' else args.candidate_core
                if per_core_std:
                    source=core/'std'/filename
                unit=obj.with_suffix('.c')
                entry,root=source,name
                if adapter:
                    entry,root=obj.with_suffix('.vive'),adapter.stem
                    entry.write_text(f'import {os.path.relpath(source,entry.parent)}\n'+adapter.read_text())
                unit.write_text(run(core/'.lake/build/bin/nativeC','export',entry,root,'vive_entry'))
                run(args.cc,'-std=c11',*flags,'-I',core/'runtime','-c',unit,'-o',obj)
            elif arm=='cpp':
                run(args.cxx,'-std=c++20',*flags,f'-DTARGET={kind}','-c',controls/'controls.cpp','-o',obj)
            else:
                run(args.rustc,'--edition=2021','--crate-type=lib','--cfg',cfg,'--emit=obj',
                    '-C','opt-level=3','-C','target-cpu=x86-64-v3','-C','panic=abort',controls/'controls.rs','-o',obj)
            size=sum(int(row.split()[1]) for row in run('size','-A',obj).splitlines()
                     if row.startswith('.text'))
            for pad in PADS:
                script=out/f'place-{pad}.ld'
                script.write_text('SECTIONS { .vive_entry ALIGN(64) : { . += '+str(pad)+
                                  '; KEEP(*(.text.vive_entry)) } } INSERT BEFORE .text;\n')
                exe=out/f'{arm}-{name}-{pad}'
                run(args.cc,clock,obj,'-Wl,-T,'+str(script),'-o',exe)
                entry=next(row.split() for row in run('nm','-S',exe).splitlines() if row.endswith(' vive_entry'))
                address=int(entry[0],16)
                if address%64!=pad: raise ValueError(f'{exe}: entry residue {address%64}, expected {pad}')
                layout.writerow((arm,name,pad,hex(address),int(entry[1],16),size))
    layout_file.close()

def main(exports=EXPORTS, modes=MODES, controls=HERE, clock_source=HERE/"clock.c", per_core_std=False, adapter=None):
    p=argparse.ArgumentParser(description=__doc__)
    for arg in ('parent-core','candidate-core','ports','out'):
        p.add_argument('--'+arg,type=Path,required=True)
    for arg in ('parent-revision','candidate-revision','port-revision'):
        p.add_argument('--'+arg,required=True)
    p.add_argument('--cc',default='clang')
    p.add_argument('--cxx',default='clang++')
    p.add_argument('--rustc',default='rustc')
    p.add_argument('--cpu',type=int,required=True)
    p.add_argument('--calls',type=int,default=131072)
    p.add_argument('--cycles',type=int,default=1,help='each cycle contains all 24 arm orders')
    p.add_argument('--build-only',action='store_true')
    args=p.parse_args()
    args.out=args.out.resolve()
    args.out.mkdir(exist_ok=True,parents=True)
    build(args, exports, controls, clock_source, per_core_std, adapter)
    if args.build_only:return
    os.sched_setaffinity(0,{args.cpu})
    (args.out/'environment.json').write_text(json.dumps(dict(
        parent=args.parent_revision,candidate=args.candidate_revision,ports=args.port_revision,
        cpu=args.cpu,effective_affinity=sorted(os.sched_getaffinity(0)),
        platform=platform.platform(),seed=SEED,cycles=args.cycles,calls=args.calls,
        cc=run(args.cc,'--version').splitlines()[0],cxx=run(args.cxx,'--version').splitlines()[0],
        rustc=run(args.rustc,'--version'),native_flags=['-O3','-march=x86-64-v3','-ffunction-sections'],
        rust_flags=['-Copt-level=3','-Ctarget-cpu=x86-64-v3','-Cpanic=abort']),indent=2)+'\n')
    cells=[(name,mode,pad) for name,_,cfg,_ in exports for mode in range(len(modes))
           for pad in PADS if not (cfg=='md5' and mode==2)]
    def call(arm,cell,calls):
        name,mode,pad=cell
        return run(args.out/f'{arm}-{name}-{pad}',str(mode),str(calls)).split()
    for cell in cells:
        for arm in ARMS:call(arm,cell,256)
    rng=random.Random(SEED)
    out,writer=table(args.out/'timings.tsv',
        ('trial','export','shape','address_mod64','position','arm','cpu','calls','elapsed_ns','digest'))
    orders=list(itertools.permutations(ARMS))
    for cycle in range(args.cycles):
        schedule={cell:rng.sample(orders,len(orders)) for cell in cells}
        for trial in range(len(orders)):
            for cell in rng.sample(cells,len(cells)):
                name,mode,pad=cell; digests=set()
                for pos,arm in enumerate(schedule[cell][trial]):
                    elapsed,digest=call(arm,cell,args.calls)
                    digests.add(digest)
                    writer.writerow((cycle*len(orders)+trial,name,modes[mode],pad,pos,arm,args.cpu,args.calls,elapsed,digest))
                if len(digests)!=1:raise ValueError(f'arm disagreement at {cell}')
            out.flush()
    out.close()

if __name__=='__main__': main()
