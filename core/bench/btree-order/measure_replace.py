"""Build complete BTreeSet replacement workloads and verify both link layouts."""
import argparse
import csv
from functools import cache
import json
from itertools import product
import os
from pathlib import Path
import sys

from recover_check import BIN, CORE, HERE, MASK, SOURCE
sys.path.insert(0, str(CORE))
from bench.algorithms.measure import CLOCK, SIZES, run
sys.path.insert(0, str(CORE/'bench/btree-into'))
from sample_clear import LAYOUTS, measure

MODES = {'vive-direct': 0, 'vive-composed': 8, 'rust-direct': 0, 'rust-composed': 8}


@cache
def digest(n, mode):
    scenario = mode % 8
    tree = {k:k+100 for k in range(n)}
    h = 7
    for i in range(n if scenario else 0):
        if scenario == 2:
            key = n//2
        elif scenario == 3 or (scenario == 4 and i % 2):
            key = n+i
        else:
            key = (i*2654435761+97) % n
        old = tree.get(key)
        h = (h*33 + (old is not None)) & MASK
        if old is not None:
            h = (h*33*33 + key*33 + old) & MASK
        tree[key] = 90000+i
    for key, value in sorted(tree.items()):
        h = (h*33*33 + key*33 + value) & MASK
    return h


def build(out):
    cc, rust = os.getenv('CC','clang'), os.getenv('RUSTC','rustc')
    cflags = ['-O3','-std=c11','-march=x86-64-v3']
    rflags = ['--edition=2021','--crate-type=staticlib','--cfg','vive_clock','-Copt-level=3',
              '-Cpanic=abort','-Ctarget-cpu=x86-64-v3']
    (out/'replace.c').write_text(run(BIN/'nativeC','export',SOURCE,'replace_clock','vive_replace').stdout)
    run(cc,*cflags,'-DVIVE_OBSERVE=0','-I',CORE/'runtime','-c',out/'replace.c','-o',out/'replace.o')
    run(rust,*rflags,HERE/'stock.rs','-o',out/'stock.a')
    for lang,sym,code in [('vive','vive_replace','replace.o'),('rust','run_replace','stock.a')]:
        driver=out/f'replace-{lang}-driver.o'
        run(cc,*cflags,'-DKERNEL='+sym,'-c',CLOCK/'driver.c','-o',driver)
        for layout,objects in [('clock-first',(driver,out/code)),('kernel-first',(out/code,driver))]:
            run(cc,'-Wl,-u,'+sym,*objects,'-pthread','-lm','-ldl','-o',out/f'replace-{lang}-{layout}')
    return dict(cc=run(cc,'--version').stdout.splitlines()[0],rust=run(rust,'--version','--verbose').stdout,
                cflags=cflags,rustflags=rflags,source=run('git','-C',CORE,'rev-parse','HEAD').stdout.strip())


def allocations(out):
    cc = os.getenv('CC','clang')
    flags = ['-O3','-std=c11','-march=x86-64-v3']
    audit = out/'audit.o'
    run(cc, *flags, '-DALLOCATION_PAYLOAD_WORDS=1', '-c', CLOCK/'alloc_audit.c', '-o', audit)
    with (out/'replace-allocations.tsv').open('w') as f:
        table=csv.writer(f, delimiter='\t', lineterminator='\n')
        table.writerow(('n','mode','arm','malloc','calloc','initial_realloc','frees','resizes',
                        'eight_byte','expected_payloads','digest'))
        for lang,symbol,obj in [('vive','vive_replace','replace.o'),('rust','run_replace','stock.a')]:
            exe=out/f'replace-{lang}-audit'
            run(cc, *flags, '-DKERNEL='+symbol, '-DOWNED_ALLOC_AUDIT=1', CLOCK/'driver.c', audit,
                out/obj, '-pthread', '-lm', '-ldl', '-o', exe)
            for n,mode,policy in product(SIZES,range(5),('direct','composed')):
                arm=f'{lang}-{policy}'
                result=run(exe,str(n),str(mode+MODES[arm]),'1')
                counts=list(map(int,result.stderr.split()))
                want=digest(n,mode)
                assert int(result.stdout.split()[0])==want and sum(counts[:3])==counts[3]
                payloads=n if mode==0 else 2*n
                assert counts[5]==payloads,(n,mode,arm,counts,payloads)
                table.writerow((n,mode,arm,*counts,payloads,want))


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--out',type=Path,required=True)
    p.add_argument('--cpu',type=int)
    p.add_argument('--target-ms',type=int,default=175)
    args=p.parse_args();out=args.out.resolve();out.mkdir(parents=True,exist_ok=True)
    environment=build(out); controls=references=0
    for n in (0,1,4,17,*SIZES):
        for mode in (*range(5),*range(8,13)):
            want=digest(n,mode)
            if n<=17:
                result=run(BIN/'nativeC','reference',SOURCE,'replace_clock',str(n),str(mode),'--fuel','2000000')
                assert json.loads(result.stdout)=={'status':'ok','result':want}
                references+=1
            for lang in ('vive','rust'):
                for layout in ('clock-first','kernel-first'):
                    result=run(out/f'replace-{lang}-{layout}',str(n),str(mode),'1')
                    assert int(result.stdout.split()[0])==want,(n,mode,lang,layout)
                    controls+=1
    allocations(out)
    if args.cpu is not None:
        measure(out, args.cpu, list(product(('replace',),SIZES,range(5),LAYOUTS)),
                lambda kind,n,mode:digest(n,mode), args.target_ms,
                modes=MODES, seed=463771, name='replace')
    (out/'environment.json').write_text(json.dumps(environment,indent=2)+'\n')
    print(f'{controls} native and stock Rust lifecycle controls, {references} Reference, 40 balanced allocation histories')


if __name__=='__main__':
    main()
