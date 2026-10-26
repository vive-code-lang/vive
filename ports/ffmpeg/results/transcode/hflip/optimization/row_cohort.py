"""Run checked/control rows in one process with balanced ordering."""
import argparse
import csv
import datetime
from collections import Counter
import json
import os
from pathlib import Path
import random
import statistics
import subprocess
import sys

NAMES=['published','independent','ordinary','packed4','reverse']
SHAPES=[(160,1),(319,1),(320,1),(32,3),(383,3),(384,3)]


def prepare(out, roots, driver):
    out.mkdir(exist_ok=True,parents=True)
    for label,source in zip(NAMES,roots):
        (out/(label+'.c')).write_bytes(source.read_bytes())
    text=driver.read_text()
    a=text.index('bool vive_hflip_row(');b=text.index('\n',a)
    prototype=text[a:b]
    declarations='\n'.join(prototype.replace('vive_hflip_row','vive_'+label) for label in NAMES)
    declarations+='\ntypedef '+prototype.replace('vive_hflip_row','fn')+'\nstatic fn *active;\n'
    text=text[:a]+declarations+text[b:]
    text=text.replace('if (!vive_hflip_row(', 'if (!active(')
    text=text[:text.index('int main(')]+'''
int main(void) {
    static fn *const impl[] = {vive_published,vive_independent,vive_ordinary,vive_packed4,vive_reverse};
    unsigned index, shape, unit, block, position;
    uint64_t count;
    while (scanf("%u %u %u %" SCNu64 " %u %u",&index,&shape,&unit,&count,&block,&position) == 6) {
        if (index >= sizeof(impl)/sizeof(*impl) || count == 0) fail("Invalid block input.");
        active = impl[index];
        if (block) printf("%u\\t%u\\t%u\\t",index,block,position);
        exercise(shape,unit,count,block != 0);
    }
    return ferror(stdin) ? 1 : 0;
}
'''
    (out/'cohort.c').write_text(text)


def build(out,cc,include,march):
    common=[cc,'-std=c11','-O3','-fPIC',*(['-march='+march] if march else []),'-I',include]
    for name in NAMES:
        subprocess.run([*common,'-Dvive_hflip_row=vive_'+name,'-c',out/(name+'.c'),'-o',out/(name+'.o')],check=True)
    subprocess.run([*common,out/'cohort.c',*[out/(n+'.o') for n in NAMES],'-o',out/'row-cohort'],check=True)


def probe(out,timed):
    rng=random.Random(20261026)
    def row(arm,w,unit,repeat,block,position):return f'{arm} {w} {unit} {repeat} {block} {position}'
    lines=[row(i,w,unit,2,0,0) for i in range(len(NAMES)) for w,unit in SHAPES]
    if timed:
        orders={}
        for shape in SHAPES:
            labels=list(range(5));rng.shuffle(labels)
            base=(0,1,4,2,3)
            a=[tuple(labels[(i+j)%5] for i in row) for row in (base,base[::-1]) for j in range(5)]*2
            rng.shuffle(a)
            assert all(set(Counter(o[pos] for o in a).values())=={4} for pos in range(5))
            pairs=Counter(pair for order in a for pair in zip(order,order[1:]))
            assert len(pairs)==20 and set(pairs.values())=={4}
            orders[shape]=a
        for b in range(20):
            cases=SHAPES.copy();rng.shuffle(cases)
            for w,unit in cases:
                for ix,i in enumerate(orders[(w,unit)][b]):
                    lines.append(row(i,w,unit,8*1024*1024//(w*unit),b+1,ix+1))
    started=datetime.datetime.now(datetime.timezone.utc).isoformat()
    live=subprocess.run([out/'row-cohort'],input='\n'.join(lines)+'\n',text=True,capture_output=True,check=True)
    finished=datetime.datetime.now(datetime.timezone.utc).isoformat()
    if not timed:
        assert not live.stdout
        return
    records=[]
    for line in live.stdout.splitlines():
        i,b,pos,obs=line.split('\t',3);sample=json.loads(obs)
        records.append([int(b),f"{sample['pixels']}x{sample['unit']}",int(pos),NAMES[int(i)],sample['elapsed_ns'],sample['iterations'],sample['elapsed_ns']/sample['iterations'],sample['sample']])
    assert len(records)==20*len(SHAPES)*len(NAMES)
    with (out/'rows.tsv').open('w',newline='') as stream:
        writer=csv.writer(stream,delimiter='\t');writer.writerow(['block','shape','position','arm','elapsed_ns','iterations','ns_per_row','sample']);writer.writerows(records)
    (out/'time.json').write_text(json.dumps({'started':started,'finished':finished,'seed':20261026,'blocks':20,'written_target_per_observation':8*1024*1024},indent=2)+'\n')
    for w,unit in SHAPES:
        shape=f'{w}x{unit}';selected=[p for p in records if p[1]==shape]
        data={(b,k):ns for b,_,_,k,_,_,ns,_ in selected}
        assert len({x[-1] for x in selected})==1
        col=[shape]
        for right in ('published','independent','ordinary','packed4'):
            ratios=[data[b,'reverse']/data[b,right] for b in range(1,21)]
            q1,_,q3=statistics.quantiles(ratios,n=4,method='inclusive')
            col.append(f'{statistics.median(ratios):.3f} [{q1:.3f},{q3:.3f}]')
        print('\t'.join(col))


def main():
    p=argparse.ArgumentParser();p.add_argument('--out',type=Path,required=True)
    p.add_argument('--prepare',nargs=6,type=Path,metavar=('PUBLISHED','INDEPENDENT','ORDINARY','PACKED4','REVERSE','DRIVER'))
    p.add_argument('--cc',default='cc');p.add_argument('--runtime',type=Path);p.add_argument('--march')
    p.add_argument('--verify',action='store_true');p.add_argument('--measure',action='store_true')
    args=p.parse_args();out=args.out.resolve()
    if args.prepare:prepare(out,args.prepare[:5],args.prepare[5])
    if args.runtime: build(out,args.cc,args.runtime,args.march)
    if args.verify or args.measure:probe(out,args.measure)


if __name__=='__main__':
    main()
