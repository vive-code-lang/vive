"""Reconcile paired compiler and language timings and write all per-placement cells."""
import csv
import itertools
import json
import statistics as st
from collections import Counter, defaultdict
from pathlib import Path
import argparse

ARMS=('parent','candidate','rust','cpp')
def read(path):
    with path.open() as f:return list(csv.DictReader(f,delimiter='\t'))
def quartiles(values):
    return st.quantiles(values,n=4,method='inclusive')[::2]

def summarize(path,cc,dest):
    rows=read(path/'timings.tsv')
    env=json.loads((path/'environment.json').read_text())
    blocks=defaultdict(list); samples=defaultdict(list); layouts=read(path/'layout.tsv')
    for row in rows:
        key=(row['export'],row['shape'],int(row['address_mod64']))
        blocks[key,int(row['trial'])].append(row)
    assert len(layouts)==36 and all(int(r['entry_address'],16)%64==int(r['address_mod64']) for r in layouts)
    for (key,_),block in blocks.items():
        assert len(block)==4 and {r['arm'] for r in block}==set(ARMS)
        assert {int(r['cpu']) for r in block}=={env['cpu']}
        assert {int(r['calls']) for r in block}=={env['calls']}
        assert len({r['digest'] for r in block})==1
        assert sorted(int(r['position']) for r in block)==list(range(4))
        order=tuple(r['arm'] for r in sorted(block,key=lambda r:int(r['position'])))
        times={r['arm']:int(r['elapsed_ns'])/int(r['calls']) for r in block}
        samples[key].append((order,times))
    assert len(samples)==33 and len(blocks)==33*24*env['cycles']
    for key,values in sorted(samples.items()):
        orders=Counter(order for order,_ in values)
        assert orders==Counter({o:env['cycles'] for o in itertools.permutations(ARMS)})
        times=[t for _,t in values]
        ratios=[t['candidate']/t['parent'] for t in times]
        q1,q3=quartiles(ratios)
        dest.writerow((cc,*key,len(times),st.median(ratios),q1,q3,
                       *(st.median(t[a] for t in times) for a in ARMS),
                       st.median(t['candidate']/t['rust'] for t in times),
                       st.median(t['candidate']/t['cpp'] for t in times)))
    print(cc,len(rows),'rows',len(blocks),'four-arm blocks',len(samples),'cells',len(layouts),'placements')

def compile_summary(path,out):
    samples=defaultdict(dict)
    for r in read(path):
        key=r['case'],int(r['trial'])
        assert r['compiler'] not in samples[key]
        samples[key][r['compiler']]=r
    groups=defaultdict(list)
    for (case,i),block in samples.items():
        assert set(block)=={'parent','candidate'}
        assert len({r['cpu'] for r in block.values()})==1
        assert int(block['candidate']['position'])==(i+1)%2
        groups[case].append(float(block['candidate']['wall_ms'])/float(block['parent']['wall_ms']))
    with out.open('w') as f:
        table=csv.writer(f,delimiter='\t',lineterminator='\n')
        table.writerow(('case','pairs','median_ratio','q1','q3'))
        for case,values in sorted(groups.items()):
            assert len(values)==24
            table.writerow((case,len(values),st.median(values),*quartiles(values)))
    print(len(samples),'compile pairs',len(groups),'cases',
          'geometric mean',st.geometric_mean(v for vs in groups.values() for v in vs))

def main():
    p=argparse.ArgumentParser()
    for arg in ('clang','gcc','compiles','out'):p.add_argument('--'+arg,type=Path,required=True)
    a=p.parse_args();a.out.mkdir(exist_ok=True,parents=True)
    with (a.out/'cells.tsv').open('w') as f:
        table=csv.writer(f,delimiter='\t',lineterminator='\n')
        table.writerow(('cc','export','shape','address_mod64','blocks','candidate_parent','q1','q3',
                        'parent_ns','candidate_ns','rust_ns','cpp_ns','candidate_rust','candidate_cpp'))
        summarize(a.clang,'clang',table);summarize(a.gcc,'gcc',table)
    compile_summary(a.compiles,a.out/'compile-cells.tsv')

if __name__=='__main__':main()
