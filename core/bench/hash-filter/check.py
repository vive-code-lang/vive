"""Compare the actual Rust predicates, observe resident borrows, and force allocation refusals."""
import argparse
import gzip
from itertools import product
import json
import os
from pathlib import Path
import re
import subprocess as sp
import sys

here = Path(__file__).resolve().parent
core = here.parents[1]
sys.path.insert(0, str(here.parent))
from host_oracle import run_lean;source=here/'workload.vive'
parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('--issuer',type=Path,required=True);parser.add_argument('--out',type=Path,required=True)
args=parser.parse_args();issuer=args.issuer.resolve();out=args.out.resolve();out.mkdir()
bins=(issuer/'.lake/build/bin').resolve()
def run(*argv,data=None):
    p=sp.run(argv,input=data,capture_output=True,text=True)
    if p.returncode:raise RuntimeError((list(map(str,argv)),p.returncode,p.stderr[-1800:]))
    return p.stdout
def tape(rows):return ''.join(' '.join(map(str,row))+'\n' for row in rows)
def parse(line):
    marks,body=line.split('|');okay,h,count,*events=body.split()
    return tuple(map(int,marks.split())),(int(okay),int(h)),int(count),[tuple(map(int,x.split(','))) for x in events]
checked=run(bins/'vive','check',source);(out/'checked.stdout').write_text(checked)
unit=run(bins/'nativeC','export',source,'filter_owner','vive_hash_filter')
(out/'pristine.c').write_text(unit)
worker = here.parent / 'slice-match/query-only/Worker.lean'
names = ('set_filter', 'set_filter_item', 'set_filter_keep', 'set_filter_take', 'set_filter_close', 'set_unlink_at')
workers = run_lean(issuer, worker, source, 'filter_owner', *names)
symbols = dict(zip(names, workers.splitlines(), strict=True))
def body(sym):return re.search(r'^static inline (?:bool|int) '+sym+r'\([^\n]+\) \{\n.*?^\}',unit,re.M|re.S)[0]
signature=body(symbols['set_unlink_at']).splitlines()[0]
pred,link_cell=[('*' if pointer else '')+name for pointer,name in
                re.findall(r'\buint64_t (\*restrict )?(a[35])\b',signature)]
unlink=f'unlink_position(a1,{pred},{link_cell},observed_dirs);'
set_type=re.search(r'\((vv_type_\d+) \*restrict a0,',body(symbols['set_filter']))[1]
header=f'\n#define SET_RECORD {set_type}\n#include "observe.inc"\n\n'
end = max(m.end() for m in re.finditer(r"^} vv_type_\d+;\n", unit, re.M))
unit = unit[:end] + header + unit[end:]
for proc,hook,entry in [('set_filter','begin_scan(a0);',True),('set_filter_item','borrowed_item(*a1);',False),
                        ('set_filter_keep','kept_item();',False),('set_filter_take','took_item(a2);',False),
                        ('set_filter_close','end_scan(a1);',False),('set_unlink_at',unlink,True)]:
    block=body(symbols[proc]);marker=') {\n' if entry else 'return true;'
    assert block.count(marker)==1,(proc,marker)
    replacement=marker+'  '+hook+'\n' if entry else hook+' '+marker
    unit=unit.replace(block,block.replace(marker,replacement),1)
(out/'observed.c').write_text(unit)
cc=os.environ['CC'];rust=os.environ['RUSTC']
version=run(rust,'--version').strip();assert version.startswith('rustc 1.88.0 ')
run(rust,'--edition=2021','-O',here/'stock.rs','-o',out/'rust')
for exe,flags in [('native',[]),('audit',['-DAUDIT'])]:
    run(cc,'-std=c11','-O2','-fsanitize=address,undefined','-fno-sanitize-recover=all',*flags,
        '-I',core/'runtime','-I',out,'-I',here,here/'host.c','-o',out/exe)
cases=[(cap,n,holes,p,limit,refill) for n in (0,1,3,8,17,31,63)
       for cap,holes,p,limit,refill in product(sorted({n+1,128}),range(2),range(4),sorted({0,1,3,n+1}),range(2))]
# Keys 4 and 25 lie between two original residents in their 64-slot bucket chains.
cases.extend((64,63,0,4+key,limit,refill) for key,limit,refill in product((4,25),(0,1,64),range(2)))
(out/'cases.tsv').write_text(tape(cases));gold=run(out/'rust',data=tape(cases)).splitlines()
(out/'rust.tsv').write_text('\n'.join(gold)+'\n')
native=run(out/'native',data=tape([(*c,report,-1) for c in cases for report in range(4)])).splitlines()
(out/'native.tsv').write_text('\n'.join(native)+'\n')
seen=total=0;refs=[];maximum=heads=middles=tails=0
with gzip.open(out/'histories.tsv.gz','wt',compresslevel=2) as raw:
    for ix,(c,g) in enumerate(zip(cases,gold,strict=True)):
        cap,n,holes,p,limit,refill=c;rust_removed,rust_visited,rust_remain,rust_added,rust_retain=map(int,g.split())
        before=sum(1<<i for i in range(n) if not holes or i&3!=2)
        eligible=sum(1<<i for i in range(n) if before>>i&1 and (p==1 or p==2 and i&1==0 or p==3 and i&3==1 or p>=4 and i==p-4))
        normal,=run(out/'audit',data=tape([(*c,2,-1)])).splitlines();marks,ans,calls,events=parse(normal)
        opened,at,end,callbacks,yielded,chain,head,middle,tail,removed,visited=marks
        maximum=max(maximum,chain);heads+=head;middles+=middle;tails+=tail
        assert opened==1 and at==end and callbacks==visited.bit_count() and yielded==removed.bit_count()==min(limit,eligible.bit_count())
        assert not (removed&~eligible) and not (visited&~before) and removed&visited==removed
        remains=(1<<(n+1))-1 if refill else before&~removed
        added=(n+1-(before&~removed).bit_count()) if refill else 0
        actual=[int(v.split()[1]) for v in native[ix*4:ix*4+4]]
        assert all(v.startswith('1 ') for v in native[ix*4:ix*4+4]) and actual==[removed,visited,remains,added] and ans==(1,remains)
        assert rust_added==added and rust_removed.bit_count()==removed.bit_count() and rust_remain.bit_count()==remains.bit_count()
        if limit>=eligible.bit_count():assert rust_removed==removed==eligible and rust_retain==before&~removed
        if limit==0:assert rust_visited==visited==0
        if limit>eligible.bit_count():assert rust_visited==visited==before
        seen+=callbacks
        ds=range(calls+1) if n<=8 and ix%5==0 else sorted({0,max(0,at-1),at,max(0,calls-1),calls})
        observations=run(out/'audit',data=tape([(*c,2,d) for d in ds])).splitlines()
        for d,line in zip(ds,observations,strict=True):
            m,outcome,count,releases=parse(line)
            if d==calls:assert line==normal
            else:
                assert outcome==(0,0) and count==d+1 and sorted(releases)==sorted(e for e in events if e[0]<d),(c,d,releases[:7])
                if m[0]:assert m[1]==m[2]==at and m[9:]==marks[9:]
            assert len({e[0] for e in releases})==len(releases)
            print(*c,2,d,line,sep='\t',file=raw);total+=1
            if n<=8 and ix%31==0 and d in (0,at,calls):
                ref=json.loads(run(bins/'nativeC','reference',source,'filter_owner',*map(str,(*c,2)),
                                   '--deny-allocation',str(d),'--fuel','3000000'))
                assert ref==dict(status='ok' if outcome[0] else 'err',result=outcome[1] if outcome[0] else None)
                refs.append(dict(case=c,deny=d,outcome=ref))
assert maximum>=3 and min(heads,middles,tails)>0,(maximum,heads,middles,tails)
negative={
 'held-item':('has a live read span or reference','proc wrong in p:HashSetProbe<owner> s?:HashSetFilter<owner> k?:owner ok s k err p\n  locals r:ref<HashSetProbe<owner>> item:ref<owner>\n  ref.local r p\n  call set_filter_item<owner> r item else absent\n  call set_filter_take<owner> p s k -> done fail\ndone:\n  drop item\n  drop r\n  return ok\nfail:\n  drop item\nabsent:\n  drop r\n  return err\nend\n'),
 'private-position':('private to its module','proc wrong in p:ref<HashSetProbe<owner>> n?:word ok = n err =\n  locals i:ref<word>\n  ref.field i p slot\n  ref.word n i\n  drop i\n  return ok\nend\n'),
 'unsettled-probe':('no implicit disposer','resource Pending payload:owner\nproc wrong in p:HashSetProbe<Pending> ok - err -\n  drop p\n  return ok\nend\n')}
refusals={}
for name,(reason,text) in negative.items():
    f=out/(name+'.vive');f.write_text('import std.owned_hash_set (HashSetProbe, HashSetFilter, set_filter_item, set_filter_take)\n'+text)
    p=sp.run([bins/'vive','check',f],capture_output=True,text=True)
    assert p.returncode==1 and reason in p.stderr,(name,p.stderr)
    (out/(name+'.stderr')).write_text(p.stderr);refusals[name]=p.stderr.strip()
(out/'references.json').write_text(json.dumps(refs)+'\n')
result=dict(source=run('git','-C',core,'rev-parse','HEAD').strip(),issuer=run('git','-C',issuer,'rev-parse','HEAD').strip(),
            tools={n:dict(path=str(bins/n),device=(bins/n).stat().st_dev,inode=(bins/n).stat().st_ino) for n in ('vive','nativeC')},
            checked=checked.strip(),rust=version,stock_cases=len(cases),native_normal=len(native),histories=total,reference=len(refs),
            original_resident_callbacks=seen,max_chain=maximum,head_removals=heads,interior_removals=middles,tail_removals=tails,typed_refusals=refusals,symbols=symbols)
(out/'qualification.json').write_text(json.dumps(result,indent=2)+'\n');print(result)
