"""Compare Rust range filling with exact native backing, payload and release histories."""
from itertools import product
from pathlib import Path
import json
import os
import re
import subprocess as sp
import sys
from model import maximum, model

HERE=Path(__file__).resolve().parent
CORE=HERE.parents[1]
ISSUER,OUT=map(Path,sys.argv[1:]); OUT.mkdir()
bins=ISSUER/'.lake/build/bin'
def run(argv,data=None):
    result=sp.run(argv,input=data,text=True,capture_output=True)
    if result.returncode:raise RuntimeError((list(map(str,argv)),result.returncode,result.stderr[-1600:]))
    return result.stdout
def tape(rows):
    return ''.join(' '.join(map(str,row))+'\n' for row in rows)
def pairs(text):
    return [tuple(map(int,s.split(','))) for s in text.split()]
def observe(unit,source,root,names):
    worker = CORE / 'bench/slice-match/query-only/Worker.lean'
    symbols = run(['lake','-d',ISSUER,'env','lean','--run',worker,source,root,*names])
    for symbol in symbols.splitlines():
        body,=re.findall(r'^(?:static inline )?(?:bool|int) '+symbol+r'\([^\n]*\) \{\n.*?^\}',unit,re.M|re.S)
        marked=body.replace(') {\n',') {\n  audit_begin(a0);\n',1)
        for status in ('true','false'):
            marked=marked.replace('return '+status+';', 'audit_end(a0); return '+status+';')
        unit=unit.replace(body,marked)
    return unit

rustc=os.environ.get('RUSTC','rustc');version=run([rustc,'--version']).strip()
assert version.startswith('rustc 1.88.0 ')
run([rustc,'--edition=2021','-O',HERE/'stock.rs','-o',OUT/'stock'])
qual=dict(rust=version,roots={})
for word in (True,False):
    name='words' if word else 'owners'
    root='fill_words' if word else 'filled'
    d=OUT/name;d.mkdir()
    source=HERE/(name+'.vive')
    (d/'checked.stdout').write_text(run([bins/'vive','check',source]))
    unit=run([bins/'nativeC','export',source,root,'vive_fill'])
    cases=set()
    for n in (0,1,4,7):
        offsets={0,1,n//2,n,n+1,maximum}
        for lo,hi in product(offsets,repeat=2):
            if word:cases.update((n,lo,hi,value,0) for value in (0,19,maximum))
            else:cases.update((n,lo,hi,mode,halt) for mode,halt in product(range(3),{0,1,n//2,n,maximum}))
    cases=sorted(cases)
    gold=run([OUT/'stock'],tape(((0,*c[:4]) if word else (1,*c)) for c in cases)).splitlines()
    (d/'rust.tsv').write_text('\n'.join(gold)+'\n')
    for c,line in zip(cases,gold,strict=True):
        ok,h,attempts,events,items,edge,made,calls,clones,visits=model(c,word,-1)
        if word:assert int(line)==h,(c,line,h)
        else:
            head,survivors,releases,called=line.split('|')
            assert tuple(map(int,head.split()))==(h,edge,made,attempts,calls,clones),(c,head,(h,edge,made,attempts,calls,clones))
            assert pairs(survivors)==items and pairs(releases)==events and list(map(int,called.split()))==visits,(c,line,events)
    trials=[(*c,-1) for c in cases]
    for c in cases:
        n,lo,hi,mode,halt=c
        if lo in (0,1) and hi in (n,n//2) and halt in (maximum,0):
            trials.extend((*c,i) for i in range(model(c,word,-1)[2]))
    native={}
    for arm,body in [('pristine',unit),('audit',observe(unit,source,root,['slice_fill_words'] if word else ['generated','cloned']))]:
        sub=d/arm;sub.mkdir();(sub/'unit.c').write_text(body)
        flags=(['-DWORDS'] if word else [])+(['-DAUDIT'] if arm=='audit' else [])
        run([os.environ.get('CC','clang-18'),'-std=c11','-O2','-fsanitize=address,undefined',
             '-fno-sanitize-recover=all',*flags,'-I',ISSUER/'runtime','-I',sub,HERE/'host.c','-o',sub/'native'])
        raw=run([sub/'native'],tape(trials));(sub/'observed.tsv').write_text(raw)
        native[arm]=raw.splitlines()
    assert native['audit'][::2]==native['pristine']
    refs=[];alloc_refusals=partial=released=0
    for i,(trial,line,detail) in enumerate(zip(trials,native['pristine'],native['audit'][1::2],strict=True)):
        c,denied=trial[:-1],trial[-1]
        ok,h,attempts,events,items,edge,*_=model(c,word,denied)
        fields=line.split(maxsplit=3)
        assert tuple(map(int,fields[:3]))==(ok,h,attempts),(name,trial,line,h,attempts)
        actual=[tuple(map(int,s.split(','))) for s in fields[3].split()] if len(fields)>3 else []
        assert actual==[(id,16,t) for id,t in events],(name,trial,actual,events)
        opened,values=detail.split('|')
        assert (int(opened),pairs(values))==(2 if ok else 0,items),(name,trial,detail,items)
        alloc_refusals+=denied>=0;partial+=edge==17;released+=len(events)
        if i%79==0:
            args=[bins/'nativeC','reference',source,root,*map(str,c[:4] if word else c),'--fuel','300000']
            if denied>=0:args+=['--deny-allocation',str(denied)]
            ref=json.loads(run(args));assert ref==dict(status='ok' if ok else 'err',result=h if ok else None)
            refs.append([trial,ref])
    (d/'reference.json').write_text(json.dumps(refs)+'\n')
    qual['roots'][name]=dict(rust_cases=len(cases),native_histories=len(trials),injected_refusals=alloc_refusals,
                             partial=partial,releases=released,reference=len(refs))
# A visit cannot be dropped, forged, or consumed with a loan to its seed outstanding.
negatives={
    'drop-visit':('disposer',"""pub proc bad(visit:SliceFillVisit<word>) ok - err -
  drop visit
  return ok
end"""),
    'private-seed':('private',"""pub proc bad(edit:ref<SliceFillClone<word>>, found?:ref<word>@edit) ok = found err =
  ref.field found edit seed
  return ok
end"""),
    'borrowed-seed':('live read span or reference',"""pub proc bad(visit:SliceFillCloneVisit<word>, old:word, edit?:SliceFillClone<word>) ok edit err visit old
  locals anchor:ref<SliceFillCloneVisit<word>> seed:ref<word>
  ref.local anchor visit
  call slice_fill_seed<word> anchor seed else end_anchor
  drop anchor
  call slice_fill_clone_put<word> visit old edit else held
  drop seed
  return ok
held:
  drop seed
  return err
end_anchor:
  drop anchor
  return err
end"""),
}
refusals={}
for label,(expected,body) in negatives.items():
    src=OUT/(label+'.vive')
    src.write_text('import std.slice_fill (SliceFillClone, SliceFillCloneVisit, SliceFillVisit, '
                   'slice_fill_clone_put, slice_fill_seed)\n'+body+'\n')
    for action,args in [('check',[bins/'vive','check',src]),('export',[bins/'nativeC','export',src,'bad','bad'])]:
        result=sp.run(args,text=True,capture_output=True)
        assert result.returncode==1 and expected in result.stderr.lower(),(action,label,result.stderr)
        refusals[label+'-'+action]=result.stderr
(OUT/'refusals.json').write_text(json.dumps(refusals,indent=2)+'\n')
qual['malformed']=list(negatives)
qual.update(source=run(['git','-C',CORE,'rev-parse','HEAD']).strip(),issuer=run(['git','-C',ISSUER,'rev-parse','HEAD']).strip())
(OUT/'qualification.json').write_text(json.dumps(qual,indent=2)+'\n');print(qual)
