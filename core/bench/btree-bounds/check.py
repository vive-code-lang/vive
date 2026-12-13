"""Check borrowed endpoints against sorted bindings, including original payload ownership."""
import argparse
from bisect import bisect_left, bisect_right
import itertools
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE=Path(__file__).resolve().parent
CORE=HERE.parents[1]
NATIVE=CORE/'.lake/build/bin/nativeC'
MASK=2**64-1

sys.path.insert(0, str(CORE.parent))
from core.tests.integration.reference_cases import Call, check_calls


def keys(n, prune):
    original=[i*3 if i+1<n else MASK for i in range(n)]
    if not prune:return original
    kept=[key for i,key in enumerate(original) if i%3!=1]
    return sorted(kept+[3*i+1 for i in range(1,n,6)])


def expected(entry,n,mode,prune,query,flags,deny):
    data=keys(n,prune if entry=='bounded_read' else 0)
    reverse,strict=bool(flags>>1),bool(flags&1)
    at=(bisect_right if reverse!=strict else bisect_left)(data,query)-int(reverse)
    if not 0<=at<len(data):return 7*33 if entry=='bounded_read' else 17
    key=data[at]
    if entry=='set_read':return (key+1)&MASK
    neighbor=at+(-1 if reverse else 1)
    h=7
    def fold(h,key):return (((h*33+key)*33+key)*33+(key^90))&MASK
    h=fold(h,data[neighbor]) if 0<=neighbor<len(data) else h*33
    return fold(h,key)


def build(tmp,entry,sanitize,trace):
    unit=tmp/'unit.c'
    unit.write_bytes(subprocess.check_output([NATIVE,'export',HERE/'bounds.vive',entry,'vive_bound']))
    flags=['-fsanitize=address,undefined','-fno-sanitize-recover=all','-fno-omit-frame-pointer'] if sanitize else []
    if entry in ('build_only','set_build_only'):flags.append('-DBUILD_ONLY')
    if entry=='set_read':flags.append('-DSET')
    if trace:flags.append('-DTRACE')
    exe=tmp/(entry+('-trace' if trace else ''))
    subprocess.run([os.getenv('CC','cc'),'-std=c11','-O2',*flags,'-I',tmp,'-I',CORE/'runtime',
                    HERE/'host.c','-o',exe],check=True)
    return exe


def run(exe,cases):
    lines=''.join(' '.join(map(str,case))+'\n' for case in cases)
    return [s.split() for s in subprocess.check_output([exe],input=lines,text=True).splitlines()]


def cases(entry):
    for n in (0,1,4,9,10,17,49,64,129,257):
        probes=set(range(3*n+3)) if n<=17 else {3*i+j for i in (0,1,n//4,n//2,n-2,n) for j in (0,1,2)}
        for mode,prune,q,flags in itertools.product((0,1),(0,1) if entry=='bounded_read' else (0,),
                                                    sorted(probes|{MASK-2,MASK-1,MASK}), (0,1,2,3,6,7)):
            yield n,mode,prune,q,flags,-1


def rejected(tmp):
    imp="std.btree (BTreeMap, btree_bound)\nimport std.key_value (KeyValue)"
    cases={
        'origin':('proc bad in tree:ref<BTreeMap<word,word>> q:ref<word> f:word p?:ref<KeyValue<word,word>>@q ok = p err =\n'
                  '  call btree_bound<word,word> tree q f f p ?\n  return ok\nend','must derive from'),
        'mutate':('proc bad in tree:BTreeMap<word,word> q:word f:word g:word ok - err =\n'
                  '  locals map:ref<BTreeMap<word,word>> k:ref<word> p:ref<KeyValue<word,word>>\n'
                  '  ref.local map tree\n  ref.local k q\n  call btree_bound<word,word> map k f g p else empty\n'
                  '  drop k\n  drop map\n  drop tree\n  drop p\n  return ok\nempty:\n  drop map\n  drop k\n  return err\nend',
                  'live read span or reference')}
    for name,(body,diagnostic) in cases.items():
        file=tmp/(name+'.vive');file.write_text('import '+imp+'\n'+body+'\n')
        checked=subprocess.run([CORE/'.lake/build/bin/vive','check',file],capture_output=True,text=True)
        assert checked.returncode and diagnostic in checked.stderr+checked.stdout,(name,checked)


def main(sanitize):
    with tempfile.TemporaryDirectory() as d:
        tmp=Path(d);counts={}
        calls = []
        for entry in ('bounded_read','set_read'):
            exe=build(tmp,entry,sanitize,False);inputs=list(cases(entry))
            for i,(case,row) in enumerate(zip(inputs,run(exe,inputs),strict=True)):
                value=expected(entry,*case)
                assert row==['1',str(value)],(entry,case,row,value)
                if i%277==0 and case[0]<=64:
                    args=case[:5] if entry=='bounded_read' else (case[0],case[1],case[3],case[4])
                    calls.append(Call(entry, args, value))
            counts[entry]=len(inputs)
        check_calls(HERE / "bounds.vive", calls, CORE)
        constructor=build(tmp,'build_only',sanitize,True)
        queried=build(tmp,'bounded_read',sanitize,True)
        traces=0
        for n,mode,prune in itertools.product((0,4,10,31),(0,1),(0,1)):
            base=(n,mode,prune,3*n//2,1)
            first,=run(constructor,[(*base,-1)])
            args=[(*base,deny) for deny in range(-1,int(first[2])+1)]
            for case,a,b in zip(args,run(constructor,args),run(queried,args),strict=True):
                assert a[0]==b[0] and a[2:]==b[2:],(case,a,b)
                assert int(b[1])==(expected('bounded_read',*case) if int(b[0]) else 0),(case,b)
                if case[-1]==-1:
                    payloads=[int(e.split(',')[2]) for e in b[3:]]
                    inserted=keys(n,0)+([3*i+1 for i in range(1,n,6)] if prune else [])
                    assert sorted(payloads)==sorted(inserted),(case,payloads,inserted)
                traces+=1
        rejected(tmp)
        print(f"{counts['bounded_read']} two-result map and {counts['set_read']} set endpoints, {len(calls)} Reference checks, "
              f"{traces} identical construction/query allocation and drop traces, two rejected loans")


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--sanitize',action='store_true')
    main(p.parse_args().sanitize)
