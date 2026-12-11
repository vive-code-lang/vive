"""Replay checked octet conversion and borrowing against Rust str and slice."""
from pathlib import Path
from itertools import product
import json
import os
import subprocess
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2]))
from core.bench.host_oracle import check_history
from core.tests.integration.reference_cases import Call

MAX=(1<<64)-1

def run(args,data=None):
    result=subprocess.run(list(map(str,args)),input=data,text=True,capture_output=True)
    if result.returncode:
        raise RuntimeError(f"{args}\n{result.stderr[-1800:]}\n{result.stdout[-500:]}")
    return result.stdout

def cases():
    rows=set()
    inputs=[b'', bytes.fromhex('0123456789abcdef'), bytes(range(256)), b'01234567',
            bytes.fromhex('00254769c3a9cea9'), 'aé中🙂z'.encode(), '🙂🙂'.encode(),
            b'\0x\0',b'\x80',b'\xc0\x80',b'\xed\xa0\x80',b'\xf4\x90\x80\x80',b'\xf0\x9f\x92']
    for mode,raw in product((0,1),inputs):
        n=len(raw)
        edges=set(range(n+2)) if n<32 else {0,1,7,8,127,255,256,257}
        edges.add(MAX)
        for lo,hi in product(edges,repeat=2):
            for cap in {0,1,n+1,max(0,min(n,hi)-min(n,lo))}:
                rows.add((mode,lo,hi,cap,0,raw))
        if n:
            for lo,hi in [(0,n),(1,n),(n,n),(0,n+1),(MAX,MAX)]:
                rows.add((mode,lo,hi,n,1,raw))
    rows.update((2,v,0,0,0,b'') for v in [*range(258),2**32,MAX])
    return sorted(rows)

def grade(issuer,out,real_string=False):
    out.mkdir(); src=HERE/('real_string.vive' if real_string else 'text.vive'); bins=issuer/'.lake/build/bin'
    checked=run([bins/'vive','check',src]).strip()
    version=run([os.environ['RUSTC'],'--version']).strip()
    assert version.startswith('rustc 1.88.0 ')
    run([os.environ['RUSTC'],'--edition=2021','-O',HERE/'oracle.rs','-o',out/'stock'])
    rows=cases()
    tape=''.join(f'{mode} {lo} {hi} {cap} {deny} {raw.hex() or "-"}\n' for mode,lo,hi,cap,deny,raw in rows)
    (out/'cases.txt').write_text(tape)
    gold=run([out/'stock'],tape).splitlines()
    assert len(rows)==len(gold)
    (out/'rust.txt').write_text('\n'.join(gold)+'\n')
    c_files=[]
    for entry,symbol in [('project','vive_octet_text'),('project_raw','vive_octet_raw'),('convert','vive_octet_convert')]:
        unit=out/(entry+'.c');unit.write_text(run([bins/'nativeC','export',src,entry,symbol]));c_files.append(unit)
    observed={}
    for label,flags in [('release',['-O3']),('observed',['-O3','-DOBSERVE_SLICES']),
                        ('fatal',['-O2','-DOBSERVE_SLICES','-fsanitize=address,undefined','-fno-sanitize-recover=all'])]:
        exe=out/label
        run([os.environ['CC'],*flags,*(['-DOCTET_STRING_CAPACITY'] if real_string else []),'-std=c11','-I',issuer/'runtime','-I',HERE,'-include',HERE/'observer.h',
             *c_files,HERE/'caller.c','-o',exe])
        got=run([exe],tape).splitlines()
        assert len(got)==len(gold)
        (out/(label+'.tsv')).write_text('\n'.join(got)+'\n')
        frames=[]
        for i,(actual,expected) in enumerate(zip(got,gold,strict=True)):
            fields=actual.split();assert ' '.join(fields[:3])==expected,(label,i,rows[i],fields,expected)
            frames.append(tuple(map(int,fields[3:])))
        if label!='release':
            if observed:assert frames==observed['frames']
            observed['frames']=frames
    refs = []
    for i,(row,expected,details) in enumerate(zip(rows,gold,observed['frames'],strict=True)):
        mode,lo,hi,cap,deny,raw=row
        if mode!=2 and i%67 and not deny and not (raw==bytes.fromhex('0123456789abcdef') and lo==0 and hi==len(raw) and cap>=hi):
            continue
        ok,value,output=expected.split();payload=bytes.fromhex(output)[1:-1]
        entry = ("project", "project_raw", "convert")[mode]
        args = (lo,) if mode == 2 else ("hex:" + raw.hex(), lo, hi, "hex:" + "a5" * cap)
        call = Call(entry, args, int(value) if ok == "1" else None, after=None if mode == 2 else payload,
                    fuel=3_000_000, deny=0 if deny else -1, attempts=details[0])
        refs.append(((mode, lo, hi, cap, deny, ok, value, details[0], len(raw), *raw, *payload), call))
    count = check_history(issuer, src, out, refs)
    reference = f"{count} complete octet frames"
    denied={}
    for name,needle in [(('empty-string-owner.vive' if real_string else 'empty-owner.vive'),'live'),('word-is-not-u8.vive','u8')]:
        target=HERE/name;denied[name]={}
        for route,argv in [('check',[bins/'vive','check',target]),('reference',[bins/'nativeC','reference',target,'wrong']),
                           ('export',[bins/'nativeC','export',target,'wrong','vive_forbidden_octet'])]:
            result=subprocess.run(argv,text=True,capture_output=True); diagnostic=(result.stderr or result.stdout).strip()
            assert result.returncode==1 and needle in diagnostic,(route,name,diagnostic)
            denied[name][route]=diagnostic
    stats=observed['frames']
    q=dict(source=run(['git','-C',HERE,'rev-parse','HEAD']).strip(),issuer=run(['git','-C',issuer,'rev-parse','HEAD']).strip(),
           checked=checked,rust=version,rows=len(rows),by_entry={k:sum(x[0]==k for x in rows) for k in range(3)},denials=sum(x[4] for x in rows),
           reference=reference,observed_slices=sum(x[1] for x in stats),observed_empty_slices=sum(x[2] for x in stats),
           observed_releases=sum(x[3] for x in stats),nonpalindromic_octets='0123456789abcdef',refusals=denied)
    (out/'qualification.json').write_text(json.dumps(q,indent=2)+'\n');print(json.dumps(q))

if __name__=='__main__': grade(Path(sys.argv[1]).resolve(),Path(sys.argv[2]).resolve(),'--real-string' in sys.argv[3:])
