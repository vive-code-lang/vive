"""Compare owning UTF-8 conversions, backing identity, and text edits against Rust 1.88."""
from collections import Counter
from itertools import product
from pathlib import Path
import json
import os
import random
import subprocess
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2]))
from core.bench.host_oracle import check_history
from core.tests.integration.reference_cases import Call

MAX=2**64-1

def run(argv, inputs=None):
    job=subprocess.run(argv,text=True,input=inputs,capture_output=True)
    if job.returncode:
        raise RuntimeError((list(map(str,argv)),job.returncode,job.stdout[-400:],job.stderr[-1800:]))
    return job.stdout

def histories():
    raw={b'',b'abc',b'\x80hi',b'\x00'}
    raw.update(bytes([i]) for i in range(256))
    for n in (1,2,7,8,9,15,16,17,31,32,33,63,64,65,127,128,129):
        for suffix in (b'',b'\x80',b'\xe2',b'\xe2\x82',b'\xf0\x90\x80', 'π🙂'.encode()):
            raw.add(b'A'*n+suffix)
    for lead,second in product((0xc0,0xc1,0xc2,0xdf,0xe0,0xe1,0xed,0xee,0xef,0xf0,0xf1,0xf4,0xf5,0xff),
                               (0x7f,0x80,0x8f,0x90,0x9f,0xa0,0xbf,0xc0)):
        prefix=bytes((lead,second))
        for end in (b'',b'\x80',b'\x80\x80',b'\x7f',b'\x80\x7f'):
            raw.add(prefix+end)
    # Exercise all lane positions both aligned and crossing a word boundary.
    # C0 and C1 have the two-byte prefix bits but encode overlong scalars.
    for leads in product((0xc0,0xc1,0xc2),repeat=4):
        lanes=b''.join(bytes((lead,0x80+i)) for i,lead in enumerate(leads))
        for offset in (0,1,7,8):
            raw.add(b'A'*offset+lanes)
    for slot in range(4):
        lanes=bytearray(b'\xc3\xb1'*4)
        for tail in (0x7f,0x80,0xbf,0xc0):
            lanes[2*slot+1]=tail
            for offset in range(8):
                raw.add(b'A'*offset+bytes(lanes))
    rng=random.Random(0x534c)
    scalars=['a','\x00','é','π','中','🙂','\u07ff','\u0800','\ud7ff','\ue000','\U0010ffff']
    for _ in range(240):
        text=''.join(rng.choice(scalars) for _ in range(rng.randrange(1,23))).encode()
        raw.add(text)
        at=rng.randrange(len(text));raw.add(text[:at]+bytes([rng.randrange(256)])+text[at+1:])
    normal=[]
    for i,src in enumerate(sorted(raw)):
        try: src.decode(); valid=True
        except UnicodeDecodeError: valid=False
        cases=[(0,0)]
        if valid:
            cases += [(2,0),(3,0)]
            cuts=sorted({0,1,len(src)//2,len(src),len(src)+1,MAX,*range(max(0,len(src)-4),len(src))})
            cases += [(1,cut) for cut in cuts]
        for prepared in (0,1):
            normal.extend((prepared,mode,cut,MAX,src) for mode,cut in cases)
    return normal

def wire(cases):
    return ''.join(f'{p} {m} {c} {deny} {src.hex() or "-"}\n' for p,m,c,deny,src in cases)

def qualify(issuer,out):
    out.mkdir()
    bins=issuer/'.lake/build/bin'
    source=HERE/'history.vive'
    checked=run([bins/'vive','check',source]).strip()
    rust=os.environ['RUSTC'];cc=os.environ['CC']
    version=run([rust,'--version']).strip()
    assert version.startswith('rustc 1.88.0 ')
    run([rust,'--edition=2021','-O',HERE/'stock.rs','-o',out/'stock'])
    prefix='private proc checkpoint in val phase:word ok = err =\n  return ok\nend'
    native=[]
    for name,observe,flags in [('release',False,['-O3']),('observed',True,['-O3']),('fatal',True,['-O2','-fsanitize=address,undefined','-fno-sanitize-recover=all'])]:
        stage=out/name;stage.mkdir()
        target=source;extra=[]
        if observe:
            target=stage/'history.vive'
            relative=os.path.relpath(HERE/'../../std/utf8_view.vive',stage)
            target.write_text(source.read_text().replace('../../std/utf8_view.vive',relative).replace(prefix,'private foreign trusted nounwind proc checkpoint c text_checkpoint in phase:word ok = err ='))
            extra=['--trust-foreign-module',target]
        (stage/'unit.c').write_text(run([bins/'nativeC','export',target,'string_history','vive_text_history',*extra]))
        exe=stage/'run'
        run([cc,*flags,*(['-DOBSERVE_TEXT'] if observe else []),'-std=c11','-I',issuer/'runtime','-I',stage,HERE/'native.c','-o',exe])
        native.append(exe)
    normal=histories()
    baseline=run([out/'stock'],wire(normal)).splitlines()
    denied=[]
    for i,(case,line) in enumerate(zip(normal,baseline,strict=True)):
        if i%23==0 or (i%7==0 and len(case[-1]) in (0,1,7,8,9)):
            denied.extend((*case[:3],at,case[-1]) for at in range(int(line.split()[1])))
    cases=normal+denied
    tape=wire(cases);(out/'cases.txt').write_text(tape)
    gold=run([out/'stock'],tape)
    (out/'rust.txt').write_text(gold)
    expected=gold.splitlines()
    for exe in native:
        result=run([exe],tape);(exe.parent/'frames.txt').write_text(result)
        for index,(a,b) in enumerate(zip(expected,result.splitlines(),strict=True)):
            assert a==b,(exe.parent.name,index,cases[index],a[:250],b[:250])
    tags=Counter();growth=0;reached=0
    refs = []
    for i,(case,line) in enumerate(zip(cases,expected,strict=True)):
        p,m,cut,deny,src=case
        fields=line.split();ok,attempts=map(int,fields[:2])
        frame=bytes.fromhex(fields[2]) if ok else b''
        if ok:
            reached+=1;tags[int.from_bytes(frame[:8],'little')]+=1
            growth+=int.from_bytes(frame[56:64],'little')
        if i%149==0 or (i>=len(normal) and i%37==0):
            size = len(src) + 64
            args = ("hex:" + src.hex(), "hex:" + "a5" * size, p, m, cut)
            call = Call("string_history", args, frame[0] if ok else None, after=frame.ljust(size, b"\xa5"),
                        fuel=3_000_000, deny=-1 if deny == MAX else deny, attempts=attempts)
            refs.append(((p, m, cut, deny, ok, attempts, len(src), *src, *frame), call))
    count = check_history(issuer, source, out, refs)
    reference = f"{count} complete owned text frames"
    bad=HERE/'borrowed.vive';rejections={}
    for name,argv in [('check',[bins/'vive','check',bad]),('reference',[bins/'nativeC','reference',bad,'still_borrowed']),
                      ('export',[bins/'nativeC','export',bad,'still_borrowed','bad'])]:
        result=subprocess.run(argv,capture_output=True,text=True)
        assert result.returncode==1 and 'live read span or reference' in result.stderr,(name,result.stderr)
        rejections[name]=result.stderr.strip()
    q=dict(source=run(['git','-C',HERE,'rev-parse','HEAD']).strip(),issuer=run(['git','-C',issuer,'rev-parse','HEAD']).strip(),
           checked=checked,rust=version,ordinary=len(normal),denials=len(denied),reached_transfer=reached,
           setup_refusals=len(cases)-reached,growth_refusals=growth,unchanged_backings=reached,outcome_tags=dict(tags),
           reference=reference,rejections=rejections)
    (out/'qualification.json').write_text(json.dumps(q,indent=2)+'\n')
    print(q)

if __name__=='__main__':
    qualify(*map(Path,sys.argv[1:]))
