"""Compare every Unicode scalar in both directions and all mixed-range iteration streams with Rust."""
from itertools import product
import json
import os
from pathlib import Path
import subprocess as sp
import sys

here=Path(__file__).resolve().parent
core=here.parents[1]
sys.path.insert(0, str(core.parent))
from core.tests.integration.reference_cases import Call, check_calls

issuer,out=map(Path,sys.argv[1:])
out.mkdir()
def run(args):
    proc=sp.run(args,capture_output=True,text=True)
    if proc.returncode:
        raise RuntimeError((list(map(str,args)),proc.returncode,proc.stdout[-450:],proc.stderr[-1600:]))
    return proc.stdout

scalar_cases=0
with (out/'inputs.bin').open('wb') as file:
    def case(data,lo,hi,style,family):
        file.write(bytes((len(data),lo,hi,style,family))+data)
    for cp in range(0x110000):
        if 0xd800 <= cp <= 0xdfff:
            continue
        raw=chr(cp).encode()
        for style in (0,1):
            case(raw,0,len(raw),style,0)
            scalar_cases+=1
    strings=['','a','é','猫','🙂','aé猫🙂Z','🙂🙂éA猫','x'*7+'🙂猫','x'*15+'é猫',
             'x'*31+'🙂','\u007f\u0080\u07ff\u0800\ud7ff\ue000\U0010ffff']
    for raw in [s.encode() for s in strings]+[b'\xff',b'\xc3',b'\xe0\x9f\x80',b'\xed\xa0\x80',b'\xf4\x90\x80\x80']:
        ends=list(range(len(raw)+2))+[255]
        for lo,hi,style,family in product(ends,ends,range(4),range(3)):
            case(raw,lo,hi,style,family)
rustc=os.environ['RUSTC']
version=run([rustc,'--version']).strip()
assert version.startswith('rustc 1.88.0 ')
run([rustc,'--edition=2021','-O',here/'stock.rs','-o',out/'stock'])
stock=run([out/'stock',out/'inputs.bin',out/'oracle.bin']).strip()
samples=0
calls = []
with (out/'inputs.bin').open('rb') as inputs,(out/'oracle.bin').open('rb') as oracle,(out/'reference.tsv').open('w') as refs:
    i=0
    while header:=inputs.read(5):
        n,lo,hi,style,family=header;raw=inputs.read(n)
        state,count=oracle.read(2)
        items=oracle.read(16*count)
        if i<4 or (i<scalar_cases and i%112193==0) or (i>=scalar_cases and (i-scalar_cases)%113==0):
            print(n,lo,hi,style,family,state,count,*raw,*items,file=refs);samples+=1
            dst = b"\xa5" * (16 * n + 1)
            args = ("hex:" + raw.hex(), "hex:" + dst.hex(), lo, hi, style, family)
            attempts = int(state != 0 and n != 0)
            for deny in (-1, 0):
                ok = state == 2 and (deny < 0 or not attempts)
                after = items + dst[len(items):] if ok else dst
                calls.append(Call("iterate", args, count if ok else None, after=after,
                                  fuel=500_000, deny=deny, attempts=attempts))
        i+=1
    assert not oracle.read(1)
bins=issuer/'.lake/build/bin'
source=here/'client.vive'
checked=run([bins/'vive','check',source]).strip()
(out/'unit.c').write_text(run([bins/'nativeC','export',source,'iterate','vive_iterate']))
cc=os.environ.get('CC','clang-18')
profiles={}
for name,flags in [('release',['-O3']),('sanitized',['-O2','-fsanitize=address,undefined','-fno-sanitize-recover=all'])]:
    run([cc,*flags,'-std=c11','-I',issuer/'runtime','-I',out,here/'native.c','-o',out/name])
    profiles[name]=run([out/name,out/'inputs.bin',out/'oracle.bin']).strip()
assert profiles['release']==profiles['sanitized']
observed = check_calls(source, calls, issuer)
reference = f"{len(observed)} reference iterator outcomes with exact byte streams"
q=dict(source=run(['git','-C',core,'rev-parse','HEAD']).strip(),issuer=run(['git','-C',issuer,'rev-parse','HEAD']).strip(),
       rust=version,checked=checked,scalar_queries=scalar_cases,stock=stock,native=profiles,reference=reference,samples=samples)
(out/'qualification.json').write_text(json.dumps(q,indent=2)+'\n')
print(q)
