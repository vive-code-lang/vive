"""Compare nested views and the retained original against Rust range slicing and split_at_checked."""
import json
import os
from itertools import product
from io import BytesIO
from pathlib import Path
import struct
import subprocess as sp
import sys

HERE=Path(__file__).resolve().parent
CORE=HERE.parents[1]
sys.path.insert(0, str(CORE.parent))
from core.tests.integration.reference_cases import Call, check_calls

issuer,out=map(Path,sys.argv[1:])
out.mkdir()
def run(args):
    result=sp.run(args,capture_output=True,text=True)
    if result.returncode:raise RuntimeError((list(map(str,args)),result.returncode,result.stderr[-1700:]))
    return result.stdout
maximum=2**64-1
contents=['','A','é','猫','🙂','aé猫🙂z','🙂🙂éA猫','01234567言abcdef',
          'a'*15+'🙂','a'*31+'éz','\u007f\u0080\u07ff\u0800\ud7ff\ue000\U0010ffff']
data=[s.encode() for s in contents]+[b'\xff',b'\xed\xa0\x80',b'\xf0\x90']
queries=0
with (out/'cases.bin').open('wb') as f:
    for raw in data:
        n=len(raw)
        ends=sorted({0,1,2,3,n//2,max(0,n-1),n,n+1,maximum})
        for lo,hi,mid,index in product(ends,ends,ends,(0,1,n//2,n,maximum)):
            f.write(bytes([n])+raw+struct.pack('<QQQQ',lo,hi,mid,index));queries+=1
rustc=os.environ['RUSTC']
version=run([rustc,'--version']).strip()
assert version.startswith('rustc 1.88.0 ')
run([rustc,'--edition=2021','-O',HERE/'stock.rs','-o',out/'stock'])
stock=run([out/'stock',out/'cases.bin',out/'oracle.bin']).strip()
(out/'rust-report.txt').write_text(stock+'\n')
cases=BytesIO((out/'cases.bin').read_bytes())
oracle=BytesIO((out/'oracle.bin').read_bytes())
selected=set()
calls = []
with (out/'reference.tsv').open('w') as reference:
    while length:=cases.read(1):
        raw=cases.read(length[0])
        lo,hi,mid,index=struct.unpack('<QQQQ',cases.read(32))
        valid,digest=struct.unpack('<BQ',oracle.read(9))
        n=len(raw)
        probes={(0,n,0,n),(0,n,n,maximum),(0,n,1,0),(0,0,0,0),
                (1,n,0,1),(0,n//2,2,0),(n,n,0,n),(maximum,0,0,0)}
        key=(raw,lo,hi,mid,index)
        if (lo,hi,mid,index) in probes and key not in selected:
            print(lo,hi,mid,index,valid,digest,*raw,file=reference)
            selected.add(key)
            args = ("hex:" + raw.hex(), lo, hi, mid, index)
            attempts = int(valid and n != 0)
            for deny in (-1, 0):
                ok = valid and (deny < 0 or not attempts)
                calls.append(Call("views", args, digest if ok else None, fuel=250_000,
                                  deny=deny, attempts=attempts))
source=HERE/'client.vive';bins=issuer/'.lake/build/bin'
checked=run([bins/'vive','check',source])
(out/'checked.stdout').write_text(checked)
(out/'unit.c').write_text(run([bins/'nativeC','export',source,'views','vive_views']))
run([os.environ.get('CC','clang-18'),'-O2','-std=c11','-fsanitize=address,undefined','-fno-sanitize-recover=all',
     '-I',issuer/'runtime','-I',out,HERE/'native.c','-o',out/'native'])
native=run([out/'native',out/'cases.bin',out/'oracle.bin']).strip()
(out/'native-report.txt').write_text(native+'\n')
observed = check_calls(source, calls, issuer)
reference = f"{len(observed)} reference outcomes for anchored subranges and splits"
bad=out/'retarget.vive'
bad.write_text("""import std.utf8_view (Utf8Str, utf8_as_str, utf8_str_len)
import std.utf8 (Utf8String)
pub proc bad(a:ref<Utf8String>, b:ref<Utf8String>, size?:word) ok = size err =
  locals view:Utf8Str@a
  call utf8_as_str a view else refused
  call utf8_str_len b view size else release
  drop view
  return ok
release:
  drop view
refused:
  return err
end
""")
diagnostics={}
for name,args in [('check',[bins/'vive','check',bad]),('export',[bins/'nativeC','export',bad,'bad','bad'])]:
    p=sp.run(args,capture_output=True,text=True)
    assert p.returncode==1 and 'scoped record belongs to a different view' in p.stderr,(name,p.stderr)
    diagnostics[name]=p.stderr
q=dict(source=run(['git','-C',CORE,'rev-parse','HEAD']).strip(),issuer=run(['git','-C',issuer,'rev-parse','HEAD']).strip(),
       rust=version,queries=queries,stock=stock,native=native,reference=reference,checked=checked.strip(),refusals=diagnostics)
(out/'qualification.json').write_text(json.dumps(q,indent=2)+'\n');print(q)
