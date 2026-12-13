"""Compare the checked validator and owned-string clients with Rust 1.88."""
import json,os,random,subprocess as sp,sys
from pathlib import Path
HERE=Path(__file__).resolve().parent;CORE=HERE.parents[1]
sys.path.insert(0, str(CORE.parent))
from core.tests.integration.reference_cases import Call, check_calls

issuer,out=map(Path,sys.argv[1:]);out.mkdir()
def run(args):
    p=sp.run(args,capture_output=True,text=True)
    if p.returncode:raise RuntimeError((list(map(str,args)),p.returncode,p.stdout[-800:],p.stderr[-1800:]))
    return p.stdout
def corpus(path):
    groups={}
    with path.open('wb') as f:
        def put(group,data,owned=False):
            assert len(data)<=63
            f.write(bytes((len(data),int(owned)))+data)
            groups[group]=groups.get(group,0)+1
        put('empty',b'',True)
        for x in range(256):put('single',bytes([x]),True)
        for x in range(256):
            for y in range(256):put('pair',bytes((x,y)))
        for value in range(0x110000):
            if 0xd800<=value<=0xdfff:continue
            put('scalar',chr(value).encode())
        edges=[0,0x7f,0x80,0x8f,0x90,0x9f,0xa0,0xbf,0xc0,0xff]
        for lead in range(0xe0,0xf5):
            for second in range(256):
                for third in edges:
                    word=bytes((lead,second,third))
                    put('third',word)
                    if lead>=0xf0:
                        for fourth in edges:put('fourth',word+bytes([fourth]))
        mixed=['a','ñ','星','🙂','\u007f','\u0080','\ud7ff','\ue000','\U0010ffff']
        for offset in (0,1,7,8,15,16,31):
            prefix=b'x'*offset
            for s in mixed:
                data=s.encode();put('boundary-owner',prefix+data+b'z',True)
                for retained in range(1,len(data)):
                    put('truncated-owner',prefix+data[:retained],True)
                    put('invalid-owner',prefix+data[:retained]+b'\xff',True)
        # Substitute every octet at every position in complete and split
        # eight-byte regions, with restricted UTF-8 leads on both sides.
        for text in ('AéB🙂星çCDE', 'ࠀ퟿𐀀', '􏿿éΩA', 'abcdefgh🙂', 'é'*8):
            sample=text.encode()
            for i in range(len(sample)):
                for byte in range(256):
                    put('window', sample[:i]+bytes([byte])+sample[i+1:])
        rng=random.Random(48715)
        for i in range(2200):
            data=bytes(rng.randrange(256) for _ in range(rng.randrange(32)))
            put('random',data,i%19==0)
    return groups
groups=corpus(out/'corpus.bin')
rustc=os.environ.get('RUSTC','rustc')
version=run([rustc,'--version']).strip();assert version.startswith('rustc 1.88.0 ')
run([rustc,'--edition=2021','-O',HERE/'stock.rs','-o',out/'stock'])
stock=run([out/'stock',out/'corpus.bin',out/'oracle.bin',out/'reference-cases.tsv']).strip()
source=HERE/'client.vive';bins=issuer/'.lake/build/bin'
(out/'rust-report.txt').write_text(stock+'\n')
checked=run([bins/'vive','check',source]);(out/'checked.stdout').write_text(checked)
cc=os.environ.get('CC','clang-18')
flags=['-O2','-std=c11','-fsanitize=address,undefined','-fno-sanitize-recover=all','-I',issuer/'runtime']
for name in ('scan','owned'):
    unit=run([bins/'nativeC','export',source,name,'vive_'+name])
    path=out/(name+'.c');path.write_text(unit)
    if name=='owned':
        wrapper=out/'owned-audit.c'
        wrapper.write_text('#include "owner_trace.h"\n#include "owned.c"\nvoid audit_begin(int deny) { trace_begin(deny); }\nunsigned audit_end(void) { assert(count==0); return attempts; }\n')
        path=wrapper
    run([cc,*flags,'-I',CORE/'bench/owned-vector','-c',path,'-o',out/(name+'.o')])
run([cc,*flags,HERE/'native.c',out/'scan.o',out/'owned.o','-o',out/'native'])
native=run([out/'native',out/'corpus.bin',out/'oracle.bin']).strip()
(out/'native-report.txt').write_text(native+'\n')
calls = []
rows = (out / "reference-cases.tsv").read_text().splitlines()
for line in rows:
    code, mask, *octets = map(int, line.split())
    raw = bytes(octets)
    n = len(raw)
    arg = "hex:" + raw.hex()
    calls.append(Call("scan", (arg,), code))
    valid = code % 8 == 0
    attempts = int(valid and n != 0)
    dst = b"\xa5" * (n + 2)
    for index in dict.fromkeys((0, n // 2, n, n + 1)):
        result = 4 * n + (2 if n == 0 else 0) + ((mask >> index) & 1)
        for deny in (-1, 0):
            ok = valid and (deny < 0 or not attempts)
            after = b"\xa5" + raw + b"\xa5" if ok else dst
            calls.append(Call("owned", (arg, "hex:" + dst.hex(), index, 1), result if ok else None,
                              after=after, attempts=attempts, deny=deny))
observed = check_calls(source, calls, issuer)
reference = f"{len(rows)} Rust validation outcomes and {len(observed) - len(rows)} owned Reference outcomes"
bad=out/'forge.vive'
bad.write_text("""import std.byte_vector (ByteVector)
import std.utf8 (Utf8String)
pub proc bad in value:ByteVector text?:Utf8String ok text err value
  pack text value
  return ok
end
""")
reject={}
for name,args in [('check',[bins/'vive','check',bad]),('export',[bins/'nativeC','export',bad,'bad','vive_bad'])]:
    result=sp.run(args,text=True,capture_output=True)
    assert result.returncode==1 and 'private' in result.stderr.lower(),(name,result.stderr)
    reject[name]=result.stderr
q=dict(source=run(['git','-C',CORE,'rev-parse','HEAD']).strip(),issuer=run(['git','-C',issuer,'rev-parse','HEAD']).strip(),
       rust=version,groups=groups,rust_report=stock,native_report=native,reference=reference,checked=checked.strip(),refusals=reject)
(out/'qualification.json').write_text(json.dumps(q,indent=2)+'\n');print(q)
