"""Compare the checked operation, Reference machine and release/fatal native scalar bit patterns."""
from itertools import product
from pathlib import Path
import json
import os
import subprocess
import sys

here=Path(__file__).resolve().parent
sys.path.insert(0, str(here.parents[2]))
from core.bench.host_oracle import check_history, packed_words, scalar_copy

issuer,out=map(Path,sys.argv[1:]);out.mkdir()
def run(argv,data=None):
    p=subprocess.run(argv,input=data,text=True,capture_output=True)
    if p.returncode: raise RuntimeError((list(map(str,argv)),p.returncode,p.stdout[-220:],p.stderr[-1400:]))
    return p.stdout
def tape(rows):
    return "".join(" ".join(map(str,row))+"\n" for row in rows)
maximum=(1<<64)-1
bins=issuer/".lake/build/bin"
salts={"word":[0,maximum,1<<63,0x5432109876543210],
       "f32":[0x7f800001,0xffc01234,0x80000000,0x00000001,0x7f800000,0xff800000],
       "f64":[0x7ff0000000000001,0xfff8123456789abc,1<<63,1,0x7ff0000000000000,0xfff0000000000000]}
summary={}
for kind,patterns in salts.items():
    directory=out/kind;directory.mkdir()
    src=directory/"probe.vive"
    source=(here/"case.vive.in").read_text().replace("@T@",kind)
    from_bits={"word":"set item bits","f32":"fp.from_bits item bits else discard","f64":"fp.from_bits item bits"}
    src.write_text(source.replace("@FROM_BITS@",from_bits[kind])
                         .replace("@TO_BITS@","set bits item" if kind=="word" else "fp.bits bits item"))
    checked=run([bins/"vive","check",src]).strip()
    (directory/"unit.c").write_text(run([bins/"nativeC","export",src,"extend_case","vive_extend_case"]))
    for name,flags in (("release",["-O3"]),("sanitized",["-O2","-fsanitize=address,undefined","-fno-sanitize-recover=all"])):
        run([os.environ["CC"],*flags,"-std=c11","-I",issuer/"runtime",here/"native.c",directory/"unit.c","-o",directory/name])
    cases,expected,refs=[],[],[]
    accepted=0
    for n in (0,1,4,8,16):
        points=sorted({0,1,n//2,n,n+1,maximum})
        original=[patterns[i%len(patterns)] for i in range(n)]
        for cap,first,stop in product(sorted({n,n+1,2*n}),points,points):
            valid=first<=stop<=n and n+stop-first<=cap
            items=original+original[first:stop] if valid else original
            result=(len(items)<<1)|int(valid)
            accepted+=valid
            cases.append((n,cap,first,stop,*original)); expected.append((result,*items))
            if n in (0,4,8) and first in (0,n//2,n,maximum) and stop in (0,n,n+1):
                image = packed_words(items).ljust(8 * cap, b"\xff")
                refs.append(scalar_copy("extend_case", (n, cap, first, stop), result, packed_words(original), image))
    normal=run([directory/"release"],tape(cases))
    assert normal==tape(expected) and run([directory/"sanitized"],tape(cases))==normal
    (directory/"native.tsv").write_text(normal)
    count = check_history(issuer, src, directory, refs)
    reference = f"{count} exact scalar extensions and refusals"
    summary[kind]=dict(cases=len(cases),accepted=accepted,refused=len(cases)-accepted,reference=reference,checked=checked)
    print(kind,summary[kind],flush=True)
for name,body,reason in (
    ("owner","pub proc bad(v:buffer<owner>) ok = err =\n  buffer.extend_within v 0 0 ?\n  return ok","does not permit copying"),
    ("record","record Pair left:word right:word\npub proc bad(v:buffer<Pair>) ok = err =\n  buffer.extend_within v 0 0 ?\n  return ok","does not permit copying"),
    ("loan","pub proc bad(v:buffer<word>) ok = err =\n  locals view:ref<buffer<word>>\n  ref.local view v\n  buffer.extend_within v 0 0 else failed\n  drop view\n  return ok\nfailed:\n  drop view\n  return err","live read span or reference")):
    path=out/(name+".vive");path.write_text(body+"\nend\n")
    for tool,argv in (("check",[bins/"vive","check",path]),("export",[bins/"nativeC","export",path,"bad","invalid"])):
        proc=subprocess.run(argv,capture_output=True,text=True)
        assert proc.returncode!=0 and reason in proc.stderr,(name,tool,proc.stderr)
        summary[name+"/"+tool]=proc.stderr.strip()
summary["issuer"]=run(["git","-C",issuer,"rev-parse","HEAD"]).strip()
examples=here.parents[1]/"spec/examples"
example=examples/"storage-scalar-extend.vive"
run([bins/"vive","check-exe",example])
result=json.loads(run([bins/"vive","run",example]))
assert result["status"]=="ok" and result["result"]==323,result
rejection=subprocess.run([bins/"vive","check",examples/"storage-extend-owner.vive"],capture_output=True,text=True)
assert rejection.returncode==1 and "does not permit copying" in rejection.stderr,rejection.stderr
summary["spec_examples"]={"append_and_refuse":result,"owner":rejection.stderr.strip()}
(out/"qualification.json").write_text(json.dumps(summary,indent=2)+"\n")
