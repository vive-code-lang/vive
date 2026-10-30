"""Replay the original validator and nested-range Rust corpora using a borrowed input and no allocator."""
import json
import os
from pathlib import Path
import subprocess as sp
import sys

here=Path(__file__).resolve().parent
core=here.parents[1]
issuer,scan_history,range_history,out=map(Path,sys.argv[1:])
out.mkdir()
def run(args):
    proc=sp.run(args,text=True,capture_output=True)
    if proc.returncode:
        raise RuntimeError((list(map(str,args)),proc.returncode,proc.stdout[-950:],proc.stderr[-1500:]))
    return proc.stdout
rustc=os.environ['RUSTC']
version=run([rustc,'--version']).strip()
assert version.startswith('rustc 1.88.0 ')
scans=scan_history/'corpus.bin';ranges=range_history/'cases.bin'
stock={}
for src,exe,data,old,extra in [(core/'bench/utf8/stock.rs','validation',scans,scan_history,[out/'scan.tsv']),
                              (core/'bench/utf8-view/stock.rs','views',ranges,range_history,[])]:
    run([rustc,'--edition=2021','-O',src,'-o',out/exe])
    oracle=out/(exe+'.oracle')
    stock[exe]=run([out/exe,data,oracle,*extra]).strip()
    assert oracle.read_bytes()==(old/'oracle.bin').read_bytes()
bins=issuer/'.lake/build/bin'
source=here/'client.vive'
checked=run([bins/'vive','check',source]).strip()
native=out/'native'
cc=os.environ.get('CC','clang-18')
specs={
    'scan':('const uint8_t *p,size_t n,uint64_t *out','p,n,out'),
    'views':('const uint8_t *p,size_t n,uint64_t lo,uint64_t hi,uint64_t mid,uint64_t i,uint64_t *out','p,n,lo,hi,mid,i,out'),
}
for name,(decl,args) in specs.items():
    unit=run([bins/'nativeC','export',source,'borrowed_'+name,'vive_borrowed_'+name])
    (out/(name+'.c')).write_text('#include "owner_trace.h"\n'+unit+f"""
bool audit_{name}({decl}) {{
    trace_begin(0);
    bool ok=vive_borrowed_{name}({args});
    assert(attempts==0 && count==0);
    return ok;
}}
""")
profiles={}
for name,flags in [('release',['-O3']),('sanitized',['-O2','-fsanitize=address,undefined','-fno-sanitize-recover=all'])]:
    run([cc,*flags,'-std=c11','-I',issuer/'runtime','-I',core/'bench/owned-vector',
         here/'native.c',out/'scan.c',out/'views.c','-o',out/name])
    profiles[name]=run([out/name,scans,out/'validation.oracle',ranges,out/'views.oracle']).strip()
assert profiles['release']==profiles['sanitized']
reference=run(['lean','--run',here/'Reference.lean',source,out/'scan.tsv',range_history/'reference.tsv']).strip()
refusals={}
module='import '+os.path.relpath(core/'std/utf8_borrow.vive',out)+'\n'
fixtures={
 'retarget':('different view',"""proc bad in a:bytes b:bytes result?:word ok = result err =
  locals v:BorrowedStr@a valid:word error:word
  call utf8_from_bytes a v valid error else invalid
  call utf8_borrow_len b v result else release
  drop v
  return ok
release:
  drop v
  return err
invalid:
  return err
end"""),
 'projected_open':('a scoped position requires its original byte view',"""proc bad in a:bytes at:word count:word result?:word ok = result err =
  locals v:BorrowedStr@a valid:word error:word
  call utf8_from_bytes a[at,count] v valid error else invalid
  call utf8_borrow_len a v result else release
  drop v
  return ok
release:
  drop v
invalid:
  return err
end"""),
 'projected_read':('a scoped position requires its original byte view',"""proc bad in a:bytes at:word count:word result?:word ok = result err =
  locals v:BorrowedStr@a valid:word error:word zero:word
  call utf8_from_bytes a v valid error else invalid
  set zero 0
  call utf8_borrow_byte a[at,count] v zero result else release
  drop v
  return ok
release:
  drop v
invalid:
  return err
end"""),
 'forge':('private',"""proc bad in a:bytes result?:BorrowedStr@a ok = result err =
  locals first:word stop:word
  set first 0
  set stop 1
  pack result first stop
  return ok
end""")}
for name,(reason,body) in fixtures.items():
    bad=out/(name+'.vive')
    bad.write_text(module+body+'\n')
    for mode,args in [('check',[bins/'vive','check',bad]),('export',[bins/'nativeC','export',bad,'bad','vive_bad'])]:
        proc=sp.run(args,text=True,capture_output=True)
        assert proc.returncode==1 and reason in proc.stderr.lower(),(name,mode,proc.stderr)
        refusals[name+'/'+mode]=proc.stderr.strip()
proc=sp.run([bins/'nativeC','export',core/'std/utf8_borrow.vive','utf8_from_bytes','vive_raw'],text=True,capture_output=True)
assert proc.returncode==1 and 'value entry needs a non-generic procedure' in proc.stderr,proc.stderr
refusals['scoped_host']=proc.stderr.strip()
programs={}
for name in ('vive','nativeC'):
    exe=bins/name
    notes=run(['readelf','-n',exe]).splitlines()
    build_id=next((line.split('Build ID:',1)[1].strip() for line in notes if 'Build ID:' in line),None)
    programs[name]=dict(path=str(exe),build_id=build_id,bytes=exe.stat().st_size)
q=dict(source=run(['git','-C',core,'rev-parse','HEAD']).strip(),issuer_checkout=run(['git','-C',issuer,'rev-parse','HEAD']).strip(),issuer_programs=programs,
       rust=version,checked=checked,stock=stock,native=profiles,reference=reference,refusals=refusals)
(out/'qualification.json').write_text(json.dumps(q,indent=2)+'\n')
print(q)
