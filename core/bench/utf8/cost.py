"""Measure validation and successful or refused string construction against Rust and ICU."""
from pathlib import Path
import csv,json,os,subprocess as sp,sys
here=Path(__file__).resolve().parent;core=here.parents[1]
issuer,out=map(Path,sys.argv[1:]);out.mkdir()
sys.path.insert(0,str(core/'bench/owned-vector'))
from scoped_ir import read
cc,cxx='/usr/bin/clang-18','/usr/bin/clang++-18';rustc=os.environ['RUSTC']
flags=['-O3','-march=x86-64-v3'];names=['ascii','two-byte','mixed','invalid-last','truncated','invalid-first']
def run(args):
    p=sp.run(args,capture_output=True,text=True,env=os.environ|{'LD_BIND_NOW':'1'})
    if p.returncode:raise RuntimeError((list(map(str,args)),p.returncode,p.stderr[-1200:]))
    return p.stdout
def expected(n,shape,owned):
    base=(b'A',b'\xc3\xb1',b'A\xc2\xa2B\xf0\x9f\x99\x82\xe6\x98\x9f\xc3\xa9CDE')[shape if shape<=2 else 0]
    b=bytearray((base*(n//len(base)+1))[:n]);mask=2**64-1
    if n and shape==3:b[-1]=255
    if n>=2 and shape==4:b[-2:]=b'\xf0\x90'
    if n and shape==5:b[0]=255
    try:
        b.decode();scan=n<<3;valid=True
    except UnicodeDecodeError as e:
        scan=(e.start<<3)+1+(0 if e.reason=='unexpected end of data' else e.end-e.start);valid=False
    if not owned:return (33+scan)&mask
    dest=bytes([0xa5])+b if valid else bytes([0xa5])*(n+1)
    boundary=(n//2==n or (b[n//2]&192)!=128) if valid else False
    h=33+4*n+2*(not n)+boundary if valid else mask
    for byte in dest:h=(33*h+byte)&mask
    return h
run([cc,*flags,'-std=c11','-c',here/'cost-driver.c','-o',out/'main.o'])
for name in ('scan','owned'):
    unit=run([issuer/'.lake/build/bin/nativeC','export',here/'client.vive',name,'vive_'+name])
    src=out/(name+'.c');src.write_text(unit)
    run([cc,*flags,'-std=c11','-I',issuer/'runtime','-c',src,'-o',out/(name+'.o')])
run([cc,out/'main.o',out/'scan.o',out/'owned.o','-o',out/'vive'])
run([cxx,*flags,'-std=c++20','-stdlib=libstdc++',here/'cost.cpp',out/'main.o','-o',out/'icu'])
run([rustc,'--edition=2021','--crate-type=staticlib','-C','opt-level=3','-C','target-cpu=x86-64-v3','-C','panic=abort',here/'cost.rs','-o',out/'stock.a'])
run([cc,out/'main.o',out/'stock.a','-ldl','-lm','-lpthread','-o',out/'rust'])
controls=[];profiles=[];ratios=[]
for n in (0,1,7,16,4096,65536):
 for idx,name in enumerate(names):
  for pad in (0,1):
   for owned in (0,1):
    h=expected(n,idx,owned);symbol='vive_owned' if owned else 'vive_scan'
    row=dict(n=n,input=name,offset=pad,operation='copy' if owned else 'scan')
    for role in ('vive','rust','icu'):
        args=[out/role,str(n),str(idx),str(pad),str(owned)]
        assert int(run(args))==h,(role,args,h)
        controls.append([role,n,name,pad,owned,h])
        if n not in (4096,65536):continue
        path=out/f'{role}-{n}-{idx}-{pad}-{owned}.callgrind'
        actual=int(run(['valgrind','--tool=callgrind','--quiet','--collect-atstart=no','--toggle-collect='+symbol,
                        '--callgrind-out-file='+str(path),*args]))
        assert actual==h
        pid,ir,_=read(path);row[role]=ir
        profiles.append(dict(**{k:row[k] for k in ('n','input','offset','operation')},role=role,pid=pid,Ir=ir,digest=h))
    if n in (4096,65536):ratios.append(row)
with (out/'paired.tsv').open('w') as f:
    writer=csv.DictWriter(f,list(ratios[0]),delimiter='\t',lineterminator='\n');writer.writeheader();writer.writerows(ratios)
for filename,data in [('profiles',profiles),('controls',controls)]:(out/(filename+'.json')).write_text(json.dumps(data)+'\n')
q=dict(source=run(['git','-C',core,'rev-parse','HEAD']).strip(),issuer=run(['git','-C',issuer,'rev-parse','HEAD']).strip(),
       rust=run([rustc,'--version']).strip(),clang=run([cxx,'--version']).splitlines()[0],icu=run(['pkg-config','--modversion','icu-uc']).strip(),
       cells=len(ratios),profiles=len(profiles),controls=len(controls))
(out/'qualification.json').write_text(json.dumps(q,indent=2)+'\n');print(q)
