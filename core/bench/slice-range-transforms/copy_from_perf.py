"""Build checked Vive, stock Rust and Clang++ subjects for scalar range copying."""
import json
import os
from pathlib import Path
import subprocess
import sys

here=Path(__file__).resolve().parent
issuer,out=map(Path,sys.argv[1:]);out.mkdir()
cc,cxx,rust=os.environ['CC'],os.environ.get('CXX','clang++-18'),os.environ['RUSTC']
flags=['-O3','-march=x86-64-v3']
def run(argv):
    p=subprocess.run(argv,text=True,capture_output=True)
    if p.returncode: raise RuntimeError((list(map(str,argv)),p.returncode,p.stderr[-1800:],p.stdout[-600:]))
    return p.stdout
def write(name,value):
    (out/(name+'.json')).write_text(json.dumps(value,indent=2)+'\n')

kinds=['word','f32','f64']
cases={name+'-'+size:[i,n,start,count] for i,name in enumerate(kinds)
       for size,n,start,count in [('empty',0,0,0),('short',16,2,12),('whole',65536,0,65536),('inside',65536,16384,32768)]}
def image(kind,n,first,count):
    mask=(1<<64)-1
    width=(1<<32)-1 if kind==1 else mask
    raw=[((0x9e3779b97f4a7c15*(i+17))^0x7ff80000651209af)&width for i in range(n+count+2)]
    raw[first:first+count]=raw[n+1:n+1+count]
    digest=17
    for x in raw: digest=(digest*131+x)&mask
    return digest
expected={str(i):image(*args) for i,args in enumerate(cases.values())}
objects=[]
invocations={}
lib=os.path.relpath(here.parents[1]/'std/slice_range_transfer.vive',out)
template=(here.parent/'slice-join/bulk/case.vive.in').read_text()
measured='''private foreign trusted nounwind proc tick c copy_clock_start in i:word ok = err =
private foreign trusted nounwind proc tock c copy_clock_stop in i:word ok = err =
private proc measured in dst:buffer<@T@> val first:word val stop:word src:slice<@T@> ok = err =
  call tick first ?
  call @LIBRARY@ dst first stop src -> copied refused
copied:
  call tock first ?
  return ok
refused:
  call tock first ?
  return err
end
'''
for kind in kinds:
    name='vector_copy_from_'+('words' if kind=='word' else kind)
    convert={'word':'set item bits','f32':'fp.from_bits item bits else discard','f64':'fp.from_bits item bits'}[kind]
    source=('import '+lib+'\n'+template+'\n'+measured.replace('@LIBRARY@',name)+'\n'+
            (here/'copy_from.vive.in').read_text().replace('@COPY@','measured'))
    source=source.replace('@T@',kind).replace('@FROM_BITS@',convert).replace('@TO_BITS@','set bits item' if kind=='word' else 'fp.bits bits item')
    vive=out/(kind+'.vive');vive.write_text(source)
    checked=run([issuer/'.lake/build/bin/vive','check',vive]).strip()
    unit=out/(kind+'.c')
    unit.write_text(run([issuer/'.lake/build/bin/nativeC','export',vive,'copy_case','vive_copy_'+kind,'--trust-foreign-module',vive]))
    obj=out/(kind+'.o');run([cc,*flags,'-std=c11','-I',issuer/'runtime','-c',unit,'-o',obj])
    objects.append(obj);invocations[kind]=dict(entry=name,checked=checked,unit=str(unit))
(out/'padding.S').write_text('.text\n.balign 64\n.fill 521,1,0x90\n.section .note.GNU-stack,"",@progbits\n')
run([cc,'-c',out/'padding.S','-o',out/'padding.o'])
subjects,bindings,controls={},{},{}
for role in ('vive','rust','cpp'):
    path=out/role;path.mkdir()
    driver=path/'driver.o'
    run([cc,*flags,*(['-DVIVE_COPY'] if role=='vive' else []),'-std=c11','-c',here/'copy_cost.c','-o',driver])
    if role=='vive': body=objects
    elif role=='rust':
        archive=path/'body.a'
        run([rust,'--edition=2021','-C','opt-level=3','-C','target-cpu=x86-64-v3','-C','panic=abort','--crate-type','staticlib',here/'copy_cost.rs','-o',archive])
        body=[archive]
    else:
        obj=path/'body.o';run([cxx,*flags,'-std=c++20','-c',here/'copy_cost.cpp','-o',obj]);body=[obj]
    addresses=set()
    symbol='vive_copy_word' if role=='vive' else 'stock_copy_worker'
    for layout in ('clock-first','clock-padded'):
        exe=path/layout;link=[cxx,*flags,*([out/'padding.o'] if layout=='clock-padded' else []),driver,*body,'-lm','-ldl','-pthread','-o',exe]
        run(link);key=role+'/'+layout;subjects[key]=str(exe)
        sym=next(l for l in run(['nm','-n',exe]).splitlines() if l.endswith(' T '+symbol))
        addresses.add(sym);bindings[key]=dict(link=list(map(str,link)),symbol=sym)
        for i,(label,args) in enumerate(cases.items()):
            result,ns=map(int,run([exe,*map(str,args),'1']).split())
            assert result==expected[str(i)] and ns>0,(key,label,result)
            controls[key+'/'+label]=[result,ns]
    assert len(addresses)==2
cfg=dict(candidate='vive',baselines=['cpp','rust'],layouts=['clock-first','clock-padded'],labels=list(cases),
    case_sizes=[args[1] for args in cases.values()],case_args=list(cases.values()),seed=41631,min_pilot_service_ns=30000000,
    stage='copy-from-clock',samples='copy-from-samples',region='Replace the equal-length initialized interval using the complete disjoint source slice. Setup and full destination/source readback are outside the clock.')
for name,v in [('clock-config',cfg),('subjects',subjects),('bindings',bindings),('digests',expected),('controls',controls)]:write(name,v)
write('profile',dict(source=run(['git','-C',here,'rev-parse','HEAD']).strip(),issuer=run(['git','-C',issuer,'rev-parse','HEAD']).strip(),
                     rust=run([rust,'--version']).strip(),cc=run([cc,'--version']).splitlines()[0],entries=invocations))
print(len(controls),'complete scalar copy controls')
