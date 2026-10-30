"""Compare copying an existing range across checked Vive, Rust clone_from_slice and Clang++."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import re

here=Path(__file__).resolve().parent
parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('issuer',type=Path)
parser.add_argument('out',type=Path)
parser.add_argument('--instructions',action='store_true')
options=parser.parse_args()
issuer,out=options.issuer,options.out
out.mkdir()
cc=os.environ['CC']
cxx=os.environ.get('CXX','clang++-18')
rust=os.environ['RUSTC']
flags=['-O3','-march=x86-64-v3']
def run(argv):
    p=subprocess.run(argv,capture_output=True,text=True)
    if p.returncode: raise RuntimeError((list(map(str,argv)),p.returncode,p.stdout[-350:],p.stderr[-1700:]))
    return p.stdout
def write(name,data): (out/(name+'.json')).write_text(json.dumps(data,indent=2)+'\n')

(out/'word_item.vive').write_text('''import storage
proc make_item in tag:word item?:word ok = item err =
  set item tag
  return ok
end
proc assign_item in old:word seed:ref<word> kind:word ok = err =
  ref.word old seed
  return ok
end
proc settle in item:word h:word ok h err h
  mul h h 33
  add h h item
  drop item
  return ok
end
''')
clocks='''private foreign trusted nounwind proc begin_time c clone_clock_start in kind:word ok = err =
private foreign trusted nounwind proc end_time c clone_clock_stop in kind:word ok = err ='''
objects=[]
for kind in ('word','held'):
    s=(here/'owners.vive').read_text()
    lib=os.path.relpath(here.parents[1]/'std/slice_clone.vive',out)
    item='word_item.vive' if kind=='word' else os.path.relpath(here.parent/'slice-fill/item.vive',out)
    s=s.replace('import ../../std/slice_clone.vive','import storage\nimport '+lib)
    s=s.replace('import ../slice-fill/item.vive','import '+item+'\n\n'+clocks)
    if kind=='word':s=s.replace('FillItem','word')
    s=s.replace('  call slice_clone_from<','  call begin_time mode else mismatch\n  call slice_clone_from<',1)
    s=s.replace('done:\n  return ok\nend','done:\n  call end_time mode -> timed timed\ntimed:\n  return ok\nend',1)
    src=out/(kind+'.vive');src.write_text(s)
    run([issuer/'.lake/build/bin/vive','check',src])
    unit=out/(kind+'.c')
    unit.write_text(run([issuer/'.lake/build/bin/nativeC','export',src,'clone_case','vive_clone_'+kind,'--trust-foreign-module',src]))
    obj=out/(kind+'.o');run([cc,*flags,'-std=c11','-I',issuer/'runtime','-c',unit,'-o',obj]);objects.append(obj)

cases={}
for mode,name,large in [(0,'word',65536),(1,'reuse',4096),(2,'replace',4096)]:
    for label,n,lo,hi in [('empty',0,0,0),('short',16,2,14),('whole',large,0,large),
                          ('inside',large,large//4,large-large//4)]:
        cases[name+'-'+label]=[n,lo,hi,mode]
def digest(n,lo,hi,mode):
    d=17
    for tag in [*(1000+i-lo if lo<=i<hi else 2000+i for i in range(n)),*(1000+i for i in range(hi-lo))]:
        d=(d*131+tag)%(2**64)
    return d
gold={str(i):digest(*args) for i,args in enumerate(cases.values())}
(out/'padding.S').write_text('.text\n.balign 64\n.fill 521,1,0x90\n.section .note.GNU-stack,"",@progbits\n')
run([cc,'-c',out/'padding.S','-o',out/'padding.o'])
subjects,bindings,controls={},{},{}
costs={}
meter_flags=['-DCLONE_INSTRUCTIONS'] if options.instructions else []
for role in ('vive','rust','cpp'):
    folder=out/role;folder.mkdir()
    run([cc,*flags,*meter_flags,*(['-DVIVE_CLONE'] if role=='vive' else []),'-std=c11','-c',here/'cost.c','-o',folder/'driver.o'])
    if role=='vive':body=objects
    elif role=='rust':
        body=[folder/'body.a']
        run([rust,'--edition=2021','-C','opt-level=3','-C','target-cpu=x86-64-v3','-C','panic=abort','--crate-type','staticlib',here/'cost.rs','-o',body[0]])
    else:
        body=[folder/'body.o'];run([cxx,*flags,'-std=c++20','-c',here/'cost.cpp','-o',body[0]])
    for layout in ('clock-first','clock-padded'):
        exe=folder/layout
        argv=[cxx,*flags,*([out/'padding.o'] if layout=='clock-padded' else []),folder/'driver.o',*body,'-lm','-ldl','-pthread','-o',exe]
        run(argv);key=role+'/'+layout
        subjects[key]=str(exe)
        bindings[key]=dict(link=list(map(str,argv)),symbols=[l for l in run(['nm','-n',exe]).splitlines() if l.endswith((' T stock_clone',' T vive_clone_word',' T vive_clone_held',' T clone_clock_start'))])
        for i,(case,args) in enumerate(cases.items()):
            result,elapsed=map(int,run([exe,*map(str,args),'1']).split())
            assert result==gold[str(i)] and elapsed>0,(key,case,result,gold[str(i)])
            controls[key+'/'+case]=[result,elapsed]
            if options.instructions and layout=='clock-first':
                trace=folder/(case+'.callgrind')
                counted=subprocess.run(['valgrind','--tool=callgrind','--instr-atstart=no',
                    '--callgrind-out-file='+str(trace),exe,*map(str,args),'1'],
                    capture_output=True,text=True,check=True)
                (folder/(case+'.stdout')).write_text(counted.stdout)
                (folder/(case+'.stderr')).write_text(counted.stderr)
                digest,elapsed=map(int,counted.stdout.split())
                assert digest==result and elapsed>0
                row=costs.setdefault(case,dict(args=args,digest=digest))
                row[role]=int(re.search(r'^totals: (\d+)',trace.read_text(),re.M)[1])
if options.instructions:
    write('instructions',costs)
config=dict(candidate='vive',baselines=['rust','cpp'],layouts=['clock-first','clock-padded'],labels=list(cases),case_sizes=[v[0] for v in cases.values()],
            case_args=list(cases.values()),seed=71902,min_pilot_service_ns=30000000,
            stage='range-clone-clock',samples='range-clone-samples',region='Clone every element of a preexisting equal-length range, including any replacements. Source/destination construction, complete return digest and destruction are outside.')
for name,data in [('subjects',subjects),('bindings',bindings),('controls',controls),('digests',gold),('clock-config',config)]:write(name,data)
write('profile',dict(source=run(['git','-C',here,'rev-parse','HEAD']).strip(),issuer=run(['git','-C',issuer,'rev-parse','HEAD']).strip(),cc=run([cc,'--version']).splitlines()[0],rust=run([rust,'--version']).strip()))
print(len(controls),'complete equal-length clone controls')
