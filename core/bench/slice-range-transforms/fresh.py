"""Build fresh word-copy clock subjects from the original outlined instruction profiles."""
import json
from pathlib import Path
import re
import subprocess as sp
import sys
from model import model

before_cost, after_cost, before_core, after_core, out = map(Path, sys.argv[1:])
here = Path(__file__).resolve().parent
out.mkdir()
cc, cxx = '/usr/bin/clang-18', '/usr/bin/clang++-18'
flags = ['-O3','-march=x86-64-v3']
hooks = 'void xatu_copy_clock_start(void);\nvoid xatu_copy_clock_stop(void);\n'

def run(*argv):
    result = sp.run(argv,text=True,capture_output=True)
    if result.returncode:
        raise RuntimeError((list(map(str,argv)),result.returncode,result.stderr[-1600:]))
    return result.stdout

def operation(file):
    row, = (s.split() for s in run('nm','-S','--defined-only',file).splitlines()
            if s.split()[-1:]==['xatu_copy'])
    address,size = (int(x,16) for x in row[:2])
    section = re.search(r'\[\s*\d+\]\s+\.text\s+\S+\s+([0-9a-fA-F]+)\s+([0-9a-fA-F]+)',
                        run('readelf','-W','-S',file))
    base,offset = (int(x,16) for x in section.groups())
    with file.open('rb') as f:
        f.seek(offset+address-base)
        return address,f.read(size)

driver = out/'clock.o'
run(cc,*flags,'-std=c11','-c',here/'fresh-clock.c','-o',driver)
bindings,controls,subjects = [],[],{}
for role in ('scalar','checked','clang'):
    d=out/role
    d.mkdir()
    if role=='clang':
        original=before_cost/'word/clang.o'
        code=(here/'cost.cpp').read_text()
        site='else ok = xatu_copy(left, a, b, c);'
        assert code.count(site)==1
        code='extern "C" {\n'+hooks+'}\n'+code.replace(site,
            'else { xatu_copy_clock_start(); ok = xatu_copy(left, a, b, c); xatu_copy_clock_stop(); }')
        compiler,options,source=cxx,['-std=c++20','-stdlib=libstdc++'],d/'timed.cpp'
    else:
        cost,core=(before_cost,before_core) if role=='scalar' else (after_cost,after_core)
        original=cost/'word/vive.o'
        code=(cost/'word/outlined.c').read_text()
        site=r'(L\d+: )if \((xatu_copy\([^\n;]*\))\) goto (L\d+); goto (L\d+);'
        code,count=re.subn(site,r'\1xatu_copy_clock_start(); int timed_ok=\2; xatu_copy_clock_stop(); if (timed_ok) goto \3; goto \4;',code)
        assert count==1
        code=hooks+code
        compiler,options,source=cc,['-std=c11','-I',core/'runtime'],d/'timed.c'
    source.write_text(code)
    obj=d/'timed.o'
    run(compiler,*flags,*options,'-c',source,'-o',obj)
    _,original_body=operation(original)
    _,timed_body=operation(obj)
    assert original_body==timed_body,(role,original)
    for layout,objects in [('clock-first',[driver,obj]),('kernel-first',[obj,driver])]:
        exe=d/layout
        run(compiler,*objects,'-pthread','-ldl','-lm','-o',exe)
        address,body=operation(exe)
        subjects[role+'/'+layout]=str(exe.resolve())
        bindings.append(dict(role=role,layout=layout,original=str(original),original_size=len(original_body),
                             address=address,address_mod64=address%64,linked_bytes=len(body)))
        for n in (17,4096,65536):
            for mode in (0,1):
                first=n//4 if mode else 0
                dest=0 if mode else n//4
                value=model((n,0,first,first+n//2,dest,0,2,0),'word',-1)[0][1]
                for repeat in (1,3):
                    result,elapsed=map(int,run(exe,str(n),str(mode),str(repeat)).split())
                    assert result==value*repeat%2**64 and elapsed>0
                    controls.append((role,layout,n,mode,repeat,result))
for name,data in [('subjects',subjects),('bindings',bindings),('controls',controls)]:
    (out/(name+'.json')).write_text(json.dumps(data,indent=2)+'\n')
print(len(subjects),'linked subjects,',len(controls),'fresh digest controls')
