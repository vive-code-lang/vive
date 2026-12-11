#!/usr/bin/env python3
"""Differential native/Wasm numeric-domain fixtures; no application parity claim."""
import ctypes
import json
import os
from pathlib import Path
import random
import resource
import signal
import subprocess
import sys

ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'experiments'))
from compiler import build_program, compile_source


def quotient(a,b):return (abs(a)//abs(b))*(-1 if (a<0)!=(b<0) else 1)


def main():
    subprocess.run([sys.executable,'-m','unittest','discover','-s','tests','-p','test_numeric_domains.py'],cwd=ROOT,check=True)
    out=ROOT/'experiments/out/domain-verification';out.mkdir(parents=True,exist_ok=True)
    source='''domain Small=-7..7;
domain Wide=-100..100;
pub fn add(a:Small,b:Small)->Small{return a+b;}
pub fn sub(a:Small,b:Small)->Small{return a-b;}
pub fn mul(a:Small,b:Small)->Small{return a*b;}
pub fn div(a:Small,b:Small)->Small{return a/b;}
pub fn rem(a:Small,b:Small)->Small{return a%b;}
pub fn negate(n:Small)->Small{return -n;}
pub fn intermediate(n:Small)->Small{return (n+7)-7;}
pub fn narrow(n:Wide)->Small{return Small(n);}
pub fn lazy(n:Small)->bool{return false && n/0==0;}
pub fn boundary(n:Small)->bool{return n<100;}
'''
    operations=out/'operations.vive';operations.write_text(source)
    cases=[]
    for name,op in [('add',lambda a,b:a+b),('sub',lambda a,b:a-b),('mul',lambda a,b:a*b),('div',quotient),('rem',lambda a,b:a-quotient(a,b)*b)]:
        for a in range(-7,8):
            for b in range(-7,8):
                valid=not(name in ('div','rem') and b==0)
                expected=op(a,b) if valid else None
                cases.append(dict(function=name,arguments=[a,b],expected=expected,trap=not valid or not -7<=expected<=7))
    for n in range(-7,8):
        cases.extend([dict(function='negate',arguments=[n],expected=-n,trap=False),
                      dict(function='intermediate',arguments=[n],expected=n,trap=n>0),
                      dict(function='lazy',arguments=[n],expected=False,trap=False),
                      dict(function='boundary',arguments=[n],expected=True,trap=False)])
    for n in [-101,-100,-8,-7,0,7,8,100,101]:cases.append(dict(function='narrow',arguments=[n],expected=n,trap=not -7<=n<=7))
    rng=random.Random(918);inputs=[0,1,2,10,97,10000]+[rng.randrange(0,10001) for _ in range(40)]
    kernels=[dict(function='kernel',arguments=[n],expected=n*(n-1)*(2*n-1)//6,trap=False) for n in inputs]
    kernels += [dict(function='kernel',arguments=[n],expected=None,trap=True) for n in [-1,10001]]
    channels=[dict(function='kernel',arguments=[n],expected=min(n+1,255),trap=False) for n in range(256)]
    channels += [dict(function='kernel',arguments=[n],expected=None,trap=True) for n in [-1,256]]
    values=[-(1<<63),-(1<<63)+1,-1,0,1,(1<<63)-2,(1<<63)-1]
    counters=[dict(function='merge',arguments=[a,b],expected=((a+b+(1<<63))%(1<<64))-(1<<63),trap=False) for a in values for b in values]
    fixtures=[('operations',operations,cases),('kernel',ROOT/'examples/domains/kernel.vive',kernels),('channel',ROOT/'examples/domains/channel.vive',channels),('counter',ROOT/'examples/domains/counter.vive',counters)]
    programs = {name: compile_source(path.read_text()) for name, path, _ in fixtures}
    artifacts=[];native_checks=0;native_traps=0;wasm_checks=0
    for profile in ['dev','size','speed']:
        for name,path,rows in fixtures:
            program = programs[name]
            manifest = program.manifest
            types={f['name']:f['result'] for f in manifest['functions']}
            native = build_program(program, 'native', profile, out/f'{name}-{profile}.so')
            library=ctypes.CDLL(str(Path(native['artifact']).resolve()))
            for function in manifest['functions']:
                if function['public']:continue
                try:getattr(library,'bl_fn_'+function['name'])
                except AttributeError:pass
                else:raise AssertionError('Private native export leaked: '+function['name'])
            trapped=set()
            for row in rows:
                fn=getattr(library,'bl_fn_'+row['function']);fn.argtypes=[ctypes.c_longlong]*len(row['arguments']);fn.restype=ctypes.c_bool if types[row['function']]=='bool' else ctypes.c_longlong
                if row['trap']:
                    # Wasm checks every invalid case; native samples both signs and function boundaries.
                    group=(row['function'],1 if any(a<0 for a in row['arguments']) else 0)
                    if group in trapped:continue
                    trapped.add(group)
                    pid=os.fork()
                    if pid==0:
                        resource.setrlimit(resource.RLIMIT_CORE,(0,0));fn(*row['arguments']);os._exit(21)
                    _,status=os.waitpid(pid,0)
                    assert os.WIFSIGNALED(status) and os.WTERMSIG(status) in (signal.SIGILL,signal.SIGTRAP),(name,profile,row,status)
                    native_traps+=1
                else:
                    actual=fn(*row['arguments']);assert actual==row['expected'],(name,profile,row,actual);native_checks+=1
            wasm = build_program(program, 'wasm', profile, out/f'{name}-{profile}.wasm')
            data=out/f'{name}-{profile}.json'
            js='''const fs=require('fs');(async()=>{const {instance}=await WebAssembly.instantiate(fs.readFileSync(process.argv[1]));const rows=JSON.parse(fs.readFileSync(process.argv[2]));for(const r of rows){let trapped=false,actual;try{actual=instance.exports['bl_fn_'+r.function](...r.arguments.map(x=>BigInt(x)))}catch(e){if(!(e instanceof WebAssembly.RuntimeError))throw e;trapped=true}if(trapped!==r.trap)throw Error('wrong trap '+JSON.stringify(r));if(!trapped&&String(actual)!==String(typeof r.expected==='boolean'?Number(r.expected):r.expected))throw Error('wrong result '+JSON.stringify(r)+' '+actual)}const roots=Object.keys(instance.exports).filter(k=>typeof instance.exports[k]==='function').sort();if(JSON.stringify(roots)!==JSON.stringify(JSON.parse(process.argv[3]).sort()))throw Error('private export leak '+roots)})().catch(e=>{console.error(e);process.exit(1)});'''
            # JSON numbers lose signed-64 boundaries; encode all integer payloads as decimal strings.
            serialized=[dict(r,arguments=[str(a) for a in r['arguments']],expected=str(r['expected']) if type(r['expected']) is int else r['expected']) for r in rows]
            data.write_text(json.dumps(serialized))
            executed=subprocess.run(['node','-e',js,str(wasm['artifact']),str(data),json.dumps(['bl_fn_'+f['name'] for f in manifest['functions'] if f['public']])],capture_output=True,text=True,timeout=30)
            assert executed.returncode==0,(name,profile,executed.stderr[:2000])
            wasm_checks+=len(rows)
            artifacts.append(dict(fixture=name,profile=profile,native_bytes=native['bytes'],wasm_bytes=wasm['bytes'],interface_fingerprint=manifest['interface_fingerprint'],source_path=str(path.relative_to(ROOT))))
    git_base=subprocess.check_output(['git','rev-parse','HEAD'],cwd=ROOT,text=True).strip()
    report=dict(git_base=git_base,scope='Numeric-domain frontend milestone: Linux shared libraries and bare Wasm; no automatic narrow storage, full compiler or database parity claim',native_valid_checks=native_checks,native_sampled_traps=native_traps,wasm_all_case_checks=wasm_checks,profiles=['dev','size','speed'],artifacts=artifacts,semantics=['checked domain arithmetic and signed division/remainder','intermediate overflow preserved','validated incoming ABI values and explicit narrowing','short circuit','full-range explicit wrapping','private helpers excluded from default exports'])
    (ROOT/'docs/vive/results/domain-frontend.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report,indent=2));return report


if __name__=='__main__':main()
