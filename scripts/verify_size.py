#!/usr/bin/env python3
"""Independent signed-multiplication and export/metadata regression checks."""
import json
import random
import resource
import subprocess
import sys
from pathlib import Path

ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'experiments'))
from compiler import build,Diagnostic
from artifacts import inspect_elf


def main():
    out=ROOT/'experiments/out/size-validation';out.mkdir(parents=True,exist_ok=True)
    source=out/'product.vive'
    source.write_text('pub fn product(a:i64,b:i64)->i64{return a*b;} pub fn kernel(n:i64)->i64{return product(n,n);}')
    edges=[-(1<<63),-(1<<63)+1,-3037000500,-3037000499,-2,-1,0,1,2,3037000499,3037000500,(1<<63)-2,(1<<63)-1]
    pairs=[(a,b) for a in edges for b in edges];rng=random.Random(9041)
    pairs += [(rng.randrange(-10**10,10**10),rng.randrange(-10**10,10**10)) for _ in range(200)]
    valid=[(a,b) for a,b in pairs if -(1<<63)<=a*b<(1<<63)]
    overflow=[(-(1<<63),-1),((1<<63)-1,2),(-3037000500,-3037000500),(3037000500,3037000500)]
    expected=[a*b for a,b in valid];results=[]
    def no_core():resource.setrlimit(resource.RLIMIT_CORE,(0,0))
    for profile in ('dev','size','speed'):
        native=out/(profile+'.so');wasm=out/(profile+'.wasm')
        build(source,'native',profile,native);build(source,'wasm',profile,wasm)
        helper='import ctypes,sys,json;l=ctypes.CDLL(sys.argv[1]);f=l.bl_fn_product;f.argtypes=[ctypes.c_longlong,ctypes.c_longlong];f.restype=ctypes.c_longlong;print(json.dumps([f(a,b) for a,b in json.loads(sys.argv[2])]))'
        actual=json.loads(subprocess.check_output([sys.executable,'-c',helper,str(native),json.dumps(valid)],text=True,preexec_fn=no_core))
        assert actual==expected
        for pair in overflow:
            child=subprocess.run([sys.executable,'-c',helper,str(native),json.dumps([pair])],capture_output=True,preexec_fn=no_core,timeout=5)
            assert child.returncode==-4,(profile,pair,child.returncode)
        js="const fs=require('fs');WebAssembly.instantiate(fs.readFileSync(process.argv[1])).then(({instance})=>console.log(JSON.stringify(JSON.parse(process.argv[2]).map(([a,b])=>{try{return String(instance.exports.bl_fn_product(BigInt(a),BigInt(b)));}catch(e){if(e instanceof WebAssembly.RuntimeError)return 'trap';throw e;}}))));"
        # Decimal strings avoid JavaScript Number rounding i64 boundary inputs.
        wasm_input=[[str(a),str(b)] for a,b in valid+overflow]
        actual=json.loads(subprocess.check_output(['node','-e',js,str(wasm),json.dumps(wasm_input)],text=True))
        assert actual==[str(v) for v in expected]+['trap']*len(overflow)
        selected=out/(profile+'-root.so');result=build(source,'native',profile,selected,['kernel'])
        info=inspect_elf(selected)
        assert info['exports']==['bl_fn_kernel'] and not info['needed']
        assert info['relro'] and not info['executable_stack'] and not info['writable_executable_load']
        if profile=='size':
            assert len(result['backend_attempts'])==3
            assert result['bytes']==min(a['bytes'] for a in result['backend_attempts'])
        results.append(dict(profile=profile,valid_multiplications=len(valid),native_overflow_traps=len(overflow),wasm_overflow_traps=len(overflow),export_filter_passed=True))
    omitted=out/'omit.so';build(source,'native','size',omitted,['kernel'],'omit')
    assert sum(s['bytes'] for s in inspect_elf(omitted)['sections'] if s['name'].startswith('.eh_frame'))==0
    try:build(source,exports=['does_not_exist'])
    except Diagnostic as error:assert error.code=='T004'
    else:raise AssertionError('Invalid export accepted')
    git_base=subprocess.check_output(['git','rev-parse','HEAD'],cwd=ROOT,text=True).strip()
    report=dict(scope='Arithmetic subset only',profiles=results,unwind_omission_explicit=True,unknown_export_rejected=True,
                git_base=git_base,source_path=str(source.relative_to(ROOT)))
    (ROOT/'docs/vive/results/size-verification.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report,indent=2))


if __name__=='__main__':main()
