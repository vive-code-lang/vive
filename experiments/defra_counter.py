#!/usr/bin/env python3
"""Full-range scalar counter rule; not a full CRDT, database or integration port."""
import ctypes
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import random
import struct
import subprocess
from compiler import build, compile_source, Diagnostic, native_link_flags
from artifacts import inspect_elf

ROOT=Path(__file__).resolve().parents[1]
OUT=ROOT/'experiments/out/defra-counter'


def sha(path):return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def run():
    OUT.mkdir(parents=True,exist_ok=True)
    source=ROOT/'examples/defra/int64_counter.vive'
    edges=[-(1<<63),-(1<<63)+1,-(1<<62),-2,-1,0,1,2,(1<<62),(1<<63)-2,(1<<63)-1]
    cases=[(a,b) for a in edges for b in edges]
    rng=random.Random(192001)
    cases += [(rng.randrange(-(1<<63),1<<63),rng.randrange(-(1<<63),1<<63)) for _ in range(2048)]
    expected=[((a+b+(1<<63))%(1<<64))-(1<<63) for a,b in cases]
    # A separate compiler and standard Go signed-integer semantics are the
    # independent arithmetic oracle, not a copy of our C helper.
    go=OUT/'oracle.go'
    go.write_text('''package main
import("encoding/json";"os")
func main(){var pairs [][2]int64;if err:=json.NewDecoder(os.Stdin).Decode(&pairs);err!=nil{panic(err)};out:=make([]int64,len(pairs));for i,p:=range pairs{out[i]=p[0]+p[1]};if err:=json.NewEncoder(os.Stdout).Encode(out);err!=nil{panic(err)}}
''')
    env=os.environ.copy();env.update(GOTOOLCHAIN='go1.26.10',GOMAXPROCS='2')
    go_command=['go','run',str(go)]
    go_results=json.loads(subprocess.check_output(go_command,input=json.dumps(cases),text=True,cwd=ROOT,env=env))
    assert go_results==expected
    rust=OUT/'reference.rs'
    rust.write_text('''#![no_std]
use core::panic::PanicInfo;
#[panic_handler] fn panic(_: &PanicInfo)->!{unsafe{core::arch::asm!("ud2",options(noreturn));}}
#[no_mangle]pub extern "C" fn merge_int64_operand(a:i64,b:i64)->i64{a.wrapping_add(b)}
''')
    rust_path=OUT/'rust-reference.so'
    rust_command=['rustc','+1.98.0','--edition=2021','--crate-type=cdylib','-C','linker=clang','-C','opt-level=3','-C','lto=fat','-C','codegen-units=1',
                  '-C','overflow-checks=on','-C','panic=abort','-C','strip=symbols','-C','force-unwind-tables=yes','-C','link-arg=-nostdlib']
    for flag in native_link_flags():rust_command += ['-C','link-arg='+flag]
    rust_command += [str(rust),'-o',str(rust_path)]
    subprocess.run(rust_command,check=True,capture_output=True)
    def callable_fn(path,name):
        lib=ctypes.CDLL(str(path));f=getattr(lib,name)
        f.argtypes=[ctypes.c_longlong,ctypes.c_longlong];f.restype=ctypes.c_longlong
        return lib,f
    reference,fn=callable_fn(rust_path,'merge_int64_operand')
    assert [fn(a,b) for a,b in cases]==expected
    artifacts=[]
    for profile in ['dev','size','speed']:
        native=OUT/(profile+'.so');wasm=OUT/(profile+'.wasm')
        native_build=build(source,'native',profile,native,exports=['merge_int64_operand'])
        wasm_build=build(source,'wasm',profile,wasm,exports=['merge_int64_operand'])
        lib,f=callable_fn(native,'bl_fn_merge_int64_operand')
        actual=[f(a,b) for a,b in cases];assert actual==expected
        assert [struct.pack('>q',value).hex() for value in actual]==[struct.pack('>q',value).hex() for value in go_results]
        # Type representation is exposed as decimal strings across JS JSON.
        js="const fs=require('fs');let s='';process.stdin.on('data',x=>s+=x);process.stdin.on('end',async()=>{const {instance}=await WebAssembly.instantiate(fs.readFileSync(process.argv[1]));console.log(JSON.stringify(JSON.parse(s).map(([a,b])=>String(instance.exports.bl_fn_merge_int64_operand(BigInt(a),BigInt(b))))));});"
        values=[[str(a),str(b)] for a,b in cases]
        actual=json.loads(subprocess.check_output(['node','-e',js,str(wasm)],input=json.dumps(values),text=True))
        assert actual==[str(value) for value in expected]
        # Sequence/reordering algebra is relevant to the pure integer merge.
        for _ in range(512):
            a,b,c=[rng.randrange(-(1<<63),1<<63) for _ in range(3)]
            assert f(f(a,b),c)==f(a,f(b,c))
            assert f(a,b)==f(b,a) and f(a,0)==a
        info=inspect_elf(native)
        assert info['exports']==['bl_fn_merge_int64_operand'] and not info['needed']
        assert info['relro'] and not info['writable_executable_load'] and not info['executable_stack']
        artifacts.append(dict(profile=profile,native=native_build,wasm=wasm_build,elf=info,pairs_per_target=len(cases),algebra_triples=512))
    rejected=[]
    for text,expected_code in [
        ('fn bad(a:bool)->i64{return wrapping_add(a,1);}','E0102'),
        ('fn bad(a:i64)->i64{return wrapping_add(a);}','E0106'),
        ('fn wrapping_add(a:i64,b:i64)->i64{return a+b;}','E0104')]:
        try:compile_source(text)
        except Diagnostic as error:assert error.code==expected_code;rejected.append(expected_code)
        else:raise AssertionError('Invalid intrinsic use accepted')
    sources=[]
    for path in [ROOT/'.research-cache/defradb-rust-baseline/crates/document/src/stored.rs',
                 ROOT/'.research-cache/defradb-rust-baseline/crates/storage/src/backends/regolith/merge/mod.rs',
                 ROOT/'.research-cache/defradb-go-baseline/internal/core/crdt/counter.go']:
        sources.append(dict(path=str(path.relative_to(ROOT)),sha256=sha(path)))
    return dict(scope='Int64 counter operand primitive only; no state/delivery/storage/CRDT integration',
                recorded_at=datetime.now(timezone.utc).isoformat(),source_sha256=sha(source),pinned_source_evidence=sources,
                go_oracle=dict(command=go_command,toolchain='go1.26.10',source_sha256=sha(go),cases=len(cases)),
                rust_reference=dict(command=rust_command,source_sha256=sha(rust),elf=inspect_elf(rust_path),cases=len(cases)),
                artifacts=artifacts,rejected_intrinsic_uses=rejected,
                result_sha256=hashlib.sha256(json.dumps(expected,separators=(',',':')).encode()).hexdigest(),
                semantics='Explicit wrapping_add is modulo 2^64; ordinary + remains checked in every profile',
                limitations=['Go standard signed-integer addition is the arithmetic oracle, not the complete upstream CRDT test suite',
                             'No delivery deduplication, delta decoding, document validation, persistence or Float32/Float64 merge is implemented',
                             'Algebra sampling is not a proof; primitive wrapping addition is not an idempotent merge by itself',
                             'No full-database parity or deployment/throughput improvement is inferred from kernel file sizes'])


if __name__=='__main__':
    report=run();path=ROOT/'docs/vive/results/defra-counter.json'
    path.write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(dict(scope=report['scope'],pairs=report['go_oracle']['cases'],profiles=len(report['artifacts']),report=str(path.relative_to(ROOT))),indent=2))
