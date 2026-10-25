"""Size attribution and interleaved timings against equally linked Rust kernels."""
import ctypes
import hashlib
import json
import os
import random
import resource
import sys
import statistics
import subprocess
import time
from pathlib import Path
from artifacts import inspect_elf
from compiler import compile_source,emit,native_link_flags
from size import environment

ROOT=Path(__file__).resolve().parents[1]
OUT=ROOT/'experiments/out/size-optimization'


def rust_source(direct=False):
    prelude='''#![no_std]
use core::panic::PanicInfo;
#[panic_handler] fn panic(_: &PanicInfo)->! {unsafe {core::arch::asm!("ud2",options(noreturn));}}
'''
    if direct:
        return prelude+'''#[inline(always)] fn trap()->! {unsafe {core::arch::asm!("ud2",options(noreturn));}}
#[no_mangle] #[inline(always)] pub extern "C" fn bl_fn_square(n:i64)->i64 {
    match n.checked_mul(n) {Some(v)=>v,None=>trap()}
}
#[no_mangle] pub extern "C" fn bl_fn_kernel(n:i64)->i64 {
    if n<0 {return 0;}
    let mut total=0i64;let mut i=0i64;
    while i<n {
        total=match total.checked_add(bl_fn_square(i)) {Some(v)=>v,None=>trap()};
        i=match i.checked_add(1) {Some(v)=>v,None=>trap()};
    }
    total
}
'''
    return prelude+'''#[no_mangle] pub extern "C" fn bl_fn_square(n:i64)->i64 {n.checked_mul(n).unwrap()}
#[no_mangle] pub extern "C" fn bl_fn_kernel(n:i64)->i64 {
    if n<0 {return 0;}
    let mut total=0i64;let mut i=0i64;
    while i<n {total=total.checked_add(bl_fn_square(i)).unwrap();i=i.checked_add(1).unwrap();}
    total
}
'''


def run():
    OUT.mkdir(parents=True,exist_ok=True)
    functions=compile_source((ROOT/'examples/prototype/kernel.vive').read_text())
    generated=emit(functions)
    variants=[('legacy-c','c','z',False),('builtin-system-link','c','z',False),('candidate-current','c','z',True),
              ('candidate-Os','c','s',True),('candidate-O3','c','3',True),('candidate-omit-unwind','c','z',True)]
    variants += [(f'rust-{policy}-O{opt}','rust-'+policy,opt,True) for policy in ('standard','direct') for opt in ('z','s','3')]
    variants += [('rust-direct-O3-omit-unwind','rust-direct','3',True)]
    artifacts=[];loaded=[];callables={};timings=[];rng=random.Random(5014)
    inputs=[-9223372036854775808,-1,0,1,2,10,97,10000]+[rng.randrange(0,30000) for _ in range(40)]
    expected=[0 if n<0 else n*(n-1)*(2*n-1)//6 for n in inputs]
    for name,language,opt,lld in variants:
        path=OUT/(name+('.c' if language=='c' else '.rs'));output=path.with_suffix('.so')
        path.write_text(generated if language=='c' else rust_source(language=='rust-direct'))
        if language=='c':
            command=['clang','-std=gnu11','-shared','-fPIC','-nostdlib','-O'+opt,'-ffunction-sections','-fdata-sections','-fno-fast-math','-fno-strict-aliasing','-Wl,--strip-all']
            if name=='legacy-c':command+=['-D__wasm__'] # Native replay of the earlier portable multiplication helper.
            command+=['-fno-unwind-tables','-fno-asynchronous-unwind-tables'] if 'omit-unwind' in name else ['-funwind-tables','-fasynchronous-unwind-tables']
            command+=native_link_flags() if lld else ['-Wl,--gc-sections','-Wl,--build-id=none']
        else:
            command=['rustc','--edition=2021','--crate-type=cdylib','-C','linker=clang','-C','panic=abort','-C','overflow-checks=on',
                     '-C','opt-level='+opt,'-C','lto=fat','-C','codegen-units=1','-C','strip=symbols','-C','force-unwind-tables='+('no' if 'omit-unwind' in name else 'yes'),'-C','link-arg=-nostdlib']
            for flag in native_link_flags():command+=['-C','link-arg='+flag]
        command+=[str(path),'-o',str(output)]
        start=time.perf_counter();subprocess.run(command,check=True,capture_output=True);build_time=time.perf_counter()-start
        info=inspect_elf(output)
        assert info['exports']==['bl_fn_kernel','bl_fn_square'] and not info['needed']
        assert not info['writable_executable_load'] and not info['executable_stack'] and info['relro']
        lib=ctypes.CDLL(str(output));loaded.append(lib)
        fn=lib.bl_fn_kernel;fn.argtypes=[ctypes.c_longlong];fn.restype=ctypes.c_longlong
        assert [fn(n) for n in inputs]==expected
        square=lib.bl_fn_square;square.argtypes=[ctypes.c_longlong];square.restype=ctypes.c_longlong
        for n in [-3037000499,-10000,-1,0,1,10000,3037000499]:assert square(n)==n*n
        def no_core():resource.setrlimit(resource.RLIMIT_CORE,(0,0))
        for n in [-9223372036854775808,3037000500,9223372036854775807]:
            script='import ctypes,sys;l=ctypes.CDLL(sys.argv[1]);f=l.bl_fn_square;f.argtypes=[ctypes.c_longlong];f.restype=ctypes.c_longlong;f(int(sys.argv[2]))'
            trapped=subprocess.run([sys.executable,'-c',script,str(output),str(n)],capture_output=True,preexec_fn=no_core,timeout=5)
            assert trapped.returncode==-4,(name,n,trapped.returncode)
        artifacts.append(dict(name=name,language=language,opt_level=opt,linker='lld' if lld else 'system',
                              path=str(output.relative_to(ROOT)),bytes=info['file_bytes'],attribution=info,
                              source_sha256=hashlib.sha256(path.read_bytes()).hexdigest(),command=command,
                              build_seconds=build_time,correctness_cases=len(inputs)+7,overflow_trap_cases=3))
        callables[name]=fn
    affinity=os.sched_getaffinity(0) if hasattr(os,'sched_getaffinity') else None
    selected=sorted(affinity)[len(affinity)//2] if affinity else None
    if selected is not None:os.sched_setaffinity(0,{selected})
    try:
        for repeat in range(11):
            names=list(callables);rng.shuffle(names)
            for name in names:
                fn=callables[name]
                for _ in range(4):fn(10000)
                start=time.perf_counter_ns()
                for _ in range(256):value=fn(10000)
                elapsed=(time.perf_counter_ns()-start)/256
                assert value==333283335000
                timings.append(dict(name=name,repeat=repeat,ns_per_call=elapsed,input=10000,batch=256))
    finally:
        if affinity is not None:os.sched_setaffinity(0,affinity)
    for item in artifacts:
        samples=[r['ns_per_call'] for r in timings if r['name']==item['name']]
        item['timing']=dict(median_ns=statistics.median(samples),minimum_ns=min(samples),maximum_ns=max(samples))
    return dict(scope='Equivalent checked arithmetic shared libraries, not full application footprint',environment=environment(),
                pinned_cpu=selected,artifacts=artifacts,timing_samples=timings,
                protocol='Both exports preserved; all arithmetic stays checked. Current default retains unwind tables. Rust tests standard checked unwrap plus tuned direct traps, Oz/Os/O3, same Clang linker driver and LLD flags. Timing order shuffled across eleven repeats.',
                exclusions=['No header overlap, executable stack, writable executable loads, section-header deletion or runtime packer',
                            'Loader/caller footprint is common but excluded from kernel bytes','Timing is a repeated warm microbenchmark, not database throughput'],
                unrun=['DefraDB feature/performance parity','Process startup and RSS','Rust/Clang toolchain-version matching','OS/architecture generalization'])
