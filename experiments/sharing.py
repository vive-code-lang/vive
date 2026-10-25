"""Equivalent checked record aggregates: shared layout IR versus Rust instantiations.

This is a backend-design experiment, not implementation of Vive generics.
Every artifact exposes the same raw-pointer ABI and validates the same shape.
"""
import ctypes
import hashlib
import json
import os
import random
import statistics
import struct
import subprocess
import time
from pathlib import Path
from artifacts import inspect_elf
from compiler import native_link_flags
from size import environment
from layout_proofs import prove_layouts

ROOT=Path(__file__).resolve().parents[1]
OUT=ROOT/'experiments/out/sharing'


def sources(count):
    layouts=[dict(id=k,record_bytes=16+8*k,field_offset=8*k,field_type='i64-le') for k in range(count)]
    for layout in layouts:
        assert 0<=layout['field_offset'] and layout['field_offset']+8<=layout['record_bytes']
    c='''typedef unsigned long long u64;
typedef signed long long i64;
typedef unsigned long usize;
__attribute__((visibility("default"))) int fold(const unsigned char *data, usize len, unsigned kind, i64 *out) {
    if (!out) return 4;
    if (kind >= COUNT) return 1;
    usize stride = 16 + 8*(usize)kind, offset = 8*(usize)kind;
    if (len % stride) return 2;
    if (!data && len) return 4;
    i64 total = 0;
    for (usize at=0; at<len; at+=stride) {
        u64 bits = 0;
        for (unsigned b=0; b<8; ++b) bits |= ((u64)data[at+offset+b]) << (8*b);
        i64 value; __builtin_memcpy(&value,&bits,8);
        if (__builtin_add_overflow(total,value,&total)) return 3;
    }
    *out=total;
    return 0;
}
'''.replace('COUNT',str(count))
    prelude='''#![no_std]
use core::panic::PanicInfo;
#[panic_handler] fn panic(_: &PanicInfo) -> ! { unsafe { core::arch::asm!("ud2", options(noreturn)); } }
#[inline(always)] unsafe fn read(data: *const u8, at: usize) -> i64 {
    i64::from_le(core::ptr::read_unaligned(data.add(at) as *const i64))
}
'''
    shared=prelude+'''#[no_mangle]
pub unsafe extern "C" fn fold(data: *const u8, len: usize, kind: u32, out: *mut i64) -> i32 {
    if out.is_null() {return 4;}
    if kind >= COUNT {return 1;}
    let stride=16+8*(kind as usize); let offset=8*(kind as usize);
    if len%stride != 0 {return 2;}
    if data.is_null() && len!=0 {return 4;}
    let mut total=0i64; let mut at=0usize;
    while at<len {
        total=match total.checked_add(read(data,at+offset)) {Some(value)=>value,None=>return 3};
        at+=stride;
    }
    *out=total; 0
}
'''.replace('COUNT',str(count))
    mono=prelude+'''#[inline(always)]
unsafe fn typed<const K:usize>(data:*const u8,len:usize,out:*mut i64)->i32 {
    let stride=16+8*K; let offset=8*K;
    if len%stride!=0 {return 2;}
    if data.is_null() && len!=0 {return 4;}
    let mut total=0i64; let mut at=0usize;
    while at<len {
        total=match total.checked_add(read(data,at+offset)) {Some(value)=>value,None=>return 3};
        at+=stride;
    }
    *out=total; 0
}
#[no_mangle]
pub unsafe extern "C" fn fold(data:*const u8,len:usize,kind:u32,out:*mut i64)->i32 {
    if out.is_null() {return 4;}
    match kind {
'''+''.join(f'        {k} => typed::<{k}>(data,len,out),\n' for k in range(count))+'''        _ => 1
    }
}
'''
    proven=shared.replace('read(data,at+offset)','read(data,at.wrapping_add(offset))').replace('at+=stride;','at=at.wrapping_add(stride);')
    mono_proven=mono.replace('read(data,at+offset)','read(data,at.wrapping_add(offset))').replace('at+=stride;','at=at.wrapping_add(stride);')
    helper=mono_proven[len(prelude):mono_proven.rindex('#[no_mangle]')]
    hybrid=proven.replace('#[no_mangle]\n','').replace('fn fold(','fn shared_fold(')+helper
    hybrid+='''#[no_mangle]
pub unsafe extern "C" fn fold(data:*const u8,len:usize,kind:u32,out:*mut i64)->i32 {
    if out.is_null() {return 4;}
    match kind {
'''+''.join(f'        {k} => typed::<{k}>(data,len,out),\n' for k in sorted({0,min(7,count-1)}))+'''        _ => shared_fold(data,len,kind,out)
    }
}
'''
    hot=sorted({0,min(7,count-1)})
    c_hybrid=c.replace('__attribute__((visibility("default"))) int fold(','static int fold_shared(')
    for k in hot:
        c_hybrid+=c.replace('__attribute__((visibility("default"))) int fold(',f'static int fold_hot_{k}(')
    c_hybrid+='__attribute__((visibility("default"))) int fold(const unsigned char *data, usize len, unsigned kind, i64 *out) {\n'
    for k in hot:c_hybrid+=f'    if(kind=={k}) return fold_hot_{k}(data,len,{k},out);\n'
    c_hybrid+='    return fold_shared(data,len,kind,out);\n}\n'
    return layouts,{'candidate-shared':c,'candidate-hybrid':c_hybrid,'rust-shared':shared,'rust-shared-proven':proven,'rust-monomorphized':mono,
                    'rust-monomorphized-proven':mono_proven,'rust-hybrid-proven':hybrid}


def compile_artifact(name,source,count):
    suffix='.c' if name.startswith('candidate') else '.rs'
    file=OUT/f'{name}-{count}{suffix}';file.write_text(source)
    output=file.with_suffix('.so')
    if suffix=='.c':
        command=['clang','-shared','-fPIC','-nostdlib','-O3','-fno-fast-math','-funwind-tables','-fasynchronous-unwind-tables','-ffunction-sections','-fdata-sections',
                 '-fvisibility=hidden','-Wl,--strip-all']+native_link_flags()+[str(file),'-o',str(output)]
    else:
        command=['rustc','--crate-type=cdylib','--edition=2021','-C','linker=clang','-C','panic=abort','-C','overflow-checks=on',
                 '-C','opt-level=3','-C','lto=fat','-C','codegen-units=1','-C','strip=symbols','-C','force-unwind-tables=yes','-C','link-arg=-nostdlib']
        for flag in native_link_flags():command+=['-C','link-arg='+flag]
        command+=[str(file),'-o',str(output)]
    start=time.perf_counter();subprocess.run(command,check=True,capture_output=True)
    info=inspect_elf(output)
    assert info['exports']==['fold'] and not info['needed']
    assert not info['writable_executable_load'] and not info['executable_stack'] and info['relro']
    library=ctypes.CDLL(str(output));fn=library.fold
    fn.argtypes=[ctypes.c_void_p,ctypes.c_size_t,ctypes.c_uint,ctypes.POINTER(ctypes.c_longlong)];fn.restype=ctypes.c_int
    return dict(implementation=name,layouts=count,path=str(output.relative_to(ROOT)),bytes=output.stat().st_size,
                attribution=info,source_sha256=hashlib.sha256(source.encode()).hexdigest(),command=command,
                build_seconds=time.perf_counter()-start),library,fn


def buffer(kind,values):
    stride=16+8*kind;raw=bytearray(b'\xa5'*(stride*len(values)))
    for i,value in enumerate(values):struct.pack_into('<q',raw,i*stride+8*kind,value)
    return ctypes.create_string_buffer(bytes(raw),max(1,len(raw))),len(raw)


def validate(fn,count):
    checks=0
    def call(data,length,kind,expected_status,expected_value=None):
        nonlocal checks
        value=ctypes.c_longlong(-781111)
        status=fn(data,length,kind,ctypes.byref(value));assert status==expected_status,(kind,length,status,expected_status)
        assert value.value==(expected_value if expected_status==0 else -781111)
        checks+=1
    for kind in range(count):
        for n in (0,1,7,31,127):
            values=[((i*13+kind*7)%199)-100 for i in range(n)]
            data,length=buffer(kind,values);call(data,length,kind,0,sum(values))
    call(None,0,0,0,0)
    data,length=buffer(0,[1]);call(data,length,count,1)
    call(data,1,0,2)
    call(None,length,0,4)
    assert fn(data,length,0,None)==4;checks+=1
    for values in ([9223372036854775807,1],[-9223372036854775808,-1],
                   [9223372036854775807,1,-1],[-9223372036854775808,-1,1]):
        data,length=buffer(0,values);call(data,length,0,3)
    return checks


def run():
    OUT.mkdir(parents=True,exist_ok=True)
    all_layouts,_=sources(64)
    proof=prove_layouts(all_layouts)
    affinity=os.sched_getaffinity(0) if hasattr(os,'sched_getaffinity') else None
    selected=sorted(affinity)[len(affinity)//2] if affinity else None
    if selected is not None:os.sched_setaffinity(0,{selected})
    artifacts=[];timings=[];rng=random.Random(8417)
    try:
        for count in (1,8,32,64):
            layouts,code=sources(count)
            (OUT/f'layouts-{count}.json').write_text(json.dumps(layouts,indent=2)+'\n')
            functions={};libraries=[]
            for name,source in code.items():
                item,lib,fn=compile_artifact(name,source,count);libraries.append(lib)
                item['correctness_cases']=validate(fn,count);artifacts.append(item);functions[name]=fn
            hot=sorted({0,min(7,count-1),count-1})
            datasets=[]
            for kind in hot:
                values=[((i*17+kind*11)%151)-75 for i in range(16384)]
                data,length=buffer(kind,values);datasets.append((kind,data,length,sum(values)))
            for kind,data,length,expected in datasets:
                for fn in functions.values():
                    value=ctypes.c_longlong();assert fn(data,length,kind,ctypes.byref(value))==0 and value.value==expected
            for repeat in range(9):
                jobs=[(name,kind,data,length,expected) for kind,data,length,expected in datasets for name in functions]
                rng.shuffle(jobs)
                for name,kind,data,length,expected in jobs:
                    value=ctypes.c_longlong();fn=functions[name]
                    assert fn(data,length,kind,ctypes.byref(value))==0 and value.value==expected
                    start=time.perf_counter_ns()
                    for _ in range(64):status=fn(data,length,kind,ctypes.byref(value))
                    elapsed=(time.perf_counter_ns()-start)/64
                    assert status==0 and value.value==expected
                    timings.append(dict(implementation=name,layouts=count,kind=kind,repeat=repeat,ns_per_call=elapsed,records_per_call=16384))
    finally:
        if affinity is not None:os.sched_setaffinity(0,affinity)
    summaries=[]
    for count in (1,8,32,64):
        for name in ('candidate-shared','candidate-hybrid','rust-shared','rust-shared-proven','rust-monomorphized','rust-monomorphized-proven','rust-hybrid-proven'):
            samples=[r['ns_per_call'] for r in timings if r['layouts']==count and r['implementation']==name]
            summaries.append(dict(layouts=count,implementation=name,median_ns=statistics.median(samples),minimum_ns=min(samples),maximum_ns=max(samples)))
    return dict(scope='Layout-sharing backend experiment; full Vive generics and Defra query execution are unimplemented',
                environment=environment(),pinned_cpu=selected,artifacts=artifacts,timing_samples=timings,summaries=summaries,index_proofs=proof,
                protocol='O3 checked addition; identical ABI, record layouts, error statuses and fixture corpus; shuffled timing order, nine repeats, common ctypes host',
                safety='Caller must provide the actual len-byte allocation and writable result pointer. Both implementations use audited raw FFI loads after shape checks; no comparison to stronger checked-slice semantics is claimed.',
                range_argument='For row start at=i*stride with i<n=len/stride, offset+8<=stride implies at+offset+8 <= (i+1)*stride <= len. len is a multiple of stride; each increment stays <=len.',
                unrun=['Full language generic lowering','Complete database deployment','Representative query plans and sustained workload distribution','Native targets other than Linux x86-64','Cold-start and process RSS comparison'])
