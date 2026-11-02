"""Exercise floating-point state, libm errors and the usable AVX/FMA gate."""
from collections import Counter
import ctypes as C
import gzip
import json
from pathlib import Path
import re
import resource
import subprocess

from .products import HERE, cc, command, runtime_flags
from .sobel import frame

INPUT = HERE / 'fixtures/policy'


class Observation(C.Structure):
    _fields_ = [('ok', C.c_uint), ('mxcsr', C.c_uint), ('x87', C.c_uint),
                ('exceptions', C.c_uint), ('error', C.c_int)]


def recorded():
    with gzip.open(HERE / 'policy-cases.json.gz','rt') as stream:
        return json.load(stream)


def libm_library(products,role,family,profile):
    flags={'plain': [], 'fma': ['-mfma'], 'explicit': ['-mavx2','-mfma']}[profile]
    core=products.core(role)
    unit=products.export(role,INPUT/'math_edges.vive','mapped','vive_mapped')
    def build(target):
        command([cc(family),'-std=c11','-shared','-fPIC','-O3',*flags,'-I',core/'runtime',
                 unit,INPUT/'observe.c','-lm','-o',target])
    so=products.artifact(f'libm/{role}/{family}-{profile}.so',build)
    lib=C.CDLL(str(so))
    lib.observe.argtypes=[C.c_void_p,C.c_void_p,C.c_size_t,C.c_void_p,C.c_size_t,C.c_void_p,C.c_size_t,
                          *([C.c_uint64]*5),C.c_uint,C.POINTER(Observation)]
    lib.observe.restype=None
    return lib


def native_state(lib,case,fp,alias):
    a,b,capacity,count,scale,gain,bias,gate=case
    a,b=bytes.fromhex(a),bytes.fromhex(b)
    left=(C.c_uint8*max(len(a),capacity,1))(*a)
    right=(C.c_uint8*max(1,len(b)))(*b)
    output=left if alias else (C.c_uint8*max(1,capacity))(*([173]*capacity))
    state=Observation()
    lib.observe(lib.vive_mapped,left,len(a),right,len(b),output,capacity,count,scale,gain,bias,gate,fp,C.byref(state))
    return [state.ok,state.mxcsr,state.x87,state.exceptions,state.error,bytes(output[:capacity]).hex()]


def math_edges(args,products):
    history=recorded();rows=history['libm']
    if not args.full:
        chosen={}
        for row in rows:
            tool,profile,index,environment,alias,expected=row
            if tool=='clang-18' and profile=='plain' and environment==0:
                chosen.setdefault((bool(expected[0]),expected[4],alias),row)
        rows=list(chosen.values())
    roles=('before','after') if args.shipping else ('e17b4e92','898d924b')
    libraries={};counts=Counter();mismatches=[];witnesses={}
    for tool,profile,index,environment,alias,expected in rows:
        family='clang' if tool=='clang-18' else 'gcc'
        for role in roles:
            key=role,family,profile
            if key not in libraries:libraries[key]=libm_library(products,*key)
            actual=native_state(libraries[key],history['cases'][index],environment,alias)
            counts[(role,actual[0],actual[4])]+=1
            witness=dict(role=role,compiler=tool,profile=profile,case=index,environment=environment,
                         alias=alias,state=actual,expected=expected)
            witnesses.setdefault((role,actual[0],actual[4],alias),witness)
            if actual!=expected:mismatches.append(witness)
    return dict(study=args.study,observer='checked status, output bytes, errno, MXCSR, x87 and floating exceptions',
                observations=2*len(rows),matched=2*len(rows)-len(mismatches),mismatches=mismatches,
                counts=[dict(role=k[0],ok=k[1],errno=k[2],observations=v) for k,v in counts.items()],
                witnesses=list(witnesses.values()))


def cpu_gates(args,products,out):
    history=recorded()['gates']
    if not args.full:
        history=[r for r in history if r['label'].startswith('row-clang-compiler-rt-') and
                 r['cpu'] in ('Haswell','Haswell,-avx')]
    resource.setrlimit(resource.RLIMIT_CORE,(0,0))
    data=[]
    for original in history:
        label=original['label'];family='clang' if 'clang' in label else 'gcc'
        runtime='compiler-rt' if 'compiler-rt' in label else 'libgcc'
        old='-old-' in label
        row=dict(issuer='44f175ad' if old else 'd50e8d2b', family=family,
                 flags=['-fno-math-errno','-mno-fma','-mno-avx'])
        if args.shipping:row['shipping_role']='before' if old else 'after'
        inv=frame(products,row,1078 if args.full else args.rows,runtime=runtime,compiler_rt=args.compiler_rt)
        def probe(target):
            command([cc(family),*runtime_flags(family,runtime,args.compiler_rt),'-O2',
                     INPUT/'isa_probe.c','-o',target])
        isa=products.artifact(f'cpu-gate/{family}-{runtime}-isa',probe)
        probe_output=command([args.qemu,'-cpu',original['cpu'],isa]).split()
        mask={name:int(value) for name,value in (field.split('=') for field in probe_output)}
        symbols=command(['nm','-S',inv.argv[0]])
        helper=re.search(r'^([0-9a-f]+) ([0-9a-f]+) [tT] vv_stencil_fma$',symbols,re.M)
        trace=out/(label+'.trace')
        trace_args=[]
        if helper:
            start,size=map(lambda v:int(v,16),helper.groups())
            trace_args=['-d','in_asm','-dfilter',hex(start)+'..'+hex(start+size-1),'-D',trace]
        actor=subprocess.run([args.qemu,'-cpu',original['cpu'],*trace_args,*inv.argv],capture_output=True,text=True)
        entered=bool(helper and trace.read_text().strip())
        expected_status=0 if args.shipping else original['status']
        if actor.returncode!=expected_status:
            raise ValueError((label,actor.returncode,expected_status,actor.stderr[-250:]))
        if not args.shipping and actor.returncode==0 and entered!=original['executed_helper']:
            raise ValueError((label,entered,original['executed_helper']))
        if mask!=original['mask']: raise ValueError((label,mask,original['mask']))
        data.append(dict(label=label,role=inv.source_role,cpu=original['cpu'],mask=mask,status=actor.returncode,
                         executed_checked_stencil_helper=entered,pixels=inv.units,witness=actor.stdout.strip()))
    return dict(study=args.study,observer='emulated CPU feature mask, actual checked helper entry and process outcome',
                observations=data)
