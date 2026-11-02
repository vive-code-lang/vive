"""Reissue the historical registered C and Rust roots and link the five AVCodec actors."""
from pathlib import Path
import os
import shutil
import subprocess
import sys

from reservation_products.prepare import issuer_lock
from reservation_products.images.linked_client import link
from reservation_products.sdk import command, configured, registered_units

HERE = Path(__file__).resolve().parent
FLAGS = ['--disable-everything','--disable-doc','--disable-debug','--disable-autodetect','--disable-ffplay',
         '--disable-x86asm','--enable-pic','--enable-protocol=file,pipe','--enable-decoder=aura,cyuv,rawvideo',
         '--enable-encoder=rawvideo','--enable-demuxer=avi','--enable-muxer=framecrc,rawvideo']


def rust_issuer(study,args,role,pin):
    if pin in args.tools:
        return args.tools[pin]
    target = study.source(args.sources,'rust-'+role)
    with issuer_lock(target):
        exe = target/'core/.lake/build/bin/nativeRust'
        if not exe.is_file():
            subprocess.run([args.tools.get('lake','lake'),'build','nativeRust'],cwd=target/'core',check=True)
    return exe


def issue_rust(args,project,root,entry,issuer,log):
    root.mkdir(parents=True,exist_ok=True)
    with (root/'generated.rs').open('wb') as output:
        subprocess.run([issuer,'export',project/'ports/ffmpeg/cyuv/cyuv.vive','cyuv_'+entry],cwd=project/'core',
                       env=os.environ | {'VIVE_STDLIB':str(project/'core/std')},stdout=output,check=True)
    shutil.copy2(HERE/(entry+'.rs'),root/'lib.rs')
    obj = root/(entry+'.o')
    command([args.tools.get('rustc','rustc'),'--edition=2021','-Awarnings','-Cpanic=abort','-Copt-level=3',
             '-Ctarget-cpu=native',root/'lib.rs','--crate-type=lib','--emit=obj','-o',obj],root,log)
    return obj


def build(study,args):
    m = study.manifest
    output = study.output(args.cache)
    output.mkdir(parents=True,exist_ok=True)
    project = study.source(args.sources,'port')
    upstream,sdk = configured(output/'sdk',args.archive,args.cc,FLAGS,args.jobs)
    log = output/'build.log'
    vendor = output/'provider'
    command([sys.executable,HERE/'issue_c.py',project,args.core,args.native_c,vendor,args.cc],project/'core',log,
            os.environ | {'VIVE_STDLIB':str(project/'core/std')})
    checked = registered_units(sdk,upstream,output/'registered',['libavcodec/cyuv'],
                               [project/'ports/ffmpeg/cyuv/ffmpeg.patch'],['-I'+str(vendor),'-DCONFIG_LIBVIVE_CYUV=1'])
    issuers = {role:rust_issuer(study,args,role,pin) for role,pin in m['rust_issuers'].items()}
    plane = issue_rust(args,project,output/'roots/plane','plane',issuers['base'],log)
    disjoint = {role:issue_rust(args,project,output/'roots'/role,'disjoint',issuer,log) for role,issuer in issuers.items()}
    cpp = output/'roots/cpp'
    cpp.mkdir(exist_ok=True)
    cpp_objects = []
    for name in ('disjoint','relation'):
        obj = cpp/(name+'.o')
        command([args.tools.get('cxx','clang++-18'),'-std=c++20','-O3','-march=native','-fPIC','-DLEAP','-c',
                 HERE/(name+'.cpp'),'-o',obj],cpp,log)
        cpp_objects.append(obj)
    for arm in args.arm or m['arms']:
        cohort,role = arm.split('-',1)
        objects = [] if role=='stock' else list(checked)
        archives = [] if role=='stock' else [vendor/'libvive_cyuv.a']
        if role=='cpp':
            objects += [plane,*cpp_objects]
        if role in ('parent','ship'):
            objects += [plane,disjoint[m['transitions'][cohort][role]]]
        target = output/arm
        target.mkdir(exist_ok=True)
        link(project,sdk,HERE/'frame-bench.c',target/'frame',log,objects,archives,('-std=gnu11','-O3'))
        if role!='stock':
            link(project,sdk,HERE/'frame-bench.c',target/'observe',log,objects,archives,
                 ('-std=gnu11','-O3','-DOBSERVE','-Wl,--wrap=vive_cyuv_plane','-Wl,--wrap=vive_cyuv_disjoint'))
