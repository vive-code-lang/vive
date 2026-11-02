"""Restore each measured source edition and link its original marked clients."""
from importlib.util import module_from_spec, spec_from_file_location
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE=Path(__file__).resolve().parent
REPO=HERE.parents[3]
sys.path.insert(0,str(REPO))
from benchmarks.studies.stdlib.typed_rank_clock.prepare import stage as stage_typed
from benchmarks.toolchain_sources import archive, issuer_lock, prepare_core

PUBLIC_BASE='dadec057bc690a2a152d69b01daa72d1bb78e051'
ENDPOINT_ISSUER='0bcd3f20bb668f70cc893ef7837fb6d7bb7e0e29'
SOURCES=json.loads((HERE/'source/manifest.json').read_text())


def typed_source(repo, cache):
    with issuer_lock(cache/'typed-rank-stage'):
        return stage_typed(repo, cache/'typed-rank')/'normal'


def source(repo, cache, pin):
    target=cache/'editions'/pin
    with issuer_lock(target):
        if target.is_dir():
            return target
        recipe=SOURCES[pin]
        parent=typed_source(repo,cache) if recipe['parent']=='typed-normal' else source(repo,cache,recipe['parent'])
        with TemporaryDirectory(dir=target.parent) as tmp:
            staged=Path(tmp)/'tree'
            staged.mkdir()
            if recipe['present_public']:
                archive(repo,PUBLIC_BASE,recipe['present_public'],staged)
            for rel in recipe['parent_paths']:
                (staged/rel).parent.mkdir(parents=True,exist_ok=True)
                shutil.copyfile(parent/rel,staged/rel)
            subprocess.run(['git','apply','--whitespace=nowarn',HERE/'source'/(pin+'.patch')],cwd=staged,check=True,
                           env=os.environ | {'GIT_CEILING_DIRECTORIES':str(staged)})
            staged.rename(target)
    return target


def compiler(args, kind):
    if args.issuer_core:
        return args.issuer_core
    if kind in ('selection','order'):
        core=typed_source(args.repo,args.cache)/'core'
    else:
        revision=ENDPOINT_ISSUER if kind=='endpoint' else '3de03e3fc358f81571e2cdc8897330ffb8d64f7c'
        core=prepare_core(args.repo,args.cache/'issuers',revision)
    tool='nativeOwn' if kind=='endpoint' else 'nativeC'
    with issuer_lock(core/'.lake'/tool):
        if not (core/'.lake/build/bin'/tool).is_file():
            subprocess.run([args.lake,'build',tool],cwd=core,check=True,
                           env=os.environ | {'LEAN_NUM_THREADS':str(args.jobs)})
    return core


def historical_module(directory):
    sys.path.insert(0,str(directory))
    spec=spec_from_file_location('measured_natural_order',directory/'profile_natural.py')
    mod=module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def build_endpoints(args, core, inputs, out):
    native=out/'native'
    cc=args.cc
    run=lambda *argv:subprocess.run(argv,check=True)
    run(core/'.lake/build/bin/nativeOwn',inputs/'host.vive',inputs/'host.api','/dev/null',native)
    geometry=out/'geometry'
    run(cc,'-std=c11','-O2','-I',core/'runtime',native/'geometry.c','-o',geometry)
    (native/'geometry.txt').write_bytes(subprocess.check_output([geometry]))
    renderer=out/'renderer'
    archive(args.repo,ENDPOINT_ISSUER,['core/tools/host_owned'],renderer)
    api=out/'api.rs'
    run(sys.executable,'-I','-S','-B',renderer/'core/tools/host_owned/render_rust.py','--thread-neutral-provider',
        native/'manifest.json',native/'geometry.txt',api)
    objects=[]
    for unit in sorted(native.glob('*.c')):
        if unit.name!='geometry.c':
            obj=out/(unit.stem+'.o')
            run(cc,'-std=c11','-O3','-march=x86-64-v3','-I',core/'runtime','-c',unit,'-o',obj)
            objects.append(obj)
    run('ar','rcs',out/'libvive_host_owned.a',*objects)
    meter=out/'meter.o'
    run(cc,'-O3','-c',inputs/'select_meter.c','-o',meter)
    subprocess.run([args.rustc,'--edition=2024','-O','-Ctarget-cpu=x86-64-v3','-Clinker='+cc,inputs/'select_meter.rs',
                    '-L','native='+str(out),'-l','static=vive_host_owned','-Clink-arg='+str(meter),'-o',out/'client'],
                   check=True,env=os.environ | {'VIVE_HOST_OWNED_API':str(api)})


def build_replacement(args,core,inputs,out):
    text=(inputs/'replace.vive').read_text().replace('../../std/utf8_view.vive',os.path.relpath(inputs/'../../std/utf8_view.vive',out))
    stub='private proc checkpoint in val phase:word val tag:word ok = err =\n  return ok\nend'
    before='  call checkpoint 1 0 else opened\n  call utf8_str_get held whole from limit part else absent'
    after='  call utf8_str_get held whole from limit part else absent\n  call checkpoint 1 0 else close_part'
    program=out/'metered.vive'
    program.write_text(text.replace(stub,'private foreign trusted nounwind proc checkpoint c replacement_meter in phase:word tag:word ok = err =').replace(before,after))
    unit=out/'unit.c'
    with unit.open('wb') as f:
        subprocess.run([core/'.lake/build/bin/nativeC','export',program,'replace_history','vive_replace','--trust-foreign-module',program],stdout=f,check=True)
    bridge=out/'bridge.c'
    bridge.write_text('#include <stdbool.h>\n#include <stdint.h>\nextern bool text_meter(uint64_t,uint64_t);\n'
                      'bool replacement_meter(uint64_t phase,uint64_t tag){return text_meter(phase==1,tag);}\n')
    objects=[]
    for unit in (unit,bridge,inputs.parent/'utf8-owned-bytes/meter.c'):
        obj=out/(unit.stem+'.o')
        subprocess.run([args.cc,'-O3','-march=x86-64-v3','-std=c11','-I',core/'runtime','-c',unit,'-o',obj],check=True)
        objects.append(obj)
    subprocess.run(['ar','rcs',out/'libreplacement.a',*objects],check=True)
    obj=out/'string.o'
    subprocess.run([args.cxx,'-std=c++20','-O3','-march=x86-64-v3','-c',inputs/'replace_cpp.cc','-o',obj],check=True)
    subprocess.run([args.rustc,'--edition=2021','-O','-Ctarget-cpu=x86-64-v3','--cfg','compare_cpp',inputs/'replace_measure.rs',
                    '-L',out,'-l','static=replacement','-Clink-arg='+str(obj),'-Clink-arg=-lstdc++','-o',out/'measure'],check=True)


def prepare(args,pin):
    tree=source(args.repo,args.cache,pin)
    kind=SOURCES[pin]['kind']
    directory=tree/'core/bench'/('utf8-mutate' if kind=='text' else 'slice-bound-sort')
    product=args.cache/'products'/pin
    with issuer_lock(product):
        if product.is_dir():
            return product
        core=compiler(args,kind)
        with TemporaryDirectory(dir=product.parent) as tmp:
            out=Path(tmp)/'build'
            out.mkdir()
            if kind=='endpoint':
                build_endpoints(args,core,directory,out)
            elif kind=='text':
                build_replacement(args,core,directory,out)
            else:
                os.environ.update(CC=args.cc,RUSTC=args.rustc)
                historical_module(directory).build(core,out)
            out.rename(product)
    return product
