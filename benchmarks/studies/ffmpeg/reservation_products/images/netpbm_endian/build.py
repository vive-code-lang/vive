"""Reissue the three original Netpbm roots and link them into the configured PNM decoder."""
import fcntl
import importlib.util
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

from reservation_products.prepare import source_exporter
from reservation_products.sdk import command,configured,recipe


def count_swap_prefix(source):
    marker = "const size_t stop = (size_t)s3 - 2;"
    if source.count(marker)!=1:
        raise ValueError("the candidate must contain its single guarded two-byte map")
    counters = """#include <stdint.h>
#include <stdio.h>
static uint64_t observed_calls, observed_bytes;
__attribute__((destructor)) static void report_swap_prefix(void) {
    fprintf(stderr, "netpbm_swap %llu %llu\\n",
            (unsigned long long)observed_calls, (unsigned long long)observed_bytes);
}
"""
    return counters+source.replace(marker,"++observed_calls; observed_bytes += s3;\n"+marker)


def text_bytes(path):
    sections = subprocess.check_output(['size','-A',path],text=True).splitlines()
    return next(int(row.split()[1]) for row in sections if row.split()[:1]==['.text'])


def footprints(out,cc):
    report = {'ffmpeg_C_compiler':subprocess.check_output([cc,'--version'],text=True).splitlines()[0]}
    for arm in ('baseline','candidate'):
        issued = out/'issued'/arm
        report[arm] = {'raster_C_bytes':(issued/'vive_pnm_dec_raster.c').stat().st_size,
                       'clang18_raster_text':text_bytes(issued/'raster-clang-18.o'),
                       'gcc13_raster_text':text_bytes(issued/'raster-gcc-13.o'),
                       'ffmpeg_text':text_bytes(out/arm/'ffmpeg_g')}
    report['same_generated_C'] = {}
    for name in ('header','plane','raster'):
        path = Path('vive_pnm_dec_'+name+'.c')
        report['same_generated_C'][name] = (out/'issued/baseline'/path).read_bytes()==(out/'issued/candidate'/path).read_bytes()
    return report


def provider(study,args,project,package,arm,out,log):
    treatment = study.manifest['providers'][arm]
    issuer = treatment['issuer']
    core = study.source(args.sources,issuer)/'core'
    compiler = args.tools.get(issuer) or source_exporter(study,args,issuer)
    directory = out/'issued'/arm
    directory.mkdir(parents=True,exist_ok=True)
    for header in ('pnm_decode_vive.h','pnm_decode_adapter.h'):
        shutil.copy2(package/header,directory/header)
    objects = []
    env = os.environ | {'VIVE_STDLIB':str(project/'core/std'),'LEAN_NUM_THREADS':'1'}
    for module,entry in study.manifest['exports'].items():
        symbol = 'vive_'+entry
        emitted = directory/(symbol+'.c')
        obj = directory/(symbol+'.o')
        if treatment.get('trusted_module'):
            subprocess.run([compiler,'export-many',package/module,directory,entry,symbol,'--trust-foreign-module',package/module],
                           cwd=core,env=env,check=True)
        else:
            with emitted.open('wb') as body:
                subprocess.run([compiler,'export',package/module,entry,symbol],cwd=core,env=env,stdout=body,check=True)
        if treatment.get('instrument') and entry=='pnm_dec_raster':
            emitted.write_text(count_swap_prefix(emitted.read_text()))
        command([args.cc,'-std=c11','-O3','-fPIC','-I',core/'runtime','-include',package/'pnm_decode_vive.h',
                 '-c',emitted,'-o',obj],core,log)
        objects.append(obj)
        if treatment.get('raster_footprint') and entry=='pnm_dec_raster':
            for cc in ('clang-18','gcc-13'):
                footprint = directory/('raster-'+cc+'.o')
                if cc==args.cc:
                    footprint.write_bytes(obj.read_bytes())
                else:
                    command([cc,'-std=c11','-O3','-fPIC','-I',core/'runtime','-include',package/'pnm_decode_vive.h',
                             '-c',emitted,'-o',footprint],core,log)
    archive = directory/'libvive_pnm_decode.a'
    command(['ar','rcs',archive,*objects],directory,log)
    return archive


def checked_sdk(folder,stock_source,package,archive,reference,cc,flags,jobs):
    folder.mkdir(parents=True,exist_ok=True)
    source = folder/'source'
    with (folder/'source.lock').open('a') as lock:
        fcntl.flock(lock,fcntl.LOCK_EX)
        if not source.is_dir():
            with tempfile.TemporaryDirectory(dir=folder) as temporary:
                staged = Path(temporary)/'source'
                shutil.copytree(stock_source,staged,symlinks=True)
                command(['git','apply','--whitespace=nowarn',package/'ffmpeg.patch'],staged,folder/'build.log',
                        os.environ|{'GIT_CEILING_DIRECTORIES':str(staged.parent)})
                staged.rename(source)
    original_flags = [*flags,'--enable-version3','--enable-libvive-pnm-decode',
                      '--extra-cflags=-I'+str(reference.parent),'--extra-ldflags=-L'+str(reference.parent)]
    return configured(folder,archive,cc,original_flags,jobs)[1]


def link_actor(sdk,client,actor,archive,log):
    module = client/'ports/ffmpeg/upstream/avclient.py'
    spec = importlib.util.spec_from_file_location('netpbm_avclient',module)
    original = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(original)
    actor.mkdir(parents=True,exist_ok=True)
    for name in ('ffmpeg','ffprobe','resident'):
        if name=='resident':
            argv = original.client_link(sdk)
            position = argv.index('-o')+2
            argv[position:position] = ['-std=c11','-O3','-I.','-Isrc',client/'ports/ffmpeg/pnm/decoder/timing_client.c']
            output = actor/name
        else:
            argv = recipe(sdk,name+'_g','fftools/'+name+'.o')
            output = actor/(name+'_g')
        if archive is not None:
            argv[argv.index('-lvive_pnm_decode')] = archive
        argv[argv.index('-o')+1] = output
        command(argv,sdk,log)
        if name!='resident':
            command(['strip','-o',actor/name,output],sdk,log)


def build_products(study,args):
    out = study.output(args.cache)
    out.mkdir(parents=True,exist_ok=True)
    log = out/'build.log'
    project = study.source(args.sources,'port')
    client = study.source(args.sources,'client')
    package = project/'ports/ffmpeg/pnm/decoder'
    flags = study.manifest['ffmpeg_flags']
    stock_source,stock = configured(args.tools.get('stock-sdk',out/'sdk'),args.archive,args.cc,flags,args.jobs)
    arms = args.arm or [*study.manifest['arms'],*study.manifest.get('pixel_controls',{})]
    archives = {arm:provider(study,args,project,package,arm,out,log) for arm in arms if arm!='stock'}
    if archives:
        reference = archives.get('held',archives.get('vive',next(iter(archives.values()))))
        registered = checked_sdk(args.tools.get('checked-sdk',out/'registered-sdk'),stock_source,package,args.archive,
                                 reference,args.cc,flags,args.jobs)
    for arm in arms:
        link_actor(stock if arm=='stock' else registered,client,out/arm,archives.get(arm),log)
    if {'baseline','candidate'}<=set(arms):
        (out/'footprints.json').write_text(json.dumps(footprints(out,args.cc),indent=2)+'\n')
