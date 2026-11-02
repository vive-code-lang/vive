"""Compile each rawenc translation unit and link the original registered AVCodec clock."""
from pathlib import Path
import os
import shutil
import subprocess
import sys

from reservation_products import studies
from reservation_products.prepare import stage
from reservation_products.sdk import command, compile_unit, configured, link_tool
from reservation_products.images.download import fetch
from reservation_products.images.linked_client import link

HERE = Path(__file__).resolve().parent
FLAGS = ['--disable-everything','--disable-doc','--disable-debug','--disable-autodetect','--disable-ffplay',
         '--disable-x86asm','--enable-pic','--enable-protocol=file,pipe','--enable-demuxer=avi,rawvideo',
         '--enable-decoder=r210,rawvideo','--enable-encoder=rawvideo','--enable-muxer=rawvideo',
         '--enable-filter=scale,format','--enable-ffmpeg','--enable-ffprobe']


def source_for(study, foundation, args, role):
    if role == 'row-at-a-time':
        project = study.output(args.cache)/'row-at-a-time-source'
        if not project.is_dir():
            shutil.copytree(foundation.source(args.sources,'rows'),project)
            command(['git','apply',study.directory/'row-at-a-time.patch'],project,study.output(args.cache)/'build.log',
                    os.environ | {'GIT_CEILING_DIRECTORIES':str(project.parent)})
        return project
    source_study = study if role in study.manifest['sources'] else foundation
    return source_study.source(args.sources,role)


def build(study, args):
    foundation = studies()['rawvideo-encoder']
    stage(foundation,args.repo,args.sources)
    root = foundation.output(args.cache)
    root.mkdir(exist_ok=True,parents=True)
    frames = root/'frames'
    frames.mkdir(exist_ok=True)
    restored = args.inputs.get('frames')
    film = None if restored else args.inputs.get('r210') or fetch(args.cache/'historical/samples/r210/r210.avi',
                                            'https://fate-suite.ffmpeg.org/r210/r210.avi')
    sdks, providers = {}, {}
    for arm in args.arm or study.manifest['arms']:
        origin, role = arm.split('-',1)
        if origin not in sdks:
            archive = args.archive if origin=='git' else args.tools.get('release') or fetch(args.cache/'ffmpeg-8.1.1.tar.xz',
                              'https://ffmpeg.org/releases/ffmpeg-8.1.1.tar.xz')
            sdks[origin] = configured(root/'sdk'/origin,archive,args.cc,FLAGS,args.jobs)
        upstream,sdk = sdks[origin]
        actor = study.output(args.cache)/arm
        actor.mkdir(exist_ok=True,parents=True)
        log = actor/'build.log'
        project = source_for(study,foundation,args,study.manifest.get('stock_link_source','rows') if role=='stock' else role)
        flags = ['-DCONFIG_LIBVIVE_RAWCODEC='+str(int(role!='stock'))]
        archives = []
        if role != 'stock':
            if role not in providers:
                vendor = study.output(args.cache)/'providers'/role
                vendor.mkdir(exist_ok=True,parents=True)
                env = os.environ | {'VIVE_STDLIB':str(project/'core/std')}
                command([sys.executable,HERE.parent/'codec_provider.py','rawcodec',project,vendor,args.native_c,args.cc],project/'core',log,env)
                providers[role] = vendor
            vendor = providers[role]
            flags += ['-I'+str(vendor)]
            archives = [vendor/'libvive_rawcodec.a']
        # Both original actors use the same packet allocation and validation boundary.
        overlay = actor/'overlay'
        (overlay/'libavcodec').mkdir(exist_ok=True,parents=True)
        for unit in ('rawenc.c','encode.c','encode.h'):
            shutil.copy2(upstream/'libavcodec'/unit,overlay/'libavcodec'/unit)
        for patch in ('encode_buffer/ffmpeg.patch','rawcodec/ffmpeg.patch'):
            command(['git','apply','--include=libavcodec/*',project/'ports/ffmpeg'/patch],overlay,log,
                    os.environ | {'GIT_CEILING_DIRECTORIES':str(overlay.parent)})
        objects = []
        for unit in ('rawenc','encode'):
            obj = actor/(unit+'.o')
            compile_unit(sdk,upstream,overlay,'libavcodec/'+unit,obj,flags,log)
            objects.append(obj)
        if study.manifest.get('guest_callback'):
            client = study.source(args.sources,'qualification')/'ports/ffmpeg/results/rawcodec/actor.c'
            link(project,sdk,client,actor/'refusal',log,objects,archives,('-O2',))
            link_tool(sdk,'ffmpeg',actor/'ffmpeg',objects,archives,log)
            marked = actor/'marked-rawenc.o'
            command(['objcopy','--redefine-sym','raw_encode=observed_rawvideo_encode',objects[0],marked],actor,log)
            link_tool(sdk,'ffmpeg',actor/'profile-ffmpeg',[marked,*objects[1:]],archives,log,symbols=True)
            continue
        link(project,sdk,HERE/'clock.c',actor/'clock',log,objects,archives,('-O2',))
        for case in foundation.manifest['cases']:
            raw = frames/(case['name']+'.raw')
            if not raw.is_file() and restored:
                shutil.copy2(restored/raw.name,raw)
            elif not raw.is_file():
                command([sdk/'ffmpeg','-nostdin','-v','error','-filter_threads','1','-threads','1','-i',film,
                         '-map','0:v:0','-vf',f"scale={case['width']}:{case['height']}",'-pix_fmt',case['format'],
                         '-c:v','rawvideo','-threads','1','-frames:v','3','-f','rawvideo','-y',raw],actor,log)
