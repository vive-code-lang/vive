"""Rebuild original, repaired-C and checked registered Alias PIX codec callbacks."""
from pathlib import Path
import os
import shutil
import sys

from reservation_products import studies
from reservation_products.prepare import stage
from reservation_products.sdk import command, compile_unit, configured, link_tool
from reservation_products.images.download import fetch
from reservation_products.images.linked_client import link

HERE = Path(__file__).resolve().parent
FLAGS = ['--disable-everything','--disable-autodetect','--disable-doc','--disable-debug','--disable-ffplay',
         '--disable-x86asm','--enable-pic','--enable-protocol=file,pipe','--enable-demuxer=image2_alias_pix,image2pipe,rawvideo',
         '--enable-muxer=image2pipe,rawvideo','--enable-encoder=alias_pix,rawvideo','--enable-decoder=alias_pix,rawvideo',
         '--enable-filter=format,scale']
UNITS = ('libavcodec/aliaspixdec','libavcodec/aliaspixenc')


def source_for(study, original, role, cache):
    if role not in ('generic','local'):
        return original
    project = study.output(cache)/(role+'-source')
    if not project.is_dir():
        shutil.copytree(original,project)
        command(['git','apply',study.directory/(role+'.patch')],project,study.output(cache)/'build.log',
                os.environ | {'GIT_CEILING_DIRECTORIES':str(project.parent)})
    return project


def build(study, args):
    foundation = studies()['alias-pix']
    stage(foundation,args.repo,args.sources)
    original = foundation.source(args.sources,'port')
    sdks,providers = {},{}
    for arm in args.arm or study.manifest['arms']:
        origin,role = arm.split('-',1)
        if origin not in sdks:
            archive = args.archive if origin=='git' else args.tools.get('release') or fetch(args.cache/'ffmpeg-8.1.1.tar.xz',
                         'https://ffmpeg.org/releases/ffmpeg-8.1.1.tar.xz')
            sdks[origin] = configured(foundation.output(args.cache)/'sdk'/origin,archive,args.cc,FLAGS,args.jobs)
        upstream,sdk = sdks[origin]
        actor = study.output(args.cache)/arm
        actor.mkdir(exist_ok=True,parents=True)
        log = actor/'build.log'
        project = source_for(study,original,role,args.cache)
        port = project/'ports/ffmpeg/alias_pix'
        flags,objects,archives = [],[],[]
        if role!='stock':
            overlay = actor/'overlay'
            (overlay/'libavcodec').mkdir(parents=True,exist_ok=True)
            for unit in UNITS:
                shutil.copy2(upstream/(unit+'.c'),overlay/(unit+'.c'))
            env = os.environ | {'GIT_CEILING_DIRECTORIES':str(overlay.parent)}
            include = ['--include='+u+'.c' for u in UNITS]
            command(['git','apply',*include,port/'native.patch'],overlay,log,env)
            if role!='native':
                if role not in providers:
                    provider = study.output(args.cache)/'providers'/role
                    provider.mkdir(exist_ok=True,parents=True)
                    command([sys.executable,HERE.parent/'codec_provider.py','alias_pix',project,provider,args.native_c,args.cc],
                            project/'core',log,os.environ | {'VIVE_STDLIB':str(project/'core/std')})
                    providers[role] = provider
                vendor = providers[role]
                command(['git','apply',*include,port/'ffmpeg.patch'],overlay,log,env)
                flags = ['-I'+str(vendor/'include'),'-DCONFIG_LIBVIVE_ALIAS_PIX=1']
                archives = [vendor/'libvive_alias_pix.a']
            for unit in UNITS:
                obj = actor/(Path(unit).name+'.o')
                compile_unit(sdk,upstream,overlay,unit,obj,flags,log)
                objects.append(obj)
        link_tool(sdk,'ffmpeg',actor/'ffmpeg',objects,archives,log)
        link(project,sdk,HERE/'held.c',actor/'held',log,objects,archives,('-std=c17','-O2','-Wl,--wrap=av_fast_padded_malloc'))
