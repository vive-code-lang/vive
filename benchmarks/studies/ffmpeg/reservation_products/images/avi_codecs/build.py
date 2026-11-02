"""Link the original registered AVI decoders and their full-film residents."""
from pathlib import Path
import importlib.util
import os
import shutil
import sys

from reservation_products import studies
from reservation_products.sdk import command, compile_unit, configured, link_tool
from reservation_products.images.download import fetch
from reservation_products.images.linked_client import link

HERE = Path(__file__).resolve().parent
FLAGS = ['--disable-everything','--disable-autodetect','--disable-doc','--disable-debug','--disable-ffplay',
         '--disable-x86asm','--enable-pic','--enable-protocol=file,pipe','--enable-demuxer=avi',
         '--enable-decoder=loco,vcr1,rawvideo','--enable-encoder=rawvideo','--enable-muxer=rawvideo',
         '--enable-filter=scale,format']


def build(study, args):
    name = study.manifest['codec']
    receiver = studies()[study.manifest.get('receiver_source',study.id)].directory
    providers,sdks = {},{}
    for arm in args.arm or study.manifest['arms']:
        origin,role = arm.split('-',1)
        if origin not in sdks:
            archive = args.archive if origin=='git' else args.tools.get('release') or fetch(args.cache/'ffmpeg-8.1.1.tar.xz',
                         'https://ffmpeg.org/releases/ffmpeg-8.1.1.tar.xz')
            sdks[origin] = configured(args.cache/'historical/registered-avi-sdk'/origin,archive,args.cc,FLAGS,args.jobs)
        upstream,sdk = sdks[origin]
        actor = study.output(args.cache)/arm
        actor.mkdir(parents=True,exist_ok=True)
        log = actor/'build.log'
        source_role = study.manifest['stock_link_source'] if role=='stock' else study.manifest.get('source_roles',{}).get(role,role)
        project = study.source(args.sources,source_role)
        objects,archives = [],[]
        if role != 'stock':
            if role not in providers:
                vendor = study.output(args.cache)/'providers'/role
                vendor.mkdir(parents=True,exist_ok=True)
                command([sys.executable,HERE/'provider.py',name,project,vendor,args.native_c,args.cc],project/'core',log,
                        os.environ | {'VIVE_STDLIB':str(project/'core/std')})
                if role in study.manifest.get('vector_controls',[]):
                    spec = importlib.util.spec_from_file_location('vcr1_vector_control',study.directory/'lower.py')
                    lowering = importlib.util.module_from_spec(spec)
                    spec.loader.exec_module(lowering)
                    lowering.lower(role,project,vendor,args.cc,log)
                providers[role] = vendor
            vendor = providers[role]
            unit = 'libavcodec/'+name
            overlay = actor/'overlay'
            (overlay/'libavcodec').mkdir(parents=True,exist_ok=True)
            shutil.copy2(upstream/(unit+'.c'),overlay/(unit+'.c'))
            command(['git','apply','--include='+unit+'.c',project/'ports/ffmpeg'/name/'ffmpeg.patch'],overlay,log,
                    os.environ | {'GIT_CEILING_DIRECTORIES':str(overlay.parent)})
            obj = actor/(name+'.o')
            compile_unit(sdk,upstream,overlay,unit,obj,['-I'+str(vendor),'-DCONFIG_LIBVIVE_'+name.upper()+'=1'],log)
            objects,archives = [obj],[vendor/('libvive_'+name+'.a')]
        link_tool(sdk,'ffmpeg',actor/'ffmpeg',objects,archives,log)
        shutil.copy2(sdk/'ffprobe',actor/'ffprobe')
        link(project,sdk,receiver/'resident.c',actor/'profile-resident',log,objects,archives,('-O2',))
        command(['strip','-o',actor/'resident',actor/'profile-resident'],actor,log)
