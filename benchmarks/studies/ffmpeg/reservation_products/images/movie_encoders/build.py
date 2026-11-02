"""Build the original QuickTime SMC or RPZA checked encoder into FFmpeg 8.1.1."""
from pathlib import Path
import os
import shutil
import sys

from reservation_products.images.download import fetch
from reservation_products.sdk import command, configured, registered_units, link_tool

HERE = Path(__file__).resolve().parent
FLAGS = ['--disable-everything','--disable-doc','--disable-debug','--disable-autodetect','--disable-ffplay',
         '--disable-x86asm','--enable-pic','--enable-protocol=file,pipe','--enable-demuxer=mov,rawvideo',
         '--enable-muxer=mov,data,rawvideo','--enable-decoder=smc,rpza,rawvideo','--enable-encoder=smc,rpza,rawvideo',
         '--enable-filter=scale,format']


def build(study,args):
    name = study.manifest['codec']
    project = study.source(args.sources,'checked')
    source = project/'ports/ffmpeg'/(name+'_encoder')
    output = study.output(args.cache)
    vendor = output/'provider'
    vendor.mkdir(parents=True,exist_ok=True)
    command([sys.executable,HERE.parent/'avi_codecs/provider.py',name+'_encoder',project,vendor,args.native_c,args.cc],
            project/'core',output/'provider.log',os.environ | {'VIVE_STDLIB':str(project/'core/std')})
    sdks = {}
    for arm in args.arm or study.manifest['arms']:
        origin,role = arm.split('-')
        if origin not in sdks:
            archive = args.archive if origin=='git' else args.tools.get('release') or fetch(args.cache/'ffmpeg-8.1.1.tar.xz',
                         'https://ffmpeg.org/releases/ffmpeg-8.1.1.tar.xz')
            sdks[origin] = configured(args.cache/'historical/registered-quicktime-sdk'/origin,archive,args.cc,FLAGS,args.jobs)
        upstream,sdk = sdks[origin]
        actor = output/arm
        actor.mkdir(parents=True,exist_ok=True)
        objects,archives = [],[]
        if role=='checked':
            objects = registered_units(sdk,upstream,actor,['libavcodec/'+name+'enc'],[source/'ffmpeg.patch'],
                                       ['-I'+str(vendor),'-DCONFIG_LIBVIVE_'+name.upper()+'_ENCODER=1'])
            archives = [vendor/('libvive_'+name+'_encoder.a')]
        link_tool(sdk,'ffmpeg',actor/'ffmpeg',objects,archives,actor/'build.log')
        if study.manifest.get('guest_symbol'):
            link_tool(sdk,'ffmpeg',actor/'profile-ffmpeg',objects,archives,actor/'build.log',symbols=True)
        shutil.copy2(sdk/'ffprobe',actor/'ffprobe')
