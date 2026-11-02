"""Build the seven source providers into the original FFmpeg decoder/parser units."""
from pathlib import Path
import os
import shutil
import subprocess
import sys

from reservation_products.sdk import command, compile_unit, configured, link_tool
from reservation_products.images.issuer import exporter
from reservation_products.images.linked_client import link
from .native_control import transform

LEAVES = [('pnm/decoder','pnm_decode'),('pam','pam'),('pam/decoder','pam_decode'),
          ('pnm/pgmyuv/decoder','pgmyuv_decode'),('pnm/pfm/decoder','pfm_decode'),('pnm/phm/decoder','phm_decode')]
UNITS = ('pnm','pnmdec','pnm_parser')


def checked_provider(study, args, project, output):
    core, port = project/'core', project/'ports/ffmpeg'
    native = exporter(args, study.manifest['original_core'])
    provider = output/'provider'
    provider.mkdir(exist_ok=True)
    env = os.environ | {'VIVE_STDLIB':str(core/'std')}
    command([sys.executable,study.directory/'providers.py',port,provider,native,args.cc],core,output/'providers.log',env)
    return provider


def registrations(study, upstream, sdk, port, mode, provider, actor, log):
    if mode == 'stock':
        return [], []
    overlay = actor/'overlay'
    folder = overlay/'libavcodec'
    folder.mkdir(parents=True,exist_ok=True)
    for file in ('pnm.c','pnmdec.c','pnm_parser.c','pnm.h'):
        shutil.copy2(upstream/'libavcodec'/file,folder/file)
    if mode == 'c':
        units, archives = ('pnmdec','pnm_parser'), []
        for name in units:
            file = folder/(name+'.c')
            file.write_text(transform(name,file.read_text()))
        flags = ['-I'+str(study.directory)]
    else:
        units = UNITS
        roles = [*LEAVES,('pnm/controller','netpbm')]
        included = ['--include=libavcodec/'+file for file in ('pnm.c','pnmdec.c','pnm_parser.c','pnm.h')]
        env = os.environ | {'GIT_CEILING_DIRECTORIES':str(overlay.parent)}
        for name, _ in roles:
            command(['git','apply',*included,port/name/'ffmpeg.patch'],overlay,log,env)
        flags = ['-I'+str(provider), *['-DCONFIG_LIBVIVE_'+tag.upper()+'=1' for _,tag in roles]]
        archives = [provider/('libvive_'+tag+'.a') for _,tag in roles]
    objects = []
    for unit in units:
        obj = actor/(unit+'.o')
        compile_unit(sdk,upstream,overlay,'libavcodec/'+unit,obj,flags,log)
        objects.append(obj)
    return objects, archives


def build_products(study, args):
    from reservation_products.images.download import fetch
    project = study.source(args.sources,'port')
    port, output = project/'ports/ffmpeg',study.output(args.cache)
    arms = args.arm or list(study.manifest['arms'])
    provider = checked_provider(study,args,project,output) if any(a.endswith('-vive') for a in arms) else None
    inputs = output/'fixtures'
    inputs.mkdir(exist_ok=True)
    media = args.inputs.get('media')
    lena = args.inputs.get('lena') or (media/'fate-lena.ppm' if media else None)
    if lena:
        shutil.copy2(lena,inputs/'fate-lena.ppm')
    else:
        fetch(inputs/'fate-lena.ppm','https://fate-suite.ffmpeg.org/lena.pnm')
    builds = {}
    for arm in arms:
        origin,mode = arm.split('-')
        if origin not in builds:
            archive = args.archive if origin=='git' else args.tools.get('release') or fetch(args.cache/'ffmpeg-8.1.1.tar.xz',
                              'https://ffmpeg.org/releases/ffmpeg-8.1.1.tar.xz')
            builds[origin] = configured(output/'sdk'/origin,archive,args.cc,study.manifest['configure'],args.jobs)
        upstream,sdk = builds[origin]
        actor = output/arm
        actor.mkdir(exist_ok=True)
        log = actor/'build.log'
        objects,archives = registrations(study,upstream,sdk,port,mode,provider,actor,log)
        link_tool(sdk,'ffmpeg',actor/'ffmpeg',objects,archives,log)
        link(project,sdk,study.directory/'bench.c',actor/'bench',log,objects,archives,('-O2',))
        if not (inputs/'vsynth-yuv.pgmyuv').is_file():
            command(['make','tests/vsynth1/00.pgm'],sdk,log)
            shutil.copy2(sdk/'tests/vsynth1/00.pgm',inputs/'vsynth-yuv.pgmyuv')
