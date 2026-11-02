"""Rebuild the registered image codecs from the retained source and FFmpeg release."""
import json
import os
from pathlib import Path
import shlex
import shutil
import subprocess
import sys
import tarfile
from urllib.request import urlretrieve

from reservation_products.sdk import command


def provider(study,args,project,target):
    from reservation_products.images.issuer import exporter
    native = exporter(args,study.manifest['original_core'])
    env = os.environ | dict(PYTHONPATH=str(project/'ports/ffmpeg'), VIVE_STDLIB=str(project/'core/std'))
    script = ('from '+study.manifest['port']+'.build import library; from pathlib import Path; import sys; '
              'library(Path(sys.argv[1]), Path(sys.argv[2]), sys.argv[3], Path(sys.argv[4]))')
    command([sys.executable,'-c',script,target,native,args.cc,project/'core/runtime'],
            project/'core',target/'build.log',env)


def prepare_media(study,args,out):
    if study.id=='xwd':
        return
    folder=out/'media';folder.mkdir(exist_ok=True)
    for name,url in study.manifest['fixtures'].items():
        dest=folder/name
        if dest.is_file():
            continue
        if 'media' in args.inputs:
            shutil.copyfile(args.inputs['media']/name,dest)
        else:
            urlretrieve(url,dest)


def build(study,args):
    project=study.source(args.sources,'port');out=study.output(args.cache)
    prepare_media(study,args,out)
    for arm in args.arm or study.manifest['arms']:
        product(study,args,project,out/arm,arm,matched_xwd=study.id=='xwd')


def product(study,args,project,dest,arm,issued=None,revision=None,matched_xwd=False):
    dest.mkdir(parents=True,exist_ok=True)
    log=dest/'build.log';src=dest/'upstream';prefix=dest/'prefix';builddir=dest/'build'
    if not src.exists():
        with tarfile.open(args.archive) as archive:
            top=archive.getmembers()[0].name.split('/')[0]
            archive.extractall(dest,filter='data')
        (dest/top).rename(src)
        patch='ffmpeg.patch' if arm=='checked' else 'native-fixes.patch' if arm=='repaired' else None
        if patch:
            command(['git','apply',project/'ports/ffmpeg'/study.manifest['port']/patch],src,log,
                    os.environ|dict(GIT_CEILING_DIRECTORIES=str(src.parent)))
    options=[*study.manifest['configure'],'--cc='+args.cc,'--prefix='+str(prefix)]
    if arm=='checked':
        prov=issued or dest/'provider'
        if issued is None:
            prov.mkdir(exist_ok=True);provider(study,args,project,prov)
        options.extend([study.manifest['feature'],'--extra-cflags=-I'+str(prov/'include'),'--extra-ldflags=-L'+str(prov)])
    builddir.mkdir(exist_ok=True)
    if not (builddir/'config.h').is_file():
        command([src/'configure',*options],builddir,log)
    command(['make','-j'+str(args.jobs),'install'],builddir,log)
    if matched_xwd:
        dry=subprocess.check_output(['make','--no-print-directory','-snW','fftools/ffmpeg.o','V=1','ffmpeg_g'],cwd=builddir,text=True)
        argv=shlex.split(next(line for line in dry.splitlines() if ' -o ffmpeg_g ' in line))
        argv[argv.index('-o')+1]=str(dest/'ffmpeg')
        argv[1:1]=['libavcodec/xwddec.o','libavcodec/xwdenc.o']
        command(argv,builddir,log)
        command(['strip',dest/'ffmpeg'],builddir,log)
    else:
        shutil.copy2(prefix/'bin/ffmpeg',dest/'ffmpeg')
    env=os.environ|dict(PKG_CONFIG_PATH=str(prefix/'lib/pkgconfig'))
    flags=shlex.split(subprocess.check_output(['pkg-config','--static','--cflags','--libs','libavcodec','libavutil'],env=env,text=True))
    command([args.cc,'-O3',study.directory/'bench.c',*(['-L'+str(prov)] if arm=='checked' else []),*flags,'-o',dest/'bench'],builddir,log,env)
    (dest/'registered.json').write_text(json.dumps(dict(ffmpeg_revision='n8.1.1',port_base=revision or study.manifest['sources']['port']['revision'],
        profile=arm,core_revision=study.manifest['original_core'] if 'exporter' not in args.tools else str(args.tools['exporter'])),indent=2)+'\n')
