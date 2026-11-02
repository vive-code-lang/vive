"""Build the original installed PCX codecs, their registered client and held-object controls."""
from pathlib import Path
import json
import os
import shlex
import shutil
import subprocess
import sys
from time import perf_counter_ns

HERE=Path(__file__).resolve().parent
FLAGS=['--disable-autodetect','--disable-everything','--disable-debug','--disable-doc','--disable-ffplay',
       '--enable-protocol=file,pipe','--enable-filter=format,scale',
       '--enable-muxer=image2,image2pipe,crc,framecrc,rawvideo,framemd5,null',
       '--enable-demuxer=image2,image2pipe,rawvideo,image_pcx_pipe,image_bmp_pipe',
       '--enable-decoder=pcx,pgmyuv,rawvideo,bmp','--enable-encoder=pcx,rawvideo,bmp','--enable-parser=bmp']


def provider(tree,core,native,out,cc):
    os.environ['VIVE_STDLIB']=str(tree/'core/std')
    sys.path.insert(0,str(tree/'ports/ffmpeg'))
    from pcx.build import library as pcx
    from bmp.build import library as bmp
    pcx(out,native,cc,core/'runtime')
    bmp(out/'bmp',core,native,cc)


def make_command(sdk,target):
    recipe=subprocess.check_output(['make','-snB','V=1',target],cwd=sdk,text=True)
    return next(shlex.split(line) for line in recipe.splitlines() if f' -o {target} ' in line)


def installed_flags(prefix):
    env={**os.environ,'PKG_CONFIG_PATH':str(prefix/'lib/pkgconfig')}
    return shlex.split(subprocess.check_output(['pkg-config','--static','--cflags','--libs','libavcodec','libavutil'],
                                               env=env,text=True))


def client(root,cc,base,objects,log):
    prefix=base/'prefix'
    flags=installed_flags(prefix)
    subprocess.run([cc,'-O2',HERE/'registered.c','-Wl,--wrap=av_malloc',*objects,*flags,'-o',root/'observer'],
                   cwd=base/'sdk',stdout=log,stderr=subprocess.STDOUT,check=True)


def link(root,cc,base,objects,log):
    command=make_command(base/'sdk','ffmpeg_g')
    command[command.index('-o')+1]=str(root/'ffmpeg')
    command[1:1]=[str(path) for path in objects]
    subprocess.run(command,cwd=base/'sdk',stdout=log,stderr=subprocess.STDOUT,check=True)
    subprocess.run(['strip',root/'ffmpeg'],check=True)
    client(root,cc,base,objects,log)


def repaired_objects(stock,root,log):
    folder=root/'corrected';folder.mkdir(exist_ok=True)
    for name in ('pcx','pcxenc'):
        to=folder/'libavcodec'/f'{name}.c';to.parent.mkdir(exist_ok=True)
        shutil.copyfile(stock/'src/libavcodec'/to.name,to)
    for patch in ('fix-pristine.patch','repair-registration.patch'):
        subprocess.run(['git','apply',HERE/patch],cwd=folder,check=True,
                       env={**os.environ,'GIT_CEILING_DIRECTORIES':str(folder.parent)})
    objects=[]
    for name in ('pcx','pcxenc'):
        obj=root/f'{name}.o';target=f'libavcodec/{name}.o'
        command=make_command(stock/'sdk',target)
        command[1:1]=['-I'+str(stock/'src/libavcodec')]
        command[command.index('-o')+1]=str(obj)
        if '-MF' in command:
            command[command.index('-MF')+1]=str(obj.with_suffix('.d'))
        command[-1]=str(folder/'libavcodec'/f'{name}.c')
        subprocess.run(command,cwd=stock/'sdk',stdout=log,stderr=subprocess.STDOUT,check=True)
        objects.append(obj)
    return objects


def installation(study,args,origin,arm,root,archive,log):
    from benchmarks.studies.ffmpeg.reservation_products.upstream import source
    stock=arm=='stock'
    tree=study.source(args.sources,arm) if not stock else None
    port=tree/'ports/ffmpeg' if tree else None
    patches=[] if stock else [port/'pcx/ffmpeg.patch',port/'bmp/ffmpeg.patch']
    src=source(archive,root/'src',patches)
    sdk,prefix=root/'sdk',root/'prefix'
    sdk.mkdir(exist_ok=True)
    options=[*FLAGS,'--cc='+args.cc,'--prefix='+str(prefix)]
    if not stock:
        library=root/'provider'
        subprocess.run([sys.executable,HERE/'build.py',tree,args.core,args.native_c,library,args.cc],
                       stdout=log,stderr=subprocess.STDOUT,check=True)
        options+=['--enable-libvive-pcx','--enable-libvive-bmp',
                  '--extra-cflags=-I'+str(library/'include')+' -I'+str(library/'bmp'),
                  '--extra-ldflags=-L'+str(library)+' -L'+str(library/'bmp')]
    if not (sdk/'ffbuild/config.mak').exists():
        subprocess.run([src/'configure',*options],cwd=sdk,stdout=log,stderr=subprocess.STDOUT,check=True)
    subprocess.run(['make','-j'+str(args.jobs),'install','tests/videogen'],cwd=sdk,
                   stdout=log,stderr=subprocess.STDOUT,check=True)
    if not stock:
        for lib in (library/'libvive_pcx.a',library/'bmp/libvive_bmp.a'):
            shutil.copyfile(lib,prefix/'lib'/lib.name)
    shutil.copy2(prefix/'bin/ffmpeg',root/'ffmpeg')
    if stock:
        shutil.copy2(sdk/'tests/videogen',root/'videogen')
    client(root,args.cc,root,[],log)


def prepare(study,args):
    base=study.output(args.cache)
    selected=set(args.arm or ('git',))
    for origin in ('git','official'):
        wanted={arm for arm in ('stock','tuned','driver','original','fixed-c','matched-prior')
                if origin in selected or f'{origin}-{arm}' in selected}
        if not wanted:
            continue
        if 'fixed-c' in wanted:
            wanted.add('stock')
        if 'matched-prior' in wanted:
            wanted.update(('tuned','driver'))
        archive=args.archive if origin=='git' else args.tools['official-archive']
        for arm in ('stock','driver','tuned','original','fixed-c','matched-prior'):
            if arm not in wanted:
                continue
            root=base/origin/arm;root.mkdir(parents=True,exist_ok=True)
            receipt=root/'registered.json'
            if receipt.exists():
                continue
            start=perf_counter_ns()
            with (root/'build.log').open('w') as log:
                if arm=='fixed-c':
                    stock=base/origin/'stock'
                    link(root,args.cc,stock,repaired_objects(stock,root,log),log)
                elif arm=='matched-prior':
                    prior=base/origin/'tuned'
                    objects=[prior/'sdk/libavcodec/pcx.o',prior/'sdk/libavcodec/pcxenc.o',
                             prior/'provider/libvive_pcx.a']
                    link(root,args.cc,base/origin/'driver',objects,log)
                else:
                    installation(study,args,origin,arm,root,archive,log)
            metadata={'profile':'pcx-'+origin+'-'+arm,'ffmpeg_revision':study.manifest['ffmpeg_revision'],
                      'origin':origin,'archive':str(archive),'cc':args.cc,'cold_build_ns':perf_counter_ns()-start,
                      'core_revision':(args.core.parent/'revision').read_text().strip()
                                      if (args.core.parent/'revision').is_file() else None,
                      'port_base':study.manifest['source_revisions'].get('tuned' if arm=='matched-prior' else arm),
                      'held_objects':arm=='matched-prior'}
            receipt.write_text(json.dumps(metadata,indent=2)+'\n')
            print(origin,arm,root,flush=True)


if __name__=='__main__':
    tree,core,native,out,cc=sys.argv[1:]
    provider(Path(tree),Path(core),Path(native),Path(out),cc)
