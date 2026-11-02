"""Build one FFmpeg stock graph and one registered graph with two matched Core providers."""
import argparse
import json
import os
from pathlib import Path
import shlex
import shutil
import subprocess
import tarfile
import urllib.request

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
PORT = ROOT / 'ports/ffmpeg/upstream'
COST = ROOT / 'core/bench/ieee/cost'
MEDIA = 'MTV_high_res_320x240_sample_Penguin_Joke_MTV_from_WMV.amv'
URL = 'https://samples.ffmpeg.org/amv/' + MEDIA
FLAGS = ['--disable-doc', '--disable-network', '--disable-autodetect', '--disable-everything',
         '--enable-ffmpeg', '--enable-avfilter', '--enable-swresample', '--enable-protocol=file,pipe',
         '--enable-demuxer=avi,wav,pcm_s16le', '--enable-muxer=wav,pcm_s16le',
         '--enable-decoder=adpcm_ima_amv,pcm_s16le', '--enable-encoder=pcm_s16le',
         '--enable-filter=volume,aresample,abuffer,abuffersink,aformat,anull']

def run(argv, cwd=None, **kwargs):
    return subprocess.run([str(a) for a in argv], cwd=cwd, check=True, **kwargs)

def extract(path, target):
    target.mkdir(parents=True, exist_ok=True)
    with tarfile.open(path) as archive:
        archive.extractall(target, filter='data')

def issuer_sources(archive, target):
    extract(archive, target)
    for source in target.glob('*.vive'):
        source.write_text(source.read_text().replace('import storage\n', ''))

def emit(compiler, source, proc, symbol, dest, before):
    if before:
        # The historical loader selected its storage profile at the entry root.
        entry = source.with_name(source.stem + '-entry.vive')
        entry.write_text(f'import storage\nimport {source.name}\n')
    else:
        entry = source
    with dest.open('w') as f:
        run([compiler, 'export', entry, proc, symbol], stdout=f)

def object_file(cc, src, obj, runtime, extra=()):
    run([cc, '-std=c11', '-O3', '-fPIC', '-I', runtime, *extra, '-c', src, '-o', obj])

def provider(out, name, compiler, runtime, cc):
    arm = out / name
    src = arm / 'source'
    lib = arm / 'lib'
    lib.mkdir(parents=True, exist_ok=True)
    issuer_sources(HERE / 'registered-sources.tar.gz', src)
    volume = arm / 'volume.c'
    emit(compiler, src / 'volume.vive', 'volume_s16le', 'vive_volume_s16le', volume, name=='before')
    object_file(cc, volume, arm / 'volume.o', runtime)
    run(['ar','rcs',lib/'libvive_volume.a',arm/'volume.o'])
    objects = []
    for module, proc in [('fir','swr_fir_s16'),('integer','swr_fir_integer'),('point','swr_point'),('floating','swr_fir_float')]:
        source = arm / (proc + '.c')
        symbol = 'vive_' + proc
        emit(compiler, src/(module+'.vive'), proc, symbol, source, name=='before')
        if module == 'floating':
            for suffix, target in [('portable', []), ('fma3', ['-mfma'])]:
                alt = 'vive_swr_float_' + suffix
                obj = arm / (alt + '.o')
                object_file(cc,source,obj,runtime,[*target,'-D'+symbol+'='+alt])
                objects.append(obj)
            for unit in ['float_dispatch','float_env']:
                obj=arm/(unit+'.o')
                object_file(cc,src/(unit+'.c'),obj,runtime)
                objects.append(obj)
        else:
            obj=arm/(proc+'.o')
            object_file(cc,source,obj,runtime)
            objects.append(obj)
    run(['ar','rcs',lib/'libvive_swr.a',*objects])
    # The direct dispatch cost study had an earlier, independently archived FIR source.
    callback = arm / 'callback'
    issuer_sources(COST/'inputs/fir.tar.gz',callback)
    fir=arm/'direct-fir.c'
    emit(compiler,callback/'floating.vive','swr_fir_float','vive_swr_fir_float',fir,name=='before')
    return arm

def configure(source, build, cc, jobs, extra=()):
    build.mkdir(parents=True, exist_ok=True)
    run([source/'configure',*FLAGS,'--cc='+cc,*extra],cwd=build)
    run(['make',f'-j{jobs}','ffmpeg'],cwd=build)

def volume_client(cc, source, build, arm, provider_lib=None, observed=False):
    config=dict(line.rstrip().split('=',1) for line in (build/'ffbuild/config.mak').read_text().splitlines()
                if '=' in line and not line.startswith('#'))
    libs=['avfilter','swresample','avutil']
    extra=shlex.split(' '.join(config['EXTRALIBS-'+name] for name in libs))
    flags=['-L',provider_lib] if provider_lib else []
    observer=[HERE/'volume_trace.c','-Wl,--wrap=vive_volume_s16le'] if observed else []
    target='volume-observed' if observed else 'volume-api'
    run([cc,'-std=c11','-O3','-I',build,'-I',source,PORT/'volume_api.c',*observer,
         *[build/f'lib{name}/lib{name}.a' for name in libs],*flags,*extra,'-o',arm/target])

def fir_client(cc, stock_source, stock_build, arm, runtime):
    run([cc,'-std=c11','-O3','-march=native','-frounding-math','-ffp-contract=off','-fno-fast-math',
         '-no-pie','-I',COST,'-I',stock_build,'-I',stock_source,'-I',runtime,HERE/'fir_dispatch.c',
         arm/'direct-fir.c',stock_build/'libswresample/libswresample.a',stock_build/'libavutil/libavutil.a',
         '-pthread','-lm','-o',arm/'fir-dispatch'])

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--ffmpeg-source',type=Path,required=True,help='unmodified FFmpeg 8.1.1 source')
    parser.add_argument('--stock-build',type=Path,help='reuse a stock build with the listed components')
    parser.add_argument('--out',type=Path,required=True)
    for arm in ['before','after']:
        parser.add_argument('--'+arm+'-native',type=Path,required=True)
        parser.add_argument('--'+arm+'-runtime',type=Path,required=True)
        parser.add_argument('--'+arm+'-revision',help='Git revision of the supplied Core issuer and runtime')
    parser.add_argument('--cc',default='clang')
    parser.add_argument('--jobs',type=int,default=4)
    parser.add_argument('--fetch-media',action='store_true',help='download the public original movie into the product cache')
    args=parser.parse_args()
    out=args.out.resolve();out.mkdir(parents=True,exist_ok=True)
    source=args.ffmpeg_source.resolve()
    release=(source/'RELEASE').read_text().strip()
    if release!='8.1.1': raise ValueError(f'The original registrations target FFmpeg 8.1.1, got {release}')
    stock=out/'stock'
    stock.mkdir(exist_ok=True)
    stock_build=args.stock_build.resolve() if args.stock_build else out/'build-stock'
    if not args.stock_build: configure(source,stock_build,args.cc,args.jobs)
    shutil.copy2(stock_build/'ffmpeg_g',stock/'ffmpeg-audio')
    volume_client(args.cc,source,stock_build,stock)
    arms={}
    for name in ['before','after']:
        native=getattr(args,name+'_native').resolve()
        runtime=getattr(args,name+'_runtime').resolve()
        arm=provider(out,name,native,runtime,args.cc)
        fir_client(args.cc,source,stock_build,arm,runtime)
        arms[name]={'compiler':str(native),'runtime':str(runtime),'source_revision':getattr(args,name+'_revision')}
    checked_src=out/'source-registered'
    shutil.copytree(source,checked_src,dirs_exist_ok=True,ignore=shutil.ignore_patterns('.git'))
    registered=out/'before/source'
    run(['patch','--batch','--forward','-p1','-i',registered/'ffmpeg.patch'],cwd=checked_src)
    # Both original registrations insert at the same configure list head.
    volume_patch=(PORT/'volume.patch').read_text().replace(
        '+    libvive_volume\n     gmp\n     libaribb24\n     liblensfun\n',
        '+    libvive_volume\n     libvive_swr\n     gmp\n     libaribb24\n')
    run(['patch','--batch','--forward','-p1'],cwd=checked_src,input=volume_patch,text=True)
    active=out/'provider-lib'
    if active.is_symlink(): active.unlink()
    active.symlink_to(out/'before/lib',target_is_directory=True)
    build=out/'build-registered'
    configure(checked_src,build,args.cc,args.jobs,['--enable-version3','--enable-libvive-swr','--enable-libvive-volume',
        '--extra-cflags='+shlex.join(['-I',str(registered),'-I',str(PORT)]),'--extra-ldflags=-L'+str(active)])
    for name in ['before','after']:
        arm=out/name
        if name=='after':
            active.unlink();active.symlink_to(arm/'lib',target_is_directory=True)
            for exe in ['ffmpeg','ffmpeg_g']: (build/exe).unlink()
            run(['make',f'-j{args.jobs}','ffmpeg'],cwd=build)
        shutil.copy2(build/'ffmpeg_g',arm/'ffmpeg-audio')
        volume_client(args.cc,checked_src,build,arm,arm/'lib')
        volume_client(args.cc,checked_src,build,arm,arm/'lib',observed=True)
    if args.fetch_media:
        dest=out/'fixtures'/MEDIA;dest.parent.mkdir(exist_ok=True)
        if not dest.exists():
            partial=dest.with_suffix('.part')
            with urllib.request.urlopen(URL,timeout=60) as response,partial.open('wb') as target:
                shutil.copyfileobj(response,target)
            partial.replace(dest)
    (out/'products.json').write_text(json.dumps({'ffmpeg':'239f2c733de417201d7ad3b3b8b0d9b63285b2b1',
        'upstream_release':release,'volume_source':'adb1d5de43078e714498d20a03d00cf4151dbfae',
        'swr_source':'a04af920b5754f74faad3773d961cdfbf0a34900','compilers':arms,
        'cc':subprocess.check_output([args.cc,'--version'],text=True).splitlines()[0],
        'stock_config':str(stock_build/'ffbuild/config.mak'),'provider_config':str(build/'ffbuild/config.mak')},indent=2)+'\n')

if __name__=='__main__':
    main()
