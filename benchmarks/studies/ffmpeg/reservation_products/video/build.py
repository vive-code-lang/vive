# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Build stock FFmpeg once and relink its real codec registrations for each video product."""
import fcntl
import json
from pathlib import Path
import shlex
import shutil
import subprocess
import sys
import tempfile

from benchmarks.source_patches import apply_patch, source_cache
from .provider import module_name

HERE = Path(__file__).resolve().parent
REVISIONS = {'before':'b5df8260c36f9208b1617c1a51c9fc84aace0bed',
             'after':'c6014b6e7f871be52ec9aa92c9cd40fdcb63eabd'}
FLAGS = ['--disable-everything','--disable-autodetect','--disable-doc','--disable-debug',
         '--disable-ffplay','--disable-ffprobe','--enable-ffmpeg','--enable-zlib','--enable-version3',
         '--enable-protocol=file,pipe','--enable-demuxer=h264,mov,nut,rawvideo',
         '--enable-decoder=h264,prores,rawvideo','--enable-parser=h264',
         '--enable-encoder=rawvideo,prores,prores_aw,prores_ks',
         '--enable-muxer=framecrc,rawvideo,null,mov,nut,h264','--enable-bsf=h264_mp4toannexb',
         '--enable-filter=scale,format,null,buffer,buffersink','--enable-swscale']


def call(argv, cwd=None):
    subprocess.run(argv, cwd=cwd, check=True)


def base(args,expanded=False,extra_flags=(),profile=None):
    name='video-'+profile+'-base' if extra_flags else 'video-expanded-base' if expanded else 'video-base'
    directory=args.cache/'historical'/name
    directory.mkdir(parents=True, exist_ok=True)
    source = args.tools.get('ffmpeg-source', directory / 'source')
    build = directory/'build' if extra_flags else args.tools.get('ffmpeg-extra-build' if expanded else 'ffmpeg-build', directory/'build')
    with (directory / 'build.lock').open('w') as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        if not (source / 'configure').is_file():
            source.mkdir(parents=True, exist_ok=True)
            call(['tar','-xf',args.archive,'--strip-components=1','-C',source])
        if not (build / 'ffmpeg').is_file():
            build.mkdir(parents=True, exist_ok=True)
            extra=['--enable-decoder=dnxhd,v210,v210x,vp6,vp6f,vp6a,vp9','--enable-encoder=dnxhd,v210','--enable-demuxer=dnxhd,v210,v210x,avi,flv,ea','--enable-muxer=dnxhd,avi','--enable-parser=dnxhd,prores,vp9'] if expanded else []
            call([source / 'configure','--cc='+args.cc,*FLAGS,*extra,*extra_flags],build)
            call(['make',f'-j{args.jobs}','ffmpeg'],build)
    return source,build


def toolchain(args,arm):
    core=args.tools.get(arm+'-core')
    if core is None:
        tree=args.cache/'historical/video-issuers'/REVISIONS[arm]
        core=tree/'core'
        if not (core/'.lake/build/bin/nativeC').is_file():
            tree.mkdir(parents=True,exist_ok=True)
            roots=subprocess.check_output(['git','-C',args.repo,'ls-tree','--name-only',REVISIONS[arm]+':core'],text=True).splitlines()
            files=['core/'+f for f in roots if f.endswith('.lean') or f in ('Vive','std','runtime','lakefile.toml','lake-manifest.json','lean-toolchain')]
            with tempfile.TemporaryFile() as archive:
                subprocess.run(['git','-C',args.repo,'archive',REVISIONS[arm],*files],stdout=archive,check=True)
                archive.seek(0);subprocess.run(['tar','-x','-C',tree],stdin=archive,check=True)
            call([str(args.tools.get('lake','lake')),'build','nativeC'],core)
    return core/'.lake/build/bin/nativeC',args.tools.get(arm+'-sdk',core)


def recipe(build,target,dependency):
    text=subprocess.check_output(['make','-snW',dependency,'V=1',target],cwd=build,text=True)
    [argv]=[shlex.split(line) for line in text.splitlines() if ' -o '+target+' ' in line]
    return argv


def compile_unit(build,source,name,unit,output,includes,defines=(),library='libavcodec'):
    target=library+'/'+name+'.o';original='src/'+library+'/'+name+'.c'
    argv=recipe(build,target,original)
    argv[next(i for i,a in enumerate(argv) if a.endswith('/'+library+'/'+name+'.c'))]=str(unit)
    argv[1:1]=['-I'+str(source/library),*['-I'+str(x) for x in includes],
               *['-D'+(x if '=' in x else x+'=1') for x in defines]]
    if 'CONFIG_LIBVIVE_DNXHD' in defines and (name=='dnxhdenc' or library=='libavformat'):
        argv[1:1]=['-I'+str(source/'libavcodec'),'-include',str(includes[0]/'dnxhddata.h')]
    for flag,path in [('-o',output),('-MT',output),('-MF',output.with_suffix('.d'))]:
        if flag in argv:argv[argv.index(flag)+1]=str(path)
    call(argv,build)


def link(build,base_argv,objects,libraries,output,client=None):
    argv=list(base_argv)
    if client is not None:
        argv=[a for a in argv if not (a.startswith('fftools/') and a.endswith('.o'))]
        argv.insert(1,str(client))
    index=next(i for i,a in enumerate(argv) if a in ('-lavcodec','libavcodec/libavcodec.a'))
    argv[index+1:index+1]=list(map(str,libraries))
    first=next(i for i,a in enumerate(argv) if a in ('-lavdevice','-lavfilter','-lavformat','-lavcodec','libavdevice/libavdevice.a','libavfilter/libavfilter.a','libavformat/libavformat.a','libavcodec/libavcodec.a'))
    argv[first:first]=list(map(str,objects))
    argv[argv.index('-o')+1]=str(output)
    call(argv,build)


def member_patches(study, sources, arm):
    spec = study.manifest
    source = study.source(sources, spec.get('arm_sources', {}).get(arm, 'port'))
    targets = ['--include=libavcodec/' + name + '.c' for name in spec['codec_objects']]
    headers = ['--include=libavcodec/' + name for name in spec.get('codec_headers', [])]
    flags = [*targets, *headers, *['--include=libavformat/' + name + '.c' for name in spec.get('format_objects', [])]]
    checked = spec.get('arm_issuers', {}).get(arm, arm) in REVISIONS
    if study.id == 'h264-deblock':
        yield study.directory/'consumer.patch', targets
    if arm != 'stock':
        for name in spec.get('upstream_repairs', []):
            yield source/name, flags
    for name in spec.get('arm_packages', {}).get(arm, spec['packages']):
        package = source/'ports/ffmpeg'/module_name(name).replace('.', '/')
        if arm != 'stock':
            for patch in sorted(package.glob('native*.patch')):
                yield patch, flags
        if checked:
            yield package/'ffmpeg.patch', flags
    if arm == 'repaired':
        yield study.directory/spec.get('repaired_patch','consumer-repaired.patch'), [*targets, *headers]


def product_directory(study, sources, dest):
    probes = ((dest/'source', patch, *flags) for patch, flags in member_patches(study, sources, dest.name)
              if patch.is_file() and patch.stat().st_size)
    return source_cache(dest, 'registered', probes)


def build(study,args):
    upstream,compiled=base(args,study.manifest.get('expanded_upstream',False),study.manifest.get('extra_upstream_flags',()),study.manifest.get('upstream_profile',study.id));linker=recipe(compiled,'ffmpeg_g','libavcodec/libavcodec.a')
    out=study.output(args.cache);out.mkdir(parents=True,exist_ok=True)
    spec=study.manifest; targets=spec['codec_objects']
    for arm in args.arm or spec['arms']:
        enabled = spec.get('arm_packages', {}).get(arm, spec['packages'])
        packages = {name: spec['packages'][name] for name in enabled}
        source_role=spec.get('arm_sources',{}).get(arm,'port');issuer_role=spec.get('arm_issuers',{}).get(arm,arm);source=study.source(args.sources,source_role)
        dest=product_directory(study, args.sources, out/arm);dest.mkdir(parents=True,exist_ok=True)
        overlay=dest/'source';(overlay/'libavcodec').mkdir(parents=True,exist_ok=True)
        for name in targets:shutil.copyfile(upstream/'libavcodec'/(name+'.c'),overlay/'libavcodec'/(name+'.c'))
        headers=spec.get('codec_headers',[]);
        for h in headers:shutil.copyfile(upstream/'libavcodec'/h,overlay/'libavcodec'/h)
        formats=spec.get('format_objects',[])
        if formats:
            (overlay/'libavformat').mkdir(exist_ok=True)
            for f in formats:shutil.copyfile(upstream/'libavformat'/(f+'.c'),overlay/'libavformat'/(f+'.c'))
        checked=issuer_role in REVISIONS;includes=[overlay/'libavcodec',study.directory,HERE/'prores-family'];libraries=[];defines=[]
        for patch, flags in member_patches(study, args.sources, arm):
            if patch.is_file() and patch.stat().st_size:
                apply_patch(overlay, patch, *flags)
        if checked:
            defines.extend(packages.values())
        if arm=='repaired':
            if study.id=='prores-family' or spec.get('matched_alpha'):
                # The normal safety-matched control uses the original zero intervention mask.
                defines.append('R54_ALPHA_CONTROL=0')
        if checked:
            native,sdk=toolchain(args,issuer_role);provider=dest/'providers'
            call([sys.executable,HERE/'provider.py',source,provider,issuer_role,native,sdk,args.cc,*packages,
                  *(['--external-vp6'] if arm in spec.get('external_arms',[]) else [])])
            libraries=[Path(p) for p in json.loads((provider/'libraries.json').read_text())]
            for name in packages:includes.extend([provider/name,provider/name/'include'])
        objects=[]
        for name in targets:
            obj=dest/(name+'.o');compile_unit(compiled,upstream,name,overlay/'libavcodec'/(name+'.c'),obj,includes,defines);objects.append(obj)
        for name in formats:
            obj=dest/(name+'.o');compile_unit(compiled,upstream,name,overlay/'libavformat'/(name+'.c'),obj,includes,defines,'libavformat');objects.append(obj)
        link(compiled,linker,objects,libraries,dest/'ffmpeg')
        for program,filename in spec['clients'].items():
            obj=dest/(program+'.o')
            if program=='direct':
                name='h264_loopfilter';unit=dest/'direct.c';unit.write_bytes((overlay/'libavcodec'/(name+'.c')).read_bytes()+b'\n'+(study.directory/filename).read_bytes())
                compile_unit(compiled,upstream,name,unit,obj,includes,defines)
                link(compiled,linker,[],libraries,dest/program,obj)
            else:
                call([args.cc,'-O3',*(['-DVIVE_CAPTURE_PACKETS=1'] if program=='packets' else []),'-I'+str(upstream),'-I'+str(compiled),'-I'+str(study.directory),'-c',study.directory/filename,'-o',obj])
                link(compiled,linker,objects,libraries,dest/program,obj)
        (dest/'product.json').write_text(json.dumps({'source':spec['sources'][source_role]['revision'],'arm':arm,
             'compiler':REVISIONS.get(issuer_role),'ffmpeg':'n8.1.1','codec_objects':targets,'packages':list(packages) if checked else []},indent=2)+'\n')
