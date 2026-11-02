#!/usr/bin/env python3
"""Build the exact archived FFmpeg integration outside the timing loop."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import lzma
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE=Path(__file__).resolve().parent
ROOT=Path.cwd()
PROFILES={
    'daud':('347b922e8','daud/build.py'),
    'caf':('b04d63cd9','caf/build.py'),
    'ogg-flac':('6a1cae3be','ogg/flac_registered/build.py'),
    'ogg-vorbis':('5d33ae92f','ogg/vorbis/build.py'),
    'rawvideo':('045298cec','rawvideo/build.py'),
    'mpeg4-unpack':('c6014b6e7','bsf/mpeg4_unpack/build.py'),
    'cyuv':('c6014b6e7','cyuv/build.py'),
    'vp8':('64e5a9889','vp8/decoder_build.py'),
    'fieldorder':('90adf58c2','fieldorder/build.py'),
    'vflip':('64e5a9889','vflip/build.py'),
    'play-clock':('90b5795e4','play/clock/build.py'),
    'play-refresh':('64e5a9889','play/refresh/build.py'),
    'probe-before':('4bf3431b2','probe/build.py'),
    'probe-after':('ee13241c7','probe/build.py'),
}


def stage(repo, dest, case):
    if case.startswith('issuer-'):
        snapshot=json.loads((HERE/'sources/issuers.json').read_text())[case]
        base=snapshot['base']
    else:
        inventory=json.loads((HERE/'sources/revisions.json').read_text())
        snapshot=inventory['profiles'][case]
        base=inventory['base']
    return stage_snapshot(repo,dest,case,base,snapshot,HERE/'sources'/(case+'.patch'),
                          with_ffmpeg=not case.startswith('issuer-'))


def stage_snapshot(repo,dest,case,base,snapshot,patch=None,with_ffmpeg=True,*,patches=()):
    revision=snapshot['revision']
    target=dest/case
    if (target/'revision').is_file() and (target/'revision').read_text().strip()==revision:
        return target
    dest.mkdir(parents=True,exist_ok=True)
    available=set(subprocess.check_output(['git','-C',repo,'ls-tree','-r','--name-only',base],text=True).splitlines())
    paths=[f for f in snapshot['files'] if f in available]
    if with_ffmpeg:
        paths.extend(sorted(path for path in available if path.startswith('ports/ffmpeg/upstream/licenses/')))
    with tempfile.TemporaryDirectory(dir=dest,prefix=case+'-stage-') as tmp:
        folder=Path(tmp)/'source'
        folder.mkdir()
        archive=Path(tmp)/'source.tar'
        subprocess.run(['git','-C',repo,'archive','--output',archive,base,'LICENSE','NOTICE',*paths],check=True)
        subprocess.run(['tar','-xf',archive,'-C',folder],check=True)
        for public_revision, selected_files in snapshot.get('git_files', {}).items():
            subprocess.run(['git','-C',repo,'archive','--output',archive,public_revision,
                            *selected_files],check=True)
            subprocess.run(['tar','-xf',archive,'-C',folder],check=True)
        if patch is not None and patch.is_file() and patch.stat().st_size:
            patches=(patch,*patches)
        env=dict(os.environ,GIT_CEILING_DIRECTORIES=str(folder.parent))
        for delta in patches:
            payload=Path(delta).read_bytes()
            if Path(delta).suffix=='.xz':
                payload=lzma.decompress(payload)
            subprocess.run(['git','apply','--whitespace=nowarn','-'],input=payload,cwd=folder,env=env,check=True)
        (folder/'revision').write_text(revision+'\n')
        folder.rename(target)
    return target


def source_revision(core):
    marker=core.parent/'revision'
    if marker.is_file():
        return marker.read_text().strip()
    result=subprocess.run(['git','-C',core,'rev-parse','HEAD'],capture_output=True,text=True)
    return result.stdout.strip() if result.returncode==0 else None


def build(case,arm,args):
    _,script=PROFILES[case]
    source=args.sources/case
    core=args.core_tools or source/'core'
    out=args.cache/'historical'/case
    out.mkdir(parents=True,exist_ok=True)
    options={'daud':[arm,'--archive',args.archive,'--core',core,'--native',args.native_c],
        'caf':['--mode',arm,'--archive',args.archive,'--compiler',args.native_c,'--runtime',core/'runtime'],
        'fieldorder':['--mode',arm,'--archive',args.archive,'--native-c',args.native_c],
        'vflip':['--mode',arm,'--archive',args.archive,'--native-c',args.native_c],
        'play-clock':[arm,'--archive',args.archive,'--core',core],
        'play-refresh':[arm,'--archive',args.archive,'--core',core],
        'rawvideo':['--mode',arm,'--archive',args.archive,'--core',core],
        'mpeg4-unpack':[arm,'--archive',args.archive,'--core',core,'--native',args.native_c],
        'cyuv':[arm,'--archive',args.archive,'--core',core,'--native',args.native_c],
        'vp8':['--archive',args.archive,'--native-c',args.native_c,'--runtime',core/'runtime']}
    if case.startswith('probe-'):
        flags=['--native-c',args.native_c]
    elif case.startswith('ogg-'):
        flags=['--mode',arm,'--ffmpeg-source',args.ffmpeg_source,'--samples',args.samples,
               '--native-c',args.native_c,'--runtime',core/'runtime']
    else:
        flags=options[case]
    if case in ('rawvideo','play-clock','play-refresh') and arm=='vive':
        native=core/'.lake/build/bin/nativeC'
        native.parent.mkdir(parents=True,exist_ok=True)
        if native.is_symlink() and native.resolve()!=args.native_c:
            native.unlink()
        if not native.exists(): native.symlink_to(args.native_c)
    build_output=out/arm if case.startswith('ogg-') else out
    command=[sys.executable,source/'ports/ffmpeg'/script,*flags,'--out',build_output]
    if not case.startswith('probe-'):
        command+=['--cc',args.cc,'-j',args.jobs]
    log=out/(arm+'.log')
    print(f'{case} {arm} → {log}',flush=True)
    with log.open('w') as f:
        result=subprocess.run([str(v) for v in command],stdout=f,stderr=subprocess.STDOUT,env=dict(os.environ,CC=args.cc))
    return {'case':case,'arm':arm,'status':result.returncode,'log':str(log),
            'revision':(source/'revision').read_text().strip(),
            'core_revision':source_revision(core) if arm!='stock' else None}


def build_probe_reference(args):
    target=args.cache/'historical/probe-stock'
    if (target/'ffprobe').is_file() and (target/'ffmpeg').is_file():
        return
    target.mkdir(parents=True,exist_ok=True)
    source=args.ffmpeg_source
    if source is None:
        source=args.cache/'historical/probe-reference-source'
        source.mkdir(parents=True,exist_ok=True)
        subprocess.run(['tar','-xzf',args.archive,'--strip-components=1','-C',source],check=True)
    options=['--disable-everything','--disable-autodetect','--disable-network','--disable-doc','--disable-debug',
             '--enable-static','--enable-ffmpeg','--enable-ffprobe','--enable-protocol=file,pipe',
             '--enable-demuxer=aiff,wav,pcm_s16le','--enable-muxer=aiff,wav,pcm_s16le',
             '--enable-encoder=pcm_s16le,pcm_s16be','--enable-decoder=pcm_s16le,pcm_s16be',
             '--enable-filter=anull,aformat,aresample','--cc='+args.cc]
    with (target/'build.log').open('w') as log:
        subprocess.run([source/'configure',*options],cwd=target,stdout=log,stderr=subprocess.STDOUT,check=True)
        subprocess.run(['make','-j'+str(args.jobs),'ffmpeg','ffprobe'],cwd=target,stdout=log,stderr=subprocess.STDOUT,check=True)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('action',choices=['stage','build','compiler'])
    p.add_argument('cases',nargs='+',choices=[*PROFILES,'issuer-f88','issuer-probe'])
    p.add_argument('--sources',required=True,type=Path,help='directory for exact source snapshots')
    p.add_argument('--repo',type=Path,default=ROOT)
    p.add_argument('--cache',type=Path)
    p.add_argument('--archive',type=Path,help='FFmpeg n8.1.1 source tarball')
    p.add_argument('--core-tools',type=Path,help='Core tree with runtime headers matching the supplied nativeC exporter')
    p.add_argument('--native-c',type=Path,help='built Core nativeC exporter')
    p.add_argument('--ffmpeg-source',type=Path,help='pinned FFmpeg 8.1.1 source checkout for Ogg')
    p.add_argument('--samples',type=Path,help='FATE sample root for Ogg')
    p.add_argument('--cc',default='clang')
    p.add_argument('--lake',default='lake',help='Lake from Lean 4.19.0 for original Core issuers')
    p.add_argument('--arms',nargs='+',choices=['stock','vive','pair'])
    p.add_argument('--jobs',type=int,default=4)
    p.add_argument('--parallel',type=int,default=2)
    args=p.parse_args()
    for k in ('sources','cache','archive','native_c','core_tools','ffmpeg_source','samples','repo'):
        value=getattr(args,k)
        if value: setattr(args,k,value.resolve())
    if args.action=='stage':
        for c in args.cases: stage(args.repo,args.sources,c)
        return
    if args.action=='compiler':
        for name in args.cases:
            if not name.startswith('issuer-'):
                p.error('compiler expects issuer-f88 or issuer-probe')
            tree=stage(args.repo,args.sources,name)
            subprocess.run([args.lake,'build','nativeC'],cwd=tree/'core',check=True)
        return
    if any(name.startswith('issuer-') for name in args.cases):
        p.error('build expects FFmpeg product profiles')
    if not all((args.cache,args.archive,args.native_c)):
        p.error('build requires --cache, --archive and --native-c')
    if any(case.startswith('probe-') for case in args.cases):
        build_probe_reference(args)
    pairs=[(c,a) for c in args.cases for a in (('pair',) if c=='vp8' or c.startswith('probe-') else ('stock','vive')) if not args.arms or a in args.arms]
    with ThreadPoolExecutor(max_workers=args.parallel) as pool:
        records=list(pool.map(lambda pair:build(*pair,args),pairs))
    for row in records:
        row['native_c']=str(args.native_c)
        row['cc']=args.cc
        receipt=args.cache/'historical'/row['case']/(row['arm']+'-build.json')
        receipt.write_text(json.dumps(row,indent=2)+'\n')
    raise SystemExit(any(x['status'] for x in records))


if __name__=='__main__':
    main()
