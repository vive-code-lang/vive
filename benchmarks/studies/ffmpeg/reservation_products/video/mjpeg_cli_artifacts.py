#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Reissue the two ad82 full Vive JPEG command-line programs and compare their complete outputs."""
import argparse
import importlib.util
import json
from pathlib import Path
import shlex
import subprocess
import sys
import tempfile

APPLICATION = 'ad82cd60dd1b678e57d247be7f2860bcf981392f'
ISSUER = '36494b0096c36629d146a21bda44df2726a1955a'


def stage(repo, revision, paths, target):
    if target.is_dir():
        return
    with tempfile.TemporaryDirectory(dir=target.parent) as tmp:
        tree = Path(tmp)/'tree'
        tree.mkdir()
        with tempfile.TemporaryFile() as archive:
            subprocess.run(['git','-C',repo,'archive',revision,*paths],stdout=archive,check=True)
            archive.seek(0)
            subprocess.run(['tar','-x','-C',tree],stdin=archive,check=True)
        tree.rename(target)


def source_trees(repo, root):
    root.mkdir(parents=True,exist_ok=True)
    issuer = root/'issuer'
    app = root/'application'
    core = subprocess.check_output(['git','-C',repo,'ls-tree','--name-only',ISSUER+':core'],text=True).splitlines()
    paths = ['core/'+name for name in core if name.endswith('.lean') or name in
             ('lean-toolchain','lake-manifest.json','lakefile.toml','Vive','runtime','std')]
    stage(repo,ISSUER,paths,issuer)
    sources = subprocess.check_output(['git','-C',repo,'ls-tree','-r','--name-only',APPLICATION,
                                       'ports/ffmpeg','core/std'],text=True).splitlines()
    stage(repo,APPLICATION,[name for name in sources if name.endswith(('.vive','.c','.h','.py'))
                                 and '/results/' not in name],app)
    return app, issuer


def products(args):
    root = args.root.resolve()
    app, issuer = source_trees(args.repo, root)
    native = issuer/'core/.lake/build/bin/nativeC'
    if not native.is_file():
        subprocess.run([args.lake,'build','nativeC'],cwd=issuer/'core',check=True)
    runtime = app/'core/runtime'
    if not runtime.exists():
        runtime.symlink_to(issuer/'core/runtime',target_is_directory=True)
    cc = args.cc
    if args.resource_dir:
        wrapper = root/'clang-with-runtime'
        wrapper.write_text('#!/bin/sh\nexec '+shlex.quote(cc)+' -resource-dir '+
                           shlex.quote(str(args.resource_dir.resolve()))+' "$@"\n')
        wrapper.chmod(0o755)
        cc = str(wrapper)
    for profile in ('ordinary','sanitized'):
        out = root/'products'/profile
        binary = out/'vive-ffmpeg'
        if not binary.is_file():
            command = [sys.executable,app/'ports/ffmpeg/build.py','--out',out,'--cc',cc,'--native-c',native]
            if profile=='sanitized': command.append('--sanitize')
            subprocess.run(command,check=True)
        yield profile,binary


def verify(app,program):
    spec = importlib.util.spec_from_file_location('mjpeg_original_fixtures',app/'ports/ffmpeg/mjpeg/jpeg_fixtures.py')
    fixture = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(fixture)
    outcomes = []
    for width,height,restart in ((16,16,0),(23,17,2)):
        packet,expected,_ = fixture.make(width,height,[(1,1)],restart=restart,flat=True)
        for forced in (False,True):
            command = [program,'-v','error','-f','image2pipe',*(['-c:v','mjpeg'] if forced else []),
                       '-i','pipe:0','-pix_fmt','gray','-f','rawvideo','pipe:1']
            result = subprocess.run(command,input=packet,capture_output=True,check=True)
            if result.stdout!=expected:
                raise ValueError(f'{program}: {width}x{height} complete gray output differs')
            malformed = subprocess.run(command,input=b'\xff\xd8\xff\xd9',capture_output=True)
            if malformed.returncode==0 or malformed.stdout:
                raise ValueError(f'{program} accepted an image without a frame')
            outcomes.append({'width':width,'height':height,'restart':restart,'forced_codec':forced,
                             'active_bytes':len(expected),'refusal_exit':malformed.returncode})
    return outcomes


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--repo',type=Path,default=Path.cwd())
    parser.add_argument('--root',type=Path,required=True)
    parser.add_argument('--lake',default='lake')
    parser.add_argument('--cc',default='clang-18')
    parser.add_argument('--resource-dir',type=Path,help='matching Clang compiler-rt resource directory')
    parser.add_argument('--output',type=Path,required=True)
    parser.add_argument('--observe-built',action='store_true',help='measure products already issued by this recipe')
    args=parser.parse_args()
    root=args.root.resolve()
    binaries=([(n,root/'products'/n/'vive-ffmpeg') for n in ('ordinary','sanitized')]
              if args.observe_built else products(args))
    report={'application':APPLICATION,'issuer':ISSUER,'compiler':subprocess.check_output([args.cc,'--version'],text=True).splitlines()[0],
            'products':{}}
    for name,program in binaries:
        report['products'][name]={'binary_bytes':program.stat().st_size,'observed':verify(root/'application',program)}
    args.output.parent.mkdir(parents=True,exist_ok=True)
    args.output.write_text(json.dumps(report,indent=2)+'\n')

if __name__=='__main__':
    main()
