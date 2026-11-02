#!/usr/bin/env python3
"""Restore a reserved port's source roles and build the products used by its bounded receiver."""
import argparse
from contextlib import contextmanager
import fcntl
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HERE=Path(__file__).resolve().parent
FFMPEG=HERE.parent
ROOT=FFMPEG.parents[2]
sys.path[:0]=[str(FFMPEG),str(ROOT)]
from benchmarks.studies.ffmpeg.prepare import stage_snapshot
from reservation_products import studies


@contextmanager
def issuer_lock(target):
    target.parent.mkdir(parents=True,exist_ok=True)
    with (target.parent/(target.name+'.lock')).open('a') as lock:
        fcntl.flock(lock,fcntl.LOCK_EX)
        yield


def source_patches(directory,record):
    names=record.get('patches', [record['patch']] if record.get('patch') else [])
    return [directory/name for name in names]


def stage(study, repo, sources):
    for role, snapshot in study.manifest.get('sources',{}).items():
        target=study.source(sources,role)
        if 'issuer' in snapshot:
            name=snapshot['issuer']
            record=json.loads((HERE/'issuers'/f'{name}.json').read_text())
            with issuer_lock(target):
                stage_snapshot(repo,target.parent,target.name,record['base'],record,with_ffmpeg=False,
                               patches=source_patches(HERE/'issuers',record))
            continue
        patches=source_patches(study.directory,snapshot)
        if 'directory' not in snapshot:
            stage_snapshot(repo,target.parent,role,snapshot['base'],snapshot,patches=patches)
            continue
        if (target/'revision').is_file() and (target/'revision').read_text().strip()==snapshot['revision']:
            continue
        target.parent.mkdir(parents=True,exist_ok=True)
        with tempfile.TemporaryDirectory(dir=target.parent) as temp:
            tree=stage_snapshot(repo,Path(temp),role,snapshot['base'],snapshot,patches=patches)
            shutil.copytree(study.directory/snapshot['directory'],tree,dirs_exist_ok=True)
            (tree/'revision').write_text(snapshot['revision']+'\n')
            tree.rename(target)


def named_paths(values):
    return {key:Path(path).expanduser().resolve() for key,path in (value.split('=',1) for value in values)}


def main():
    catalog=studies()
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('action',choices=('list','stage','build'))
    parser.add_argument('family',nargs='?',choices=catalog)
    parser.add_argument('--repo',type=Path,default=ROOT)
    parser.add_argument('--cache',type=Path,default=os.environ.get('VIVE_FFMPEG_CACHE',ROOT/'.research-cache/ffmpeg'))
    parser.add_argument('--sources',type=Path,help='shared source cache (default: CACHE/historical/sources)')
    parser.add_argument('--archive',type=Path,help='pinned upstream FFmpeg source archive')
    parser.add_argument('--core',type=Path,help='selected Core toolchain and runtime')
    parser.add_argument('--native-c',type=Path,help='selected nativeC exporter (default: CORE/.lake/build/bin/nativeC)')
    parser.add_argument('--cc',default='gcc')
    parser.add_argument('--jobs',type=int,default=4,help='compile jobs for this family')
    parser.add_argument('--arm',action='append',default=[],help='build only the selected named arm (repeatable)')
    parser.add_argument('--tool',action='append',default=[],metavar='NAME=PATH',help='a named compiler, SDK or other family build input')
    parser.add_argument('--input',action='append',default=[],metavar='NAME=PATH',help='a named media or data build input')
    args=parser.parse_args()
    if args.action=='list':
        for name,study in catalog.items():
            print(name+'\t'+study.manifest['title'])
        return
    if args.family is None:
        parser.error(args.action+' requires a family')
    study=catalog[args.family]
    args.repo,args.cache=args.repo.resolve(),args.cache.resolve()
    args.sources=(args.sources or args.cache/'historical/sources').resolve()
    args.archive=(args.archive or args.cache/'n8.1.1.tar.gz').resolve()
    args.tools,args.inputs=named_paths(args.tool),named_paths(args.input)
    stage(study,args.repo,args.sources)
    if args.action=='build':
        default=study.manifest.get('compiler')
        if default and args.core is None:
            target=study.source(args.sources,default)
            args.core=target/'core'
            if args.native_c is None:
                with issuer_lock(target):
                    if not (args.core/'.lake/build/bin/nativeC').is_file():
                        subprocess.run([args.tools.get('lake','lake'),'build','nativeC'],cwd=args.core,check=True)
        args.core=(args.core or args.repo/'core').resolve()
        args.native_c=(args.native_c or args.core/'.lake/build/bin/nativeC').resolve()
        study.output(args.cache).mkdir(parents=True,exist_ok=True)
        study.driver().build(study,args)


if __name__=='__main__':
    main()
