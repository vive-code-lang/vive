"""Prepare the two original PCM source trees and their stock or checked FFmpeg products."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import sys
from time import perf_counter_ns

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
from benchmarks.studies.ffmpeg.prepare import stage_snapshot
from benchmarks.studies.ffmpeg.provider_link import relink_provider

# Each output holds an independent FFmpeg configure/build directory.
ARMS = {
    'linear-stock': ('pcm-codecs-linear', 'stock', None, 'pcm-codecs-linear'),
    'linear-checked': ('pcm-codecs-linear', 'vive', '75e05043a', 'pcm-codecs-linear'),
    'linear-lower': ('pcm-codecs-linear', 'vive', '91294e762', 'pcm-codecs-lowering'),
    'linear-final': ('pcm-codecs-final', 'vive', 'd60d09cc5', 'pcm-codecs-final'),
    'xor-stock': ('pcm-codecs-xor', 'stock', None, 'pcm-codecs-xor'),
    'xor-before': ('pcm-codecs-xor', 'vive', 'd60d09cc5', 'pcm-codecs-previous'),
    'xor-checked': ('pcm-codecs-xor', 'vive', '67502b058', 'pcm-codecs-xor'),
}


def stage(repo, sources):
    inventory = json.loads((HERE/'ports/inventory.json').read_text())
    for name, snapshot in inventory.items():
        stage_snapshot(repo, sources, name, snapshot['base'], snapshot, HERE/'ports'/(name+'.patch'))


def relink_lowering(args, source, core, dest, log):
    sdk = args.cache/'historical/pcm-codecs-linear/vive'
    module_path = source/'ports/ffmpeg/pcm/codec/build.py'
    sys.path.insert(0,str(source/'ports/ffmpeg'))
    spec = importlib.util.spec_from_file_location('original_pcm_build',module_path)
    original = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(original)
    library = original.library(dest/'link',core/'.lake/build/bin/nativeC',core/'runtime',args.cc)
    (dest/'vive').mkdir(exist_ok=True)
    for program in ('ffmpeg','ffprobe'):
        relink_provider(sdk, library, dest/'vive'/program, log=log)


def build(name, args):
    profile, arm, issuer, output = ARMS[name]
    source = args.sources/profile
    dest = args.cache/'historical'/output
    dest.mkdir(parents=True, exist_ok=True)
    runtime = source/'core/runtime'
    command = [sys.executable, source/'ports/ffmpeg/pcm/codec/build.py', arm, '--archive', args.archive,
               '--out', dest, '--runtime', runtime, '--cc', args.cc, '-j', str(args.jobs)]
    if issuer:
        core = args.issuers/issuer/'core'
        command += ['--native', core/'.lake/build/bin/nativeC']
        if profile == 'pcm-codecs-xor' or name == 'linear-lower':
            # Use the runtime that defines this issuer's lowered map operations.
            command[command.index('--runtime')+1] = core/'runtime'
    log = dest/(arm+'.log')
    print(f'{name} → {log}', flush=True)
    start = perf_counter_ns()
    with log.open('w') as out:
        if name == 'linear-lower':
            relink_lowering(args,source,core,dest,out)
        else:
            subprocess.run(command, check=True, stdout=out, stderr=subprocess.STDOUT,
                           env={**os.environ, 'PYTHONPATH': str(source/'ports/ffmpeg')})
    build_wall_ns = perf_counter_ns() - start
    port_revision = (source/'revision').read_text().strip()
    core_revision = (args.issuers/issuer/'revision').read_text().strip() if issuer else None
    receipt = {'case':profile,'arm':arm,'revision':port_revision,'core_revision':core_revision,
               'runtime_revision':core_revision if issuer and (profile=='pcm-codecs-xor' or name=='linear-lower') else port_revision,
               'ffmpeg_revision':'239f2c733de417201d7ad3b3b8b0d9b63285b2b1','cc':args.cc,
               'build_wall_ns':build_wall_ns, 'ffmpeg':str(dest/arm/'ffmpeg')}
    (dest/(arm+'-build.json')).write_text(json.dumps(receipt,indent=2)+'\n')


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('action',choices=['stage','build'])
    p.add_argument('--repo',type=Path,default=ROOT)
    p.add_argument('--sources',type=Path,required=True)
    p.add_argument('--cache',type=Path)
    p.add_argument('--archive',type=Path)
    p.add_argument('--issuers',type=Path)
    p.add_argument('--arms',nargs='+',choices=ARMS,default=list(ARMS))
    p.add_argument('--cc',default='gcc')
    p.add_argument('--jobs',type=int,default=4)
    p.add_argument('--parallel',type=int,default=2)
    args=p.parse_args()
    for name in ('repo','sources','cache','archive','issuers'):
        value=getattr(args,name)
        if value: setattr(args,name,value.resolve())
    if args.action=='stage':
        stage(args.repo,args.sources)
        return
    if not all((args.cache,args.archive,args.issuers)):
        p.error('build requires --cache, --archive and --issuers')
    with ThreadPoolExecutor(max_workers=args.parallel) as pool:
        list(pool.map(lambda name: build(name,args), (arm for arm in args.arms if arm!='linear-lower')))
    if 'linear-lower' in args.arms:
        build('linear-lower',args)


if __name__=='__main__':
    main()
