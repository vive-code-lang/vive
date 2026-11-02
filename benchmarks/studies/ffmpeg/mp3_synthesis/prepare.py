"""Restore and build the original fixed-DCT and floating-point window command cohorts."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
from time import perf_counter_ns

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0,str(ROOT))
from benchmarks.studies.ffmpeg.prepare import source_revision, stage_snapshot

SOURCE_DIR = {'fixed':HERE/'sources', 'window':HERE/'window-sources'}
PROFILE = {'fixed':'mp3-synthesis', 'window':'mp3-window'}
INVENTORIES = {name:json.loads((folder/'inventory.json').read_text()) for name,folder in SOURCE_DIR.items()}
UPSTREAM = '239f2c733de417201d7ad3b3b8b0d9b63285b2b1'
ARMS = [('before','stock'),('before','standalone'),('after','standalone'),
        ('before','registered'),('after','registered')]


def stage(repo, sources, family):
    inventory = INVENTORIES[family]
    original = stage_snapshot(repo,sources,PROFILE[family],inventory['base'],inventory,SOURCE_DIR[family]/'base.patch')
    changed = sources/(PROFILE[family]+'-after')
    override = inventory['changed_source']
    marker = changed/'source-override.json'
    if marker.is_file() and json.loads(marker.read_text())==override:
        return
    with tempfile.TemporaryDirectory(dir=sources) as tmp:
        staged = Path(tmp)/'source'
        shutil.copytree(original,staged)
        subprocess.run(['git','apply','--whitespace=nowarn',SOURCE_DIR[family]/'first-pass.patch'],cwd=staged,
                       env={**os.environ,'GIT_CEILING_DIRECTORIES':str(staged.parent)},check=True)
        (staged/'source-override.json').write_text(json.dumps(override,indent=2)+'\n')
        staged.rename(changed)


def record(folder, side, kind, elapsed, cc, family):
    inventory = INVENTORIES[family]
    program = folder/('vive-ffmpeg' if kind=='standalone' else 'ffmpeg')
    receipt = {'profile':kind+'-'+side,'ffmpeg_revision':UPSTREAM,
               'port_base':inventory['revision'],'core_revision':None if kind=='stock' else inventory['core_revision'],
               'source_overrides':[inventory['changed_source']] if side=='after' else [],
               'float_core_revision':inventory.get('float_core_revision',inventory['core_revision']) if kind!='stock' else None,
               'cc':subprocess.check_output([cc,'--version'],text=True).splitlines()[0],
               'build_wall_ns':elapsed,'executable_bytes':program.stat().st_size}
    if kind in ('stock','registered'):
        obj = folder/'libavcodec/mpegaudiodec_fixed.o'
        imports = subprocess.check_output(['nm','-u',obj],text=True)
        receipt['checked_fixed_synthesis_import'] = 'vive_mp3_synth_fixed' in imports
        if receipt['checked_fixed_synthesis_import'] != (kind=='registered'):
            raise ValueError(f'{kind}: unexpected registered fixed synthesis call')
    if family=='window':
        obj = folder/'libavcodec/mpegaudiodec_float.o'
        imports = subprocess.check_output(['nm','-u',obj],text=True)
        receipt['checked_float_window_import'] = 'vive_mp3_float_window' in imports
        if receipt['checked_float_window_import'] != (kind=='registered'):
            raise ValueError(f'{kind}: unexpected registered float window call')
    (folder/'registered.json').write_text(json.dumps(receipt,indent=2)+'\n')
    return receipt


def build(arm, args):
    side,kind = arm
    profile = PROFILE[args.family]
    source = args.sources/(profile if side=='before' else profile+'-after')
    out = args.cache/'historical'/profile/side
    out.mkdir(parents=True,exist_ok=True)
    native = args.core/'.lake/build/bin/nativeC'
    if kind=='standalone':
        folder=out/'standalone'
        command=[sys.executable,source/'ports/ffmpeg/build.py','--audio-only','--native-c',native,
                 '--cc',args.cc,'--out',folder]
    else:
        mode = 'stock' if kind=='stock' else 'vive'
        folder=out/mode
        command=[sys.executable,source/'ports/ffmpeg/mpaudio/build.py','--mode',mode,'--native-c',native,
                 '--runtime',args.core/'runtime','--float-core',args.ieee_core or args.core,
                 '--cc',args.cc,'--out',out,'--archive',args.archive,'-j',str(args.jobs)]
        if args.family=='fixed':
            command += ['--stdlib',source/'core/std']
    log=out/(kind+'.log')
    print(f'{side}/{kind} → {log}',flush=True)
    start=perf_counter_ns()
    with log.open('w') as output:
        subprocess.run(command,cwd=source,stdout=output,stderr=subprocess.STDOUT,check=True,
                       env={**os.environ,'GIT_CEILING_DIRECTORIES':str(source.parent)})
    record(folder,side,kind,perf_counter_ns()-start,args.cc,args.family)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('action',choices=('stage','build'))
    p.add_argument('--family',choices=PROFILE,default='fixed')
    p.add_argument('--repo',type=Path,default=ROOT)
    p.add_argument('--sources',type=Path,required=True)
    p.add_argument('--core',type=Path,help='historical integer Core with nativeC built (75e05043a for fixed, e7c2ebc45 for window)')
    p.add_argument('--ieee-core',type=Path,help='separate f48c20ca7 compiler for the float window study')
    p.add_argument('--cache',type=Path)
    p.add_argument('--archive',type=Path)
    p.add_argument('--products',nargs='+',choices=('stock','standalone','registered'),
                   help='prepare only the selected product types')
    p.add_argument('--cc',default='gcc')
    p.add_argument('--jobs',type=int,default=4)
    p.add_argument('--parallel',type=int,default=2)
    args=p.parse_args()
    for name in ('repo','sources','core','ieee_core','cache','archive'):
        value=getattr(args,name)
        if value:setattr(args,name,value.resolve())
    if args.action=='stage':
        stage(args.repo,args.sources,args.family)
        return
    if not all((args.core,args.cache,args.archive)):
        p.error('build requires --core, --cache and --archive')
    if args.family=='window' and args.ieee_core is None:
        p.error('the window study requires both --core and --ieee-core')
    inventory = INVENTORIES[args.family]
    issuers = [(args.core,inventory['core_revision'])]
    if args.ieee_core is not None:
        issuers.append((args.ieee_core,inventory.get('float_core_revision',inventory['core_revision'])))
    for core, expected in issuers:
        actual = source_revision(core)
        if actual != expected:
            p.error(f'{core} identifies issuer {actual}; this study requires {expected}')
    arms = [arm for arm in ARMS if (args.family=='fixed' or arm[1]!='standalone')
            and (not args.products or arm[1] in args.products)]
    with ThreadPoolExecutor(max_workers=args.parallel) as pool:
        list(pool.map(lambda arm:build(arm,args),arms))


if __name__=='__main__':
    main()
