# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Compare the registered Argonaut CVG reader and writer inside their original marked regions."""
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from sdk import ORIGINS, archives, counter_result, issuer, link, observation, provider, sdk

CELLS = [('write','single',16),('write','single',65536),('read','single',16),('read','single',65536),
         ('write','irregular',65536),('write','carry',65536)]


def build(study, args):
    root, port = study.output(args.cache), study.source(args.sources, 'port')
    core = issuer(study, args)
    pkg = port / 'ports/ffmpeg/argo_cvg'
    provider_dirs = {kind:root / 'providers' / kind for kind in ('demux','mux')}
    for kind, directory in provider_dirs.items():
        if not (directory / ('libvive_argo_cvg_' + kind + '.a')).is_file():
            provider(port, core, args.cc, directory, 'argo_cvg', kind + '_library')
    receipts = []
    for origin in ORIGINS:
        stock = sdk(args, origin)
        for arm in ('native','selected'):
            dest = root / origin / arm
            dest.mkdir(parents=True, exist_ok=True)
            if not (dest / 'client').is_file():
                patches = [pkg / 'native-range.patch']
                flags, providers = [], []
                if arm == 'selected':
                    patches += [port / 'ports/ffmpeg/avformat/packet/ffmpeg.patch', pkg / 'demux.patch', pkg / 'mux.patch']
                    flags = ['-DCONFIG_LIBVIVE_ARGO_CVG_DEMUX=1','-DCONFIG_LIBVIVE_ARGO_CVG_MUX=1']
                    for kind, directory in provider_dirs.items():
                        flags.append('-I' + str(directory / 'include'))
                        providers.append(directory / ('libvive_argo_cvg_' + kind + '.a'))
                libs = archives(stock, dest, patches, flags)
                link(stock, dest / 'client', libs, providers, HERE / 'client.c')
            receipts.append(dict(origin=origin, arm=arm, source=study.manifest['sources']['port']['revision'], sdk=str(stock)))
    (root / 'build.json').write_text(json.dumps(receipts, indent=2) + '\n')


def jobs(study, products, work):
    from model import Job
    root = study.output(products.cache)
    jobs = []
    for origin in ORIGINS:
        for operation, shape, length in CELLS:
            direct = {arm:[root / origin / arm / 'client', operation, shape, length] for arm in ('native','selected')}
            counted = {arm:[sys.executable, HERE.parent / 'count.py', 'start', *args] for arm,args in direct.items()}
            jobs.append(Job(f'{origin}-{operation}-{shape}-{length}',counted,observation,1,'marked CVG region',
                            inner_timer=counter_result,qualification=direct))
    return jobs
