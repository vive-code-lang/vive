# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Open the original Apple MOV and write its registered trailer with local checked hfov handlers."""
import json
from pathlib import Path
import sys
import urllib.request

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from sdk import ORIGINS, archives, counter_result, issuer, link, observation, provider, sdk

APPLE = ('https://devstreaming-cdn.apple.com/videos/streaming/examples/immersive-media/'
         'spatialLighthouseFlowersWaves/SpatialLighthouseFlowersWWDC_Vid_Variant_5/')


def build(study, args):
    root, port = study.output(args.cache), study.source(args.sources, 'port')
    core = issuer(study, args)
    package, output = port / 'ports/ffmpeg/mov/hfov', root / 'provider'
    archive = output / 'libvive_mov_hfov.a'
    if not archive.exists():
        provider(port, core, args.cc, output, 'mov.hfov')
    movie = root / 'spatial.mp4'
    if 'spatial' in args.inputs:
        movie.write_bytes(args.inputs['spatial'].read_bytes())
    elif not movie.exists():
        movie.write_bytes(b''.join(urllib.request.urlopen(APPLE + p).read() for p in ('fileSequence0.mp4','fileSequence1.m4s')))
    receipt = []
    for origin in ORIGINS:
        stock = sdk(args, origin)
        for arm in ('native','local'):
            dest = root / origin / arm
            dest.mkdir(parents=True, exist_ok=True)
            if not (dest / 'trailer').exists():
                libs = {} if arm == 'native' else archives(stock, dest, package / 'ffmpeg.patch',
                    ['-DCONFIG_LIBVIVE_MOV_HFOV=1', '-I' + str(output / 'include')])
                for op in ('open','trailer'):
                    link(stock, dest / op, libs, [] if arm == 'native' else [archive], HERE / (op + '.c'))
            receipt.append(dict(origin=origin, arm=arm, sdk=str(stock), input_bytes=movie.stat().st_size))
    (root / 'build.json').write_text(json.dumps(receipt, indent=2) + '\n')


def jobs(study, products, work):
    from model import Job
    root = study.output(products.cache)
    jobs = []
    for origin in ORIGINS:
        for operation in ('open', 'trailer'):
            direct, counted = {}, {}
            for arm in ('native','local'):
                dest = work / (origin + '-' + arm + '-' + operation)
                dest.mkdir(exist_ok=True)
                retained, wire = dest / 'retained', dest / 'output.mov'
                args = ([root / 'spatial.mp4',retained] if operation == 'open' else
                        [root / 'spatial.mp4',wire,'none',retained,'mov','preserve','1','0'])
                command = [root / origin / arm / operation,*args]
                files = [retained] if operation == 'open' else [retained,wire]
                direct[arm] = [sys.executable,HERE.parent / 'witness.py',*files,'--',*command]
                counted[arm] = [sys.executable,HERE.parent / 'count.py','start',*command]
            jobs.append(Job(origin+'-'+operation,counted,observation,1,'marked registered MOV region',
                            inner_timer=counter_result,qualification=direct))
    return jobs
