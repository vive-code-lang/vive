# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Measure the registered MPEG, VCD, VOB, SVCD and DVD interleaved writer and trailer."""
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from sdk import ORIGINS, archives, counter_result, issuer, link, observation, provider, sdk
from .media import restore


def build(study, args):
    root, port = study.output(args.cache), study.source(args.sources, 'port')
    core = issuer(study, args)
    package, output = port / 'ports/ffmpeg/mpegps', root / 'provider'
    archive = output / 'libvive_mpegps.a'
    if not archive.exists():
        provider(port, core, args.cc, output, 'mpegps')
    receipts = []
    restore(root / 'media', args.inputs)
    for origin in ORIGINS:
        stock = sdk(args, origin)
        for arm in ('stock','repaired','checked'):
            dest = root / origin / arm
            dest.mkdir(parents=True, exist_ok=True)
            if not (dest / 'client').exists():
                patches = [] if arm == 'stock' else [package / 'native.patch']
                flags, providers = [], []
                if arm == 'checked':
                    patches += [port / 'ports/ffmpeg/avutil/buffer/pin.patch',package / 'ffmpeg.patch']
                    flags = ['-DCONFIG_LIBVIVE_MPEGPS=1','-I'+str(output/'include')]
                    providers = [archive]
                libs = archives(stock,dest,patches,flags,{'libavutil/buffer_pin.c':'libavutil/buffer.c'}) if patches else {}
                link(stock,dest/'client',libs,providers,HERE/'client.c')
            receipts.append(dict(origin=origin,arm=arm,sdk=str(stock),source=study.manifest['sources']['port']['revision']))
    (root/'build.json').write_text(json.dumps(receipts,indent=2)+'\n')


def jobs(study, products, work):
    from model import Job
    root = study.output(products.cache)
    result = []
    for origin in ORIGINS:
        for format in ('mpeg','vcd','vob','svcd','dvd'):
            for limit in (35,560):
                commands = {arm:[root/origin/arm/'client',root/'media'/f'mpegps-{limit}.nut',format,limit]
                            for arm in ('stock','repaired','checked')}
                counted = {arm:[sys.executable,HERE.parent/'count.py','collect',*args] for arm,args in commands.items()}
                result.append(Job(f'{origin}-{format}-{limit}',counted,observation,limit,'packet written',
                                  inner_timer=counter_result,qualification=commands))
    return result
