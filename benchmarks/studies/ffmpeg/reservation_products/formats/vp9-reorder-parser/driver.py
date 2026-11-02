# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Run the two R52 installed VP9 receivers over their original AVBSF and AVParser event tapes."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tarfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from sdk import ORIGINS, archives, issuer, link, observation, vp9_audio_sdk

PROVIDERS = {'reorder': 'bsf.vp9_raw_reorder', 'parser': 'vp9.parser'}
SHAPES = [('reorder', 'real', 192, 239), ('reorder', 'heavy', 192, 642),
          ('parser', 'real', 8192, 74), ('parser', 'classes', 640, 1024)]


def build(study, args):
    root, port, core = study.output(args.cache), study.source(args.sources, 'port'), issuer(study, args)
    media, generated = root / 'media', root / 'provider'
    media.mkdir(exist_ok=True, parents=True)
    with tarfile.open(HERE / 'tapes.tar.xz') as tape:
        for member in tape.getmembers():
            (media / member.name).write_bytes(tape.extractfile(member).read())
    library = ('import importlib,sys; from pathlib import Path; '
               'm=importlib.import_module(sys.argv[1]); core=Path(sys.argv[2]); '
               'm.library(Path(sys.argv[3]),core,core/".lake/build/bin/nativeC",sys.argv[4],True)')
    for package in PROVIDERS.values():
        subprocess.run([sys.executable, '-c', library, package + '.build', core, generated, args.cc],
                       check=True, env=dict(os.environ, PYTHONPATH=str(port / 'ports/ffmpeg'),
                                           VIVE_STDLIB=str(port / 'core/std')))
    receipts = []
    for origin in ORIGINS:
        sdk = vp9_audio_sdk(args, origin)
        for arm in ('matched', 'checked'):
            dest = root / origin / arm
            dest.mkdir(parents=True, exist_ok=True)
            if not (dest / 'parser').is_file():
                libs, providers = {}, []
                if arm == 'checked':
                    patches = [port / 'ports/ffmpeg' / Path(*p.split('.')) / 'ffmpeg.patch'
                               for p in PROVIDERS.values()]
                    libs = archives(sdk, dest, patches, ['-I' + str(generated),
                                    '-DCONFIG_LIBVIVE_VP9_REORDER=1', '-DCONFIG_LIBVIVE_VP9_PARSER=1'])
                    providers = [generated / 'libvive_vp9_reorder.a', generated / 'libvive_vp9_parser.a']
                for kind in PROVIDERS:
                    link(sdk, dest / kind, libs, providers, HERE / (kind + '.c'))
            # These three complete records have independent references from the original two-source qualification.
            for kind, shape, suffix in [('reorder', 'film', 'events'), ('parser', 'real', 'bin'),
                                        ('parser', 'classes', 'bin')]:
                name = kind + '-' + shape
                record, log = dest / (name + '.records'), dest / (name + '.log')
                subprocess.run([dest / kind, 'record', media / (name + '.' + suffix), record, log],
                               check=True, stdout=subprocess.DEVNULL)
                if record.read_bytes() != (media / record.name).read_bytes():
                    raise ValueError((origin, arm, name, 'full record'))
                if kind == 'reorder' and log.read_bytes() != (media / log.name).read_bytes():
                    raise ValueError((origin, arm, name, 'diagnostics'))
            receipts.append(dict(origin=origin, arm=arm, sdk=str(sdk), provider='51cc2bed86a2',
                                 source=study.manifest['sources']['port']['revision'], original_records=3))
    (root / 'build.json').write_text(json.dumps(receipts, indent=2) + '\n')


def clock(path):
    values = list(map(int, path.read_text().split()))
    return dict(operation_ns=values[-1], input_events=values[0], output_counters=values[1:-1])


def jobs(study, products, work):
    from model import Job
    root = study.output(products.cache)
    result = []
    for origin in ORIGINS:
        for kind, shape, repeats, count in SHAPES:
            name = f'{origin}-{kind}-{shape}'
            tape = root / 'media' / (kind + '-' + shape + ('.events' if kind == 'reorder' else '.bin'))
            timed, qualify = {}, {}
            for arm in ('matched', 'checked'):
                client = root / origin / arm / kind
                record, log = work / (name + '-' + arm + '.records'), work / (name + '-' + arm + '.log')
                timed[arm] = [client, 'clock', tape, repeats, '-']
                files = [record, log] if kind == 'reorder' else [record]
                qualify[arm] = [sys.executable, HERE.parent / 'witness.py', *files,
                                '--', client, 'record', tape, record, log]
            unit = 'AVBSF send/receive/flush event' if kind == 'reorder' else 'AVParser packet'
            result.append(Job(name, timed, observation, repeats * count, unit, inner_timer=clock, qualification=qualify))
    return result
