# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Build registered AV1 variants and run their original timer and qualification clients."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from sdk import ORIGINS, apply, archives, link, run, sdk
from .media import FILMS, restore

CLIENTS = {'probe': 'probe.c', 'annex-clock': 'annex_clock.c', 'annex-wire': 'annex_clock.c', 'annex-packets': 'annex_packets.c',
           'raw-packets': 'raw_packets.c', 'sequence-clock': 'sequence_clock.c',
           'sequence-fields': 'sequence_fields.c', 'sequence-packets': 'sequence_packets.c'}
VARIANTS = (('probe', False), ('annexb', False), ('raw', False), ('sequence', False), ('sequence', True))


def build(study, args):
    root = study.output(args.cache)
    restore(root / 'media', args.inputs)
    core = args.tools.get('issuer-core', args.core)
    native = core / '.lake/build/bin/nativeC' if 'issuer-core' in args.tools else args.native_c
    prepared = {}
    for role, local in VARIANTS:
        name = role + ('-local' if local else '-external')
        tree = root / 'sources' / role
        if not (tree / 'revision').is_file():
            shutil.copytree(study.source(args.sources, 'port'), tree, dirs_exist_ok=True)
            apply(tree, HERE / 'variants' / (role + '.patch'))
            (tree / 'revision').write_text(study.manifest['variants'][role] + '\n')
        provider = root / 'providers' / name
        if not (provider / 'libvive_av1_obu.a').is_file():
            run([sys.executable, tree / 'ports/ffmpeg/av1_obu/build.py', provider, '--native', native,
                 '--core', core, '--cc', args.cc, '--local-exports' if local else '--no-local-exports'],
                env=dict(os.environ, VIVE_STDLIB=str(tree / 'core/std')))
        prepared[name] = tree / 'ports/ffmpeg/av1_obu/ffmpeg.patch', provider
    receipt = []
    for origin in ORIGINS:
        stock = sdk(args, origin)
        for name in ('stock', *prepared):
            destination = root / origin / name
            destination.mkdir(parents=True, exist_ok=True)
            libraries, providers = {}, ()
            if name != 'stock':
                patch, provider = prepared[name]
                libraries = {f.stem: f for f in destination.glob('libav*.a')}
                if not (destination / 'built').exists():
                    libraries = archives(stock, destination, patch,
                                         ['-DCONFIG_LIBVIVE_AV1_OBU=1', '-I' + str(provider)])
                    (destination / 'built').touch()
                providers = (provider / 'libvive_av1_obu.a',)
            for client, path in CLIENTS.items():
                if not (destination / client).is_file():
                    link(stock, destination / client, libraries, providers, HERE / path,
                         flags=('-DQUALIFY_PACKET',) if client == 'annex-wire' else (),
                         wraps=('av_get_packet', 'av_grow_packet') if client == 'annex-packets' else ())
            receipt.append({'origin': origin, 'arm': name, 'sdk': str(stock),
                            'source': 'FFmpeg n8.1.1' if name == 'stock' else
                            study.manifest['variants'][name.split('-')[0]], 'libraries': list(libraries)})
    (root / 'build.json').write_text(json.dumps(receipt, indent=2) + '\n')


def recorded(path):
    return {'bytes': path.stat().st_size, 'sha256': hashlib.sha256(path.read_bytes()).hexdigest()}


def clock(path):
    return json.loads(path.read_text())


def jobs(study, products, work):
    from model import Job
    root = study.output(products.cache)
    media = root / 'media'
    groups = [('probe', extent, ('stock', 'probe-external'), 4096, 6)
              for extent in ('first-2KiB', 'whole')]
    groups += [('annex', str(chunk), ('stock', 'probe-external', 'annexb-external'), 1, 320)
               for chunk in (7, 4096)]
    groups += [('raw', route, ('stock', 'probe-external', 'raw-external'), 1, 160)
               for route in ('file', 'pipe')]
    groups += [(mode, 'fields' if mode == 'sequence' else 'packets', ('stock', 'sequence-external', 'sequence-local'),
                4096, 8 if mode == 'sequence' else 9) for mode in ('sequence', 'filter')]
    result = []
    for origin in ORIGINS:
        for kind, form, names, repeats, units in groups:
            timing, qualification = {}, {}
            for name in names:
                actor = root / origin / name
                check = 'probe' if kind == 'probe' else 'sequence-clock' if kind in ('sequence', 'filter') else kind + ('-clock' if kind == 'annex' else '-packets')
                products.exe(name, (actor / check).relative_to(products.cache))
                args = [sys.executable, HERE / 'observe.py', actor, media, kind, form, repeats]
                timing[name] = [*args, 'clock']
                qualification[name] = [*args, 'qualify']
            result.append(Job(origin + '-' + kind + '-' + form, timing, recorded, repeats * units,
                              'registered operation', inner_timer=clock, qualification=qualification))
    return result
