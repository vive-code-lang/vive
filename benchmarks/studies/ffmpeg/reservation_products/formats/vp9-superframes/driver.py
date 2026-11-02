# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Rebuild the R48 splitter, merger and selected single-call merge plan inside FFmpeg."""
import json
from pathlib import Path
import shutil
import struct
import subprocess
import sys
import urllib.request

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from sdk import ORIGINS, archives, issuer, link, observation, provider, vp9_audio_sdk

FILM = 'vp90-2-segmentation-sf-akiyo.webm'
FATE = ('https://raw.githubusercontent.com/luke-cha/fate-suite/'
        '2ce757f11e2c5fbf74ff470bb3db71212f2dc7fa/video/vp9/vp90-2-segmentation-sf-akiyo.mp4')
CHAINS = {'split':'vp9_superframe_split', 'merge':'vp9_superframe', 'roundtrip':'vp9_superframe_split,vp9_superframe'}


def command(app, film, chain, muxer='framecrc'):
    args = [app, '-nostdin', '-v', 'error', '-threads', '1', '-i', film, '-map', '0:v:0', '-c:v', 'copy']
    if chain:
        args += ['-bsf:v', chain]
    return [*args, '-bitexact', '-f', muxer, '-']


def tapes(sdk, film, out):
    for mode, chain in [('split', ''), ('merge', CHAINS['split'])]:
        frames = subprocess.check_output(command(sdk / 'ffmpeg', film, chain)).splitlines()
        sizes = [int(line.split(b',')[4]) for line in frames if not line.startswith(b'#')]
        data = subprocess.check_output(command(sdk / 'ffmpeg', film, chain, 'data'))
        if sum(sizes) != len(data) or len(sizes) != (25 if mode == 'split' else 26):
            raise ValueError((mode, 'original packet schedule'))
        with (out / (mode + '.packets')).open('wb') as stream:
            stream.write(struct.pack('<I', len(sizes)))
            start = 0
            for size in sizes:
                stream.write(struct.pack('<I', size) + data[start:start+size])
                start += size


def build(study, args):
    root, core = study.output(args.cache), issuer(study, args)
    media = root / 'media'
    media.mkdir(parents=True, exist_ok=True)
    film = media / FILM
    if 'vp9-film' in args.inputs:
        shutil.copyfile(args.inputs['vp9-film'], film)
    elif not film.is_file():
        with urllib.request.urlopen(FATE) as reply:
            film.write_bytes(reply.read())
    sources = {arm: study.source(args.sources, role) for arm, role in [('separate', 'initial'), ('combined', 'winner')]}
    generated = {}
    for arm, port in sources.items():
        generated[arm] = root / 'providers' / arm
        provider(port, core, args.cc, generated[arm], 'bsf.vp9_superframe')
    receipts = []
    for origin in ORIGINS:
        sdk = vp9_audio_sdk(args, origin)
        area = root / origin
        area.mkdir(exist_ok=True)
        tapes(sdk, film, area)
        for arm in ('stock', 'native', 'separate', 'combined'):
            dest = area / arm
            dest.mkdir(exist_ok=True)
            if not (dest / 'ffmpeg').is_file():
                libs, providers = {}, []
                if arm != 'stock':
                    port = sources.get(arm, sources['separate']) / 'ports/ffmpeg/bsf/vp9_superframe'
                    patches, flags = [port / 'native.patch'], []
                    if arm in sources:
                        patches.append(port / 'ffmpeg.patch')
                        flags = ['-DCONFIG_LIBVIVE_VP9_SUPERFRAME=1', '-I' + str(generated[arm])]
                        providers = [generated[arm] / 'libvive_vp9_superframe.a']
                    libs = archives(sdk, dest, patches, flags)
                for unit in ('record', 'clock'):
                    link(sdk, dest / unit, libs, providers, HERE / (unit + '.c'))
                link(sdk, dest / 'ffmpeg', libs, providers, program='ffmpeg')
            receipts.append(dict(origin=origin, arm=arm, sdk=str(sdk), film=film.stat().st_size))
    (root / 'build.json').write_text(json.dumps(receipts, indent=2) + '\n')


def clock(path):
    ns, inputs, outputs, byte_count, observed = map(int, path.read_text().split())
    return dict(operation_ns=ns, input_packets=inputs, output_packets=outputs, output_bytes=byte_count, observed=observed)


def jobs(study, products, work):
    from model import Job
    root = study.output(products.cache)
    result = []
    for origin in ORIGINS:
        area = root / origin
        for stage, arms in [('initial', ('stock', 'native', 'separate')), ('selected', ('native', 'separate', 'combined'))]:
            loops = 2048 if stage == 'initial' else 8192
            for mode in (('split', 'merge') if stage == 'initial' else ('merge',)):
                tape = area / (mode + '.packets')
                timed = {a:[area/a/'clock', CHAINS[mode], tape, loops] for a in arms}
                qualify = {a:[area/a/'record', CHAINS[mode], tape, '1'] for a in arms}
                count = 25 if mode == 'split' else 26
                result.append(Job(f'{origin}-{stage}-packet-{mode}', timed, observation, loops * count,
                                  'AVBSF input packet', inner_timer=clock, qualification=qualify))
            for mode in (tuple(CHAINS) if stage == 'initial' else ('merge',)):
                cmds = {a:command(area/a/'ffmpeg', root/'media'/FILM, CHAINS[mode]) for a in arms}
                result.append(Job(f'{origin}-{stage}-command-{mode}', cmds, observation, 1,
                                  'complete FFmpeg framecrc remux', qualification=cmds))
    return result
