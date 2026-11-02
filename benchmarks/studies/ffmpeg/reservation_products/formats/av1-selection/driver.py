# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Replay the S9 reader and the S8/S9 external/local AV1 MP4 writer comparison."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import urllib.request

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from sdk import ORIGINS, archives, issuer, link, observation, vp9_audio_sdk

FATE = ('https://raw.githubusercontent.com/luke-cha/fate-suite/'
        '2ce757f11e2c5fbf74ff470bb3db71212f2dc7fa/video/av1/')


def remux(app, movie, dest):
    return [app, '-nostdin', '-v', 'error', '-y', '-f', 'ivf', '-i', movie, '-map', '0:v:0',
            '-map_metadata', '-1', '-c', 'copy', '-fflags', '+bitexact', '-bitexact', '-f', 'mp4', dest]


def build(study, args):
    root, core = study.output(args.cache), issuer(study, args)
    data = json.loads((HERE / 'operands.json').read_text())
    media = root / 'media'
    media.mkdir(parents=True, exist_ok=True)
    for name, value in data['fields'].items():
        (media / name).write_bytes(bytes.fromhex(value))
    for name in data['original_mp4_outputs']:
        dest = media / name
        if name[:-4] in args.inputs:
            shutil.copyfile(args.inputs[name[:-4]], dest)
        elif name == 'r210-source.ivf':
            shutil.copyfile(HERE.parent / 'av1' / name, dest)
        elif not dest.is_file():
            with urllib.request.urlopen(FATE + name[:-4] + '.mp4') as reply:
                dest.write_bytes(reply.read())
    generated = {}
    compile_provider = ('import sys; from pathlib import Path; from av1_obu.build import library; '
                        'core=Path(sys.argv[1]); library(Path(sys.argv[2]),core,core/".lake/build/bin/nativeC",'
                        'sys.argv[3],local_exports=sys.argv[4]=="local")')
    for stage, role in [('s8', 'prior'), ('s9', 'selected')]:
        port = study.source(args.sources, role)
        for binding in ('external', 'local'):
            arm = stage + '-' + binding
            dest = root / 'providers' / arm
            subprocess.run([sys.executable, '-c', compile_provider, core, dest, args.cc, binding], check=True,
                           env=dict(os.environ, PYTHONPATH=str(port / 'ports/ffmpeg'), VIVE_STDLIB=str(port / 'core/std')))
            generated[arm] = (dest, port / 'ports/ffmpeg/av1_obu/ffmpeg.patch')
    receipts = []
    for origin in ORIGINS:
        sdk = vp9_audio_sdk(args, origin)
        for arm in ('stock', *generated):
            dest = root / origin / arm
            dest.mkdir(parents=True, exist_ok=True)
            if not (dest / 'ffmpeg').is_file():
                libs, providers = {}, []
                if arm != 'stock':
                    provider, patch = generated[arm]
                    libs = archives(sdk, dest, patch, ['-DCONFIG_LIBVIVE_AV1_OBU=1', '-I' + str(provider)])
                    providers = [provider / 'libvive_av1_obu.a']
                for unit in ('clock', 'probe'):
                    link(sdk, dest / unit, libs, providers, HERE / (unit + '.c'))
                link(sdk, dest / 'ffmpeg', libs, providers, program='ffmpeg')
            for name, expected in data['original_mp4_outputs'].items():
                wire = dest / (name[:-4] + '.mp4')
                subprocess.run(remux(dest / 'ffmpeg', media / name, wire), check=True)
                if observation(wire) != expected:
                    raise ValueError((origin, arm, name, 'original complete MP4 output'))
            receipts.append(dict(origin=origin, arm=arm, sdk=str(sdk), original_mp4_outputs=len(data['original_mp4_outputs'])))
    (root / 'build.json').write_text(json.dumps(receipts, indent=2) + '\n')


def clock(path):
    ns, calls, checksum = map(int, path.read_text().split())
    return dict(operation_ns=ns, sequence_calls=calls, field_checksum=checksum)


def jobs(study, products, work):
    from model import Job
    root = study.output(products.cache)
    data = json.loads((HERE / 'operands.json').read_text())
    result = []
    for origin in ORIGINS:
        for shape, fields in data['cases'].items():
            inputs = [root/'media'/name for name in fields]
            arms = ('stock', 's9-external', 's9-local')
            timed = {a:[root/origin/a/'clock', 'sequence', 32768, *inputs] for a in arms}
            qualify = {a:[root/origin/a/'probe', *inputs] for a in arms}
            result.append(Job(f'{origin}-sequence-{shape}', timed, observation, 32768 * len(fields),
                              'AV1 sequence header', inner_timer=clock, qualification=qualify))
        for name in data['original_mp4_outputs']:
            timed, qualify = {}, {}
            for arm in ('s8-external', 's8-local', 's9-external', 's9-local'):
                dest = work / f'{origin}-{arm}-{name[:-4]}.mp4'
                timed[arm] = remux(root/origin/arm/'ffmpeg', root/'media'/name, dest)
                qualify[arm] = [sys.executable, HERE.parent/'witness.py', dest, '--', *timed[arm]]
            result.append(Job(f'{origin}-remux-{name[:-4]}', timed, observation, 1,
                              'complete FFmpeg MP4 remux', qualification=qualify))
    return result
