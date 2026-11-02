# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Time the R58 registered audio demuxer headers and whole FFmpeg file/pipe decode jobs."""
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from sdk import ORIGINS, archives, issuer, link, observation, provider, sdk
from .media import restore

ARMS = ('stock', 'matched', 'checked')
MOVIES = {'ircam': ('fate-audiogen', 'short-float', 'long-stereo'),
          'sox': ('fate-audiogen', 'short-comment', 'long-three-channel')}


def stock_sdk(args, origin):
    codecs = ['pcm_' + kind + endian for kind in ('s16', 's24', 's32', 'f32', 'f64')
              for endian in ('le', 'be')] + ['pcm_s8', 'pcm_alaw', 'pcm_mulaw']
    options = ['--disable-autodetect', '--disable-everything', '--disable-debug', '--enable-version3',
               '--disable-doc', '--disable-ffplay', '--enable-pic', '--enable-protocol=file,pipe',
               '--enable-avfilter', '--enable-filter=aresample,aformat,asetpts,atrim',
               '--enable-encoder=' + ','.join(codecs), '--enable-decoder=' + ','.join(codecs),
               '--enable-demuxer=' + ','.join(['ircam', 'sox', 'wav', *codecs]),
               '--enable-muxer=' + ','.join(['ircam', 'sox', 'wav', 'crc', 'framecrc', 'null', *codecs])]
    return sdk(args, origin, 'format-ircam-sox-sdks', options=options)


def build(study, args):
    root, port, core = study.output(args.cache), study.source(args.sources, 'port'), issuer(study, args)
    generated = root / 'provider'
    for package in MOVIES:
        provider(port, core, args.cc, generated, package)
    pcm = ('from pathlib import Path; import sys; from pcm.format.build import library; '
           'core=Path(sys.argv[1]); library(Path(sys.argv[2]),core,sys.argv[3],native=core/".lake/build/bin/nativeC")')
    subprocess.run([sys.executable, '-c', pcm, core, generated, args.cc], check=True,
                   env=dict(os.environ, PYTHONPATH=str(port / 'ports/ffmpeg'), VIVE_STDLIB=str(port / 'core/std')))
    ff = port / 'ports/ffmpeg'
    fixed = [ff / name / 'native-fixes.patch' for name in MOVIES]
    checked = [ff / p / 'ffmpeg.patch' for p in ('avformat/packet', 'pcm/format', 'ircam', 'sox')]
    receipts = []
    for origin in ORIGINS:
        sdk = stock_sdk(args, origin)
        restore(root / origin / 'media', sdk)
        for arm in ARMS:
            dest = root / origin / arm
            dest.mkdir(parents=True, exist_ok=True)
            if not (dest / 'ffmpeg').is_file():
                libs, providers = {}, []
                if arm == 'matched':
                    libs = archives(sdk, dest, fixed, [])
                if arm == 'checked':
                    flags = ['-I' + str(generated), '-I' + str(ff / 'pcm/format'),
                             '-DCONFIG_LIBVIVE_IRCAM=1', '-DCONFIG_LIBVIVE_SOX_FORMAT=1',
                             '-DCONFIG_LIBVIVE_PCM_FORMAT=1']
                    libs = archives(sdk, dest, checked + fixed, flags)
                    providers = [generated / ('libvive_' + n + '.a') for n in ('ircam', 'sox_format', 'pcm_format')]
                for fmt in MOVIES:
                    wraps = ['avformat_new_stream'] + (['av_dict_set'] if fmt == 'sox' else [])
                    link(sdk, dest / fmt, libs, providers, HERE / (fmt + '.c'), wraps=wraps)
                link(sdk, dest / 'ffmpeg', libs, providers, program='ffmpeg')
            receipts.append(dict(origin=origin, arm=arm, sdk=str(sdk), compiler='29176212064c',
                                 source=study.manifest['sources']['port']['revision']))
    (root / 'build.json').write_text(json.dumps(receipts, indent=2) + '\n')


def clock(path):
    elapsed, block_align_total = map(int, path.read_text().split())
    return dict(operation_ns=elapsed, block_align_total=block_align_total)


def jobs(study, products, work):
    from model import Job
    root = study.output(products.cache)
    loops = json.loads((HERE / 'original-loops.json').read_text())
    result = []
    for origin in ORIGINS:
        for fmt, names in MOVIES.items():
            for name in names:
                movie = root / origin / 'media' / (name + '.' + fmt)
                repeats = loops[fmt][origin][name]
                clients = {arm: root / origin / arm / fmt for arm in ARMS}
                timing = {arm: [client, 'bench', movie, repeats] for arm, client in clients.items()}
                qualify = {arm: [sys.executable, HERE / 'qualify.py', client, movie] for arm, client in clients.items()}
                prefix = f'{origin}-{fmt}-{name}'
                result.append(Job(prefix + '-header', timing, observation, repeats, 'registered header',
                                  inner_timer=clock, qualification=qualify))
                for route in ('file', 'pipe'):
                    input_name = movie if route == 'file' else 'pipe:0'
                    commands = {arm: [root / origin / arm / 'ffmpeg', '-nostdin', '-v', 'error', '-f', fmt,
                                      '-i', input_name, '-map', '0:a:0', '-threads:a', '1', '-c:a', 'pcm_s32le']
                                for arm in ARMS}
                    timing = {arm: [*cmd, '-f', 'null', '-'] for arm, cmd in commands.items()}
                    qualify = {arm: [*cmd, '-f', 's32le', 'pipe:1'] for arm, cmd in commands.items()}
                    stdin = {arm: movie for arm in ARMS} if route == 'pipe' else None
                    result.append(Job(prefix + '-' + route, timing, observation, 1, 'complete FFmpeg decode',
                                      qualification=qualify, stdin_files=stdin, discard_timed_stdout=True))
    return result
