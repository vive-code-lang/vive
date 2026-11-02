# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Run the installed selector APIs and complete FFmpeg/FFprobe stream selection."""
import gzip
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from sdk import ORIGINS, archives, issuer, link, run, sdk
from .corpus import selectors

SPECS = ('a', 'a:1', 'p:101:a:0', 'g:#17:a:0', 'm:language:eng', 'u')


def build(study, args):
    root, port = study.output(args.cache), study.source(args.sources, 'port')
    core = issuer(study, args)
    provider = root / 'provider'
    archive = provider / 'libvive_stream_specifier.a'
    if not archive.is_file():
        script = "from stream_specifier.build import library; from pathlib import Path; import sys; " \
                 "library(Path(sys.argv[1]),Path(sys.argv[2]),sys.argv[3],Path(sys.argv[4]))"
        run([sys.executable, '-c', script, provider, core / '.lake/build/bin/nativeC', args.cc, core / 'runtime'],
            env=dict(os.environ, PYTHONPATH=str(port / 'ports/ffmpeg'), VIVE_STDLIB=str(port / 'core/std')))
    media = root / 'media'
    media.mkdir(exist_ok=True)
    (media / 'tracks.mkv').write_bytes(gzip.decompress((HERE / 'tracks.mkv.gz').read_bytes()))
    (media / 'selectors.txt').write_text('\n'.join(selectors()) + '\n')
    receipts = []
    for origin in ORIGINS:
        stock = sdk(args, origin)
        if not (media / '64-audio.mkv').is_file():
            mappings = [word for i in range(64) for word in ('-map', '0:a:' + str(i % 2))]
            run([stock / 'ffmpeg', '-v', 'error', '-y', '-i', media / 'tracks.mkv', *mappings,
                 '-c', 'copy', '-f', 'matroska', media / '64-audio.mkv'])
        for arm in ('stock', 'checked'):
            dest = root / origin / arm
            dest.mkdir(parents=True, exist_ok=True)
            if not (dest / 'ffmpeg').is_file():
                libs = {} if arm == 'stock' else archives(stock, dest,
                    port / 'ports/ffmpeg/stream_specifier/ffmpeg.patch',
                    ['-DCONFIG_LIBVIVE_STREAM_SPECIFIER=1', '-I' + str(provider)])
                roots = [] if arm == 'stock' else [archive]
                link(stock, dest / 'client', libs, roots, HERE / 'client.c',
                     objects=('fftools/cmdutils.o', 'fftools/opt_common.o'))
                for prog in ('ffprobe', 'ffmpeg'):
                    link(stock, dest / prog, libs, roots, program=prog)
            receipts.append(dict(origin=origin, arm=arm, sdk=str(stock), streams=11, selectors=len(selectors())))
    (root / 'build.json').write_text(json.dumps(receipts, indent=2) + '\n')


def observe(path):
    return dict(bytes=path.stat().st_size, sha256=hashlib.sha256(path.read_bytes()).hexdigest())


def timers(path):
    score, public, tools = map(int, path.read_text().split())
    return dict(operation_ns=public + tools, public_matcher_ns=public, fftools_matcher_ns=tools, total_matches=score)


def jobs(study, products, work):
    from model import Job
    root = study.output(products.cache)
    rounds = int(os.environ.get('VIVE_SELECTOR_CALLS', '1024'))
    media = root / 'media'
    jobs = []
    for origin in ORIGINS:
        programs = {arm:root / origin / arm for arm in ('stock', 'checked')}
        for index, spec in enumerate(SPECS):
            commands = {arm:[dest / 'client', 'clock', spec, rounds] for arm,dest in programs.items()}
            qualification = {arm:[dest / 'client'] for arm,dest in programs.items()}
            jobs.append(Job(f'{origin}-api-{index}', commands, observe, rounds * 11, 'stream',
                inner_timer=timers, qualification=qualification, stdin_files={arm:media / 'selectors.txt' for arm in programs}))
        for label, file, index in (('three', 'tracks.mkv', 1), ('sixty-four', '64-audio.mkv', 63)):
            for prog in ('ffprobe', 'ffmpeg'):
                tail = (['-v','error','-select_streams',f'a:{index}','-show_packets','-show_entries',
                         'packet=stream_index,pts,duration,size','-of','csv=p=0','-i',media / file] if prog == 'ffprobe' else
                        ['-nostdin','-v','error','-i',media / file,'-map',f'0:a:{index}','-c','copy','-bitexact',
                         '-f','framecrc','-'])
                jobs.append(Job(f'{origin}-{prog}-{label}', {arm:[dest / prog, *tail] for arm,dest in programs.items()},
                                observe, 1, 'complete process'))
    return jobs
