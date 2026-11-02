"""Measure the registered FFmpeg subtitle API and the two original FATE commands."""
import json
import os
from pathlib import Path
import shutil
import sys
from urllib.request import urlretrieve

from model import Job
from reservation_products.provider import checked_archive
from reservation_products.sdk import command, compile_unit, configured, link_tool

HERE = Path(__file__).resolve().parent
SHAPES = [(40, 1024, 22000, 0), (256, 512, 12000, 1),
          (2048, 128, 3000, 0), (4096, 64, 1200, 1)]
FILMS = [('pjs', 'PJS_capability_tester.pjs', []),
         ('subviewer1', 'SubViewer1_capability_tester.sub', ['-sub_charenc', 'windows-1250'])]


def build(study, args):
    project = study.source(args.sources, 'text-subtitles')
    root = study.output(args.cache)
    flags = json.loads((HERE/'configure.json').read_text())
    source, sdk = configured(root/'sdk', args.archive, args.cc, flags, args.jobs)
    for arm in args.arm or study.manifest['arms']:
        out = root/arm
        out.mkdir(parents=True, exist_ok=True)
        log = out/'build.log'
        objects, archives, cflags = [], [], []
        unit = 'libavcodec/textdec'
        source_file = source/(unit+'.c')
        overlay = out/'source'
        dest = overlay/(unit+'.c')
        dest.parent.mkdir(parents=True, exist_ok=True)
        if arm == 'corrected':
            command([sys.executable, HERE/'corrected.py', source_file, dest], out, log)
        if arm == 'checked':
            provider = out/'provider'
            archives.append(checked_archive(args, project, provider, 'text_subtitles'))
            shutil.copy2(source_file, dest)
            command(['git', 'apply', '--include='+unit+'.c', project/'ports/ffmpeg/text_subtitles/ffmpeg.patch'],
                    overlay, log, os.environ | {'GIT_CEILING_DIRECTORIES': str(overlay.parent)})
            cflags = ['-DCONFIG_LIBVIVE_TEXT_SUBTITLES=1', '-I'+str(provider)]
        if arm != 'stock':
            obj = out/'textdec.o'
            compile_unit(sdk, source, overlay, unit, obj, cflags, log)
            objects.append(obj)
        link_tool(sdk, 'ffmpeg', out/'ffmpeg', objects, archives, log)
        command([args.cc, '-O2', '-I'+str(sdk), '-I'+str(source), HERE/'held.c', *objects, *archives,
                 sdk/'libavcodec/libavcodec.a', sdk/'libavutil/libavutil.a', '-lm', '-lz', '-pthread',
                 '-o', out/'held'], out, log)
        (out/'registered.json').write_text(json.dumps({'provider':arm, 'codecs':['text','vplayer','stl','pjs','subviewer1'],
                                                       'upstream':'n8.1.1'})+'\n')


def clock(path):
    elapsed, total = map(int, path.read_text().split())
    return {'operation_ns':elapsed, 'rendered_ass_bytes':total}


def jobs(study, products, work):
    arms = {arm:study.exe(products, arm) for arm in study.manifest['arms']}
    result = []
    for codec in ('text', 'vplayer'):
        for n, bounded, original, style in SHAPES:
            for suffix, calls in (('', bounded), ('-full', original)):
                def held(mode):
                    return {arm:[exe.parent/'held', mode, codec, n, calls, style] for arm, exe in arms.items()}
                result.append(Job(f'held-{codec}-{n}'+suffix, held('time'), Path.read_bytes, calls,
                                  'decoded subtitle', inner_timer=clock, qualification=held('capture')))
    requested = products.requested_jobs or study.manifest['default_jobs']
    fate = Path(products.inputs.get('fate', products.cache/'media/fate'))
    for name, filename, options in FILMS:
        sample = fate/'sub'/filename
        if any(name+'-'+route in requested for route in ('file','pipe')) and not sample.is_file():
            sample.parent.mkdir(parents=True, exist_ok=True)
            urlretrieve('https://fate-suite.ffmpeg.org/sub/'+filename, sample)
        for route in ('file', 'pipe'):
            arg = sample if route == 'file' else 'pipe:0'
            cmds = {arm:[exe, '-nostdin','-v','error','-f',name,'-fflags','+bitexact','-flags','+bitexact',
                         '-threads','1',*options,'-i',arg,'-c:s','ass','-flags','+bitexact','-f','ass','-']
                    for arm, exe in arms.items()}
            result.append(Job(name+'-'+route, cmds, Path.read_bytes, 1, 'complete command',
                              stdin_files={arm:sample for arm in arms} if route=='pipe' else None))
    return result
