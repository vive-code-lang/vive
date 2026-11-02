"""Registered GIF, TIFF and palette timings with full-output qualification."""
import json
from pathlib import Path
import struct
import sys

from model import Job
from reservation_products.gif.media import PALETTES, encode_lzw

HERE = Path(__file__).resolve().parent
WRONG_PRIOR = {'solid-aba': 403200, 'sparse-aba': 13909, 'animated': 13909, 'stable': 0, 'unused-aba': 0}
DECODE = ['-nostdin', '-v', 'error', '-threads', '1', '-filter_threads', '1', '-f', 'gif', '-ignore_loop', '1']
PIXELS = ['-fps_mode', 'passthrough', '-pix_fmt', 'bgra', '-c:v', 'rawvideo', '-f', 'rawvideo', 'pipe:1']


def resident_clock(path):
    fields = list(map(int, path.read_text().split()))
    record = {'operation_ns': fields[-1], 'observed_pixels': fields[-3], 'check': fields[-2]}
    if len(fields) == 4:
        record['frames'] = fields[0]
    return record


def process_job(name, programs, arguments, source, pipe):
    destination = 'pipe:0' if pipe else source
    commands = {arm: [exe, *arguments(destination)] for arm, exe in programs.items()}
    return Job(name, commands, Path.read_bytes, 1, 'complete command',
               stdin_files={arm: source for arm in programs} if pipe else None,
               discard_timed_stdout=True)


def registered_lifecycle(name, programs, media, held, full, image):
    encode = name == 'gray-640x360x12'
    source = media/('movie.raw' if encode else name+'.packets')
    if encode:
        frames, width, height = 12, 640, 360
        reps = 2 if full else 1
    else:
        frames = struct.unpack_from('<I', source.read_bytes(), 4)[0]
        movie = HERE/'lifecycle/composited.gif' if name == 'composited' else media/(name+'.gif')
        width, height = struct.unpack_from('<HH', movie.read_bytes(), 6)
        full_reps = (4, 60) if image else (5, 80)
        reps = full_reps[name not in ('Newtons_cradle_animation_book_2', 'tc217')] if full else 1
    title = name if encode else f'{name}-held{held}'
    commands, qualify = {}, {}
    for arm, exe in programs.items():
        cmd = [exe.parent/'bench', 'encode' if encode else 'decode', source, held]
        commands[arm] = [*cmd, reps]
        qualify[arm] = [*cmd, 1, '--capture']
    return Job(title+('-full' if full else ''), commands, Path.read_bytes, frames*width*height*reps, 'pixel',
               inner_timer=resident_clock, qualification=qualify)


def lifecycle_jobs(programs, media, wanted, image=False):
    jobs = []
    for name in ('Newtons_cradle_animation_book_2', 'tc217', 'm4nb', 'composited', 'gray-640x360x12'):
        encode = name == 'gray-640x360x12'
        for held in ((0,) if encode else (0, 3)):
            base = name if encode else f'{name}-held{held}'
            for full in (False, True):
                if base+('-full' if full else '') in wanted:
                    jobs.append(registered_lifecycle(name, programs, media, held, full, image))
        if name == 'composited':
            continue
        source = media/('movie.raw' if encode else name+'.gif')
        for route in ('file', 'pipe'):
            title = name+'-'+route
            if title not in wanted:
                continue
            if encode:
                def arguments(src):
                    return ['-nostdin', '-v', 'error', '-threads', '1', '-filter_threads', '1', '-f', 'rawvideo',
                            '-pixel_format', 'gray', '-video_size', '640x360', '-framerate', '12', '-i', src,
                            '-frames:v', '12', '-c:v', 'gif', '-threads', '1', '-f', 'gif', 'pipe:1']
            else:
                def arguments(src):
                    return [*DECODE, '-i', src, *PIXELS]
            jobs.append(process_job(title, programs, arguments, source, route == 'pipe'))
    return jobs


def lzw_jobs(programs, media, wanted):
    cards = json.loads((media/'cards.json').read_text())
    jobs = []
    for fmt in ('gif', 'tiff'):
        for cohort in ('originals', 'generated'):
            for direction in ('decode', 'encode'):
                for full in (False, True):
                    group = fmt+'-'+cohort
                    suffix = '-full' if full else ''
                    title = group+'-'+direction+suffix
                    if title not in wanted:
                        continue
                    pixels = cards[group+suffix]['pixels']
                    reps = max(1, min(80, (1_600_000+pixels-1)//pixels)) if full else 1
                    commands, qualify = {}, {}
                    for arm, exe in programs.items():
                        if arm == 'first' and not full:
                            continue
                        cmd = [exe.parent/'bench', exe.parent/'codec.so', media/(group+suffix+'.bin'), direction]
                        commands[arm] = [*cmd, reps]
                        qualify[arm] = [*cmd, 1, '--capture']
                    jobs.append(Job(title, commands, Path.read_bytes, pixels*reps, 'decoded byte',
                                    inner_timer=resident_clock, qualification=qualify))
        for name in (('Newtons_cradle_animation_book_2.gif', 'tc217.gif') if fmt == 'gif'
                     else ('lzw_rgbf32le.tif', 'lzw_rgbaf32le.tif')):
            source = media/name
            for route in ('file', 'pipe'):
                title = name+'-'+route
                if title not in wanted:
                    continue
                def arguments(src):
                    return ['-nostdin', '-v', 'error', '-fflags', '+bitexact', '-threads', '1', '-f',
                            'gif' if fmt == 'gif' else 'tiff_pipe',
                            *(['-frame_size', source.stat().st_size] if fmt == 'tiff' and route == 'pipe' else []),
                            '-i', src, '-map', '0:v:0', '-threads:v', '1', '-c:v', 'rawvideo', '-flags:v',
                            '+bitexact', '-f', 'rawvideo', 'pipe:1']
                selected = {arm: exe for arm, exe in programs.items() if arm != 'first'}
                jobs.append(process_job(title, selected, arguments, source, route == 'pipe'))
        for route in ('file', 'pipe'):
            title = fmt+'-640x360x12-'+route
            if title in wanted:
                selected = {arm: exe for arm, exe in programs.items() if arm != 'first'}
                jobs.append(process_job(title, selected, lambda src: encode_lzw(fmt, src, 'gray', 640, 360, 12),
                                        media/'movie.raw', route == 'pipe'))
    return jobs


def palette_jobs(programs, media, wanted):
    jobs = []
    for name in PALETTES:
        for prior in (False, True):
            title = name+('-prior' if prior else '')
            if title not in wanted:
                continue
            arms = ['prior'] if prior else ['corrected-c', 'checked']
            raw, expected = media/(name+'.pal8'), media/(name+'.bgra')
            commands, qualify = {}, {}
            for arm in arms:
                exe = programs[arm]
                commands[arm] = [exe, '-nostdin', '-v', 'error', '-threads', '1', '-filter_threads', '1',
                                 '-f', 'rawvideo', '-pixel_format', 'pal8', '-video_size', '320x180',
                                 '-framerate', '10', '-i', raw, '-frames:v', '12', '-c:v', 'gif',
                                 '-threads', '1', '-f', 'gif', 'pipe:1']
                qualify[arm] = [sys.executable, HERE/'palette/qualify.py', exe, raw, expected,
                                WRONG_PRIOR[name] if prior else 0]
            jobs.append(Job(title, commands, Path.read_bytes, 12, 'frame',
                            qualification=qualify))
    return jobs


def jobs_for(study, products, work):
    from reservation_products.gif.formats import alpha_jobs, demux_jobs, parser_jobs, mux_jobs
    programs = {arm: study.exe(products, arm) for arm in study.manifest['arms']}
    media = study.output(products.cache)/'media'
    jobs = {'gif-lifecycle': lifecycle_jobs, 'gif-images': lambda p,m,w: lifecycle_jobs(p,m,w,image=True),
            'gif-lzw': lzw_jobs, 'gif-palette': palette_jobs, 'gif-alpha': alpha_jobs,
            'gif-demux': demux_jobs, 'gif-parser': parser_jobs, 'gif-mux': lambda p,m,w: mux_jobs(p,m,w,work)}
    return jobs[study.id](programs, media, products.requested_jobs)
