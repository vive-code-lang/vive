"""FFmpeg packet, parser and independent GIF image measurements."""
import json
from pathlib import Path
import sys

from model import Job
from reservation_products.gif.media import FATE

HERE = Path(__file__).resolve().parent
PARSER = {'newton-4096': ('Newtons_cradle_animation_book_2', 4096, 260),
          'tc217-255': ('tc217', 255, 250), 'newton-7': ('Newtons_cradle_animation_book_2', 7, 5),
          'm4nb-1': ('m4nb', 1, 100)}


def alpha_jobs(programs, media, wanted):
    jobs = []
    raw = media/'standalone.pal8'
    for route in ('file', 'pipe'):
        for prior in (False, True):
            title = 'standalone-'+('prior-' if prior else '')+route
            if title not in wanted:
                continue
            commands, qualify = {}, {}
            for arm in (['prior'] if prior else ['corrected-c', 'checked']):
                exe = programs[arm]
                commands[arm] = [exe, '-nostdin', '-v', 'error', '-threads', '1', '-filter_threads', '1',
                                 '-f', 'rawvideo', '-pixel_format', 'pal8', '-video_size', '320x180',
                                 '-framerate', '12', '-i', 'pipe:0' if route == 'pipe' else raw, '-frames:v', '12',
                                 '-c:v', 'gif', '-threads', '1', '-gifimage', '1', '-global_palette', '1',
                                 '-f', 'framecrc', 'pipe:1']
                qualify[arm] = [sys.executable, HERE/'alpha/qualify.py', exe, raw, route, arm]
            jobs.append(Job(title, commands, Path.read_bytes, 12, 'standalone image', qualification=qualify,
                            stdin_files={arm: raw for arm in commands} if route == 'pipe' else None))
    return jobs


def demux_clock(path):
    elapsed, digest, size, packets, reads, seeks = map(int, path.read_text().split())
    return dict(operation_ns=elapsed, check=digest, packet_bytes=size, packets=packets, avio_reads=reads, avio_seeks=seeks)


def demux_jobs(programs, media, wanted, arms=('corrected-c', 'first', 'checked')):
    jobs = []
    modes = {'seek-header': (1, 0, 0), 'stream-header': (0, 17, 0), 'seek-raw': (1, 0, 1),
             'seek-parsed': (1, 0, 2), 'chunk-header': (1, 17, 0)}
    historical = json.loads((HERE/'demux/loops.json').read_text())
    for name in [Path(file).stem for file in FATE['gif']]+['short-blocks', 'full-blocks', 'resync']:
        natural = name+'.gif' in FATE['gif']
        for mode in (['seek-header', 'stream-header', 'seek-raw', 'seek-parsed'] if natural
                     else ['seek-header', 'chunk-header']):
            for full in (False, True):
                title = 'resident-'+name+'-'+mode+('-full' if full else '')
                if title not in wanted:
                    continue
                source = media/(name+('-full' if full and not natural else '')+'.gif')
                reps = historical[name+'/'+mode] if full else 1
                commands, qualify = {}, {}
                for arm in arms:
                    cmd = [programs[arm].parent/'bench', source]
                    commands[arm] = [*cmd, reps, *modes[mode]]
                    qualify[arm] = [*cmd, 1, *modes[mode], '--capture']
                jobs.append(Job(title, commands, Path.read_bytes, reps, 'AVFormat input',
                                qualification=qualify, inner_timer=demux_clock))
        if natural:
            for route in ('file', 'pipe'):
                title = 'ffprobe-'+name+'-'+route
                if title not in wanted:
                    continue
                source = media/(name+'.gif')
                commands = {arm: [programs[arm].parent/'ffprobe', '-v', 'error', '-f', 'gif', '-i',
                                  'pipe:0' if route == 'pipe' else source, '-show_packets', '-show_streams',
                                  '-of', 'compact'] for arm in arms}
                jobs.append(Job(title, commands, Path.read_bytes, 1, 'FFprobe command',
                                stdin_files={arm: source for arm in arms} if route == 'pipe' else None))
    return jobs


def parser_clock(path):
    elapsed, packets, check = map(int, path.read_text().split())
    return dict(operation_ns=elapsed, packets=packets, check=check)


def parser_jobs(programs, media, wanted):
    jobs = []
    for name, (file, chunk, historical_reps) in PARSER.items():
        for full in (False, True):
            for pristine in (False, True):
                title = name+('-full' if full else '')+('-pristine' if pristine else '')
                if title not in wanted:
                    continue
                source = media/(file+'.gif')
                reps = historical_reps if full else 1
                commands, qualify = {}, {}
                for arm in (['stock'] if pristine else ['corrected-c', 'checked', 'short']):
                    cmd = [programs[arm].parent/'bench', source, chunk]
                    commands[arm] = [*cmd, reps]
                    qualify[arm] = [*cmd, 1, '--capture']
                jobs.append(Job(title, commands, Path.read_bytes, source.stat().st_size*reps, 'input byte',
                                qualification=qualify, inner_timer=parser_clock))
    for name, file, pipe in [('ffmpeg-copy-file', 'Newtons_cradle_animation_book_2', False),
                             ('ffmpeg-copy-pipe', 'tc217', True), ('ffmpeg-one-byte', 'm4nb', True)]:
        for pristine in (False, True):
            title = name+('-pristine' if pristine else '')
            if title not in wanted:
                continue
            source = media/(file+'.gif')
            arms = ['stock'] if pristine else ['corrected-c', 'checked', 'short']
            fmt = ['-f', 'image2pipe', '-c:v', 'gif', '-frame_size', '1'] if name == 'ffmpeg-one-byte' else [
                '-f', 'gif', '-ignore_loop', '1']
            commands = {arm: [programs[arm], '-nostdin', '-v', 'error', '-threads', '1', *fmt, '-i',
                              'pipe:0' if pipe else source, '-c:v', 'copy', '-f', 'framecrc', 'pipe:1'] for arm in arms}
            jobs.append(Job(title, commands, Path.read_bytes, 1, 'FFmpeg packet-copy command',
                            stdin_files={arm: source for arm in arms} if pipe else None))
    return jobs


def mux_clock(path):
    clips, packets, size, elapsed = map(int, path.read_text().split())
    return dict(operation_ns=elapsed, clips=clips, packets=packets, muxed_bytes=size)


def mux_jobs(programs, media, wanted, work, arms=('corrected-c', 'initial', 'duration', 'controller', 'checked')):
    jobs = []
    all_files = [media/name for name in sorted(FATE['gif'])]
    for title, files, repeats, packets in [('resident-small', [media/'m4nb.gif'], 1, 5),
                                           ('resident-all', all_files, 1, 226), ('resident-all-full', all_files, 100, 226)]:
        if title in wanted:
            commands = {arm: [programs[arm].parent/'bench', repeats, *files] for arm in arms}
            qualify = {arm: [programs[arm].parent/'bench', '--capture', *files] for arm in arms}
            jobs.append(Job(title, commands, Path.read_bytes, repeats*packets, 'written AVPacket',
                            qualification=qualify, inner_timer=mux_clock))
    for cohort, files in [('m4nb', [media/'m4nb.gif']), ('all', all_files)]:
        for route in ('file', 'pipe'):
            title = 'remux-'+cohort+'-'+route
            if title not in wanted:
                continue
            commands, qualify = {}, {}
            for arm in arms:
                prefix = [sys.executable, HERE/'mux/commands.py', programs[arm], route, work/(arm+'-mux.gif')]
                commands[arm] = [*prefix, 'time', *files]
                qualify[arm] = [*prefix, 'capture', *files]
            jobs.append(Job(title, commands, Path.read_bytes, len(files), 'complete remux',
                            qualification=qualify, inner_timer=lambda path: json.loads(path.read_text())))
    return jobs
