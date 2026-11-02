"""Run FFmpeg's actual registered color slice and complete framecrc command."""
import importlib.util
from pathlib import Path
import subprocess

from model import Job, ROOT
from reservation_products.filters import common
from reservation_products.filters.build import build

SLICES = [('colorkey', 'rgba'), ('colorkey', 'rgba64le'), ('colorhold', 'rgba'), ('colorhold', 'bgra64le'),
          ('chromahold', 'yuv420p'), ('chromahold', 'yuv444p16le'), ('chromakey', 'yuva420p'), ('chromakey', 'yuva444p10le')]
COMMANDS = {('colorkey', 'rgba'), ('colorkey', 'rgba64le'), ('colorhold', 'rgba'), ('chromahold', 'yuv420p')}
ROLES = ('stock', 'prior', 'selected')
SIZE = '720x576'
SETTINGS = 'color=0x188f37:similarity=0.18:blend=0.55'


def phase_movie(work):
    spec = importlib.util.spec_from_file_location('vive_color_phases', ROOT/'ports/ffmpeg/h264_mc_chroma/fixtures.py')
    fixtures = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(fixtures)
    path = work/'phases-yuv420p.h264'
    path.write_bytes(fixtures.stream(8, 1, 8))
    return path


def jobs(study, products, work):
    result = []
    movie = phase_movie(work)
    for origin in common.ORIGINS:
        for name, fmt in SLICES:
            base = f'{origin}-{name}-{fmt}'
            cli = lambda role: study.exe(products, f'{origin}-{role}-cli')
            pre = ['-v', 'error', '-threads', '1', '-filter_threads', '1']
            scale = 'scale=720:576:flags=bitexact+accurate_rnd,format='+fmt
            selected = name+'=0x188f37:0.18:0.55'
            suffix = ['-threads:v', '1', '-c:v', 'rawvideo']
            if common.requested(products, base+'-slice'):
                raw = work/f'{origin}-{fmt}.raw'
                if not raw.exists():
                    subprocess.run([cli('stock'), *pre, '-i', movie, '-frames:v', '1', '-vf', scale,
                                    *suffix, '-f', 'rawvideo', '-y', raw], check=True)
                cmds = {r:[study.exe(products, f'{origin}-{r}'), name, fmt, SETTINGS, raw, 720, 576, 3, 4] for r in ROLES}
                proof = {r:[cli(r), *pre, '-f', 'rawvideo', '-pixel_format', fmt, '-video_size', SIZE, '-i', raw,
                            '-vf', selected, '-frames:v', '1', *suffix, '-f', 'rawvideo', 'pipe:1'] for r in ROLES}
                result.append(Job(base+'-slice', cmds, Path.read_bytes, 12, 'registered frame pulls',
                                  inner_timer=common.slice_clock, qualification=proof, operation_units=3))
            if (name, fmt) in COMMANDS and common.requested(products, base+'-cli'):
                cmds = {r:[cli(r), *pre, '-i', movie, '-frames:v', '12', '-vf', scale+','+selected, *suffix,
                           '-f', 'framecrc', 'pipe:1'] for r in ROLES}
                result.append(Job(base+'-cli', cmds, Path.read_bytes, 12, 'decoded and filtered frames'))
    return result
