"""Replay both original AVI movies through registered CYUV/Aura decoders and FFmpeg."""
from functools import partial
from pathlib import Path
import importlib.util
import json
import os
import shutil
import subprocess
import sys
import tarfile
import tempfile

from model import Job
from reservation_products.images.download import fetch
from reservation_products.images.linked_client import link
from registered import exact


def source_module(name, file):
    spec = importlib.util.spec_from_file_location(name, file)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def build(study, args):
    port = study.source(args.sources, 'port')/'ports/ffmpeg/cyuv'
    output = study.output(args.cache)
    for arm in args.arm or study.manifest['arms']:
        origin, mode = arm.split('-')
        archive = args.archive
        if origin == 'release':
            archive = args.tools.get('release') or fetch(args.cache/'ffmpeg-8.1.1.tar.xz',
                        'https://ffmpeg.org/releases/ffmpeg-8.1.1.tar.xz')
        sdk = output/'sdk'/origin
        actor = output/arm
        actor.mkdir(exist_ok=True, parents=True)
        # The original driver's extractor accepts only the Git codeload directory.
        # Its build entry point also accepts an already unpacked source tree.
        if origin == 'release':
            source = sdk/('src-'+mode)
            if not source.is_dir():
                sdk.mkdir(parents=True, exist_ok=True)
                with tempfile.TemporaryDirectory(dir=sdk) as temp, tarfile.open(archive) as bundle:
                    bundle.extractall(temp, filter='data')
                    next(Path(temp).iterdir()).rename(source)
        command = [sys.executable, port/'build.py', mode, '--out', sdk, '--archive', archive,
                   '--core', args.core, '--native', args.native_c, '--cc', args.cc, '-j', str(args.jobs)]
        if origin == 'git' and mode == 'vive':
            command.append('--local-exports')
        subprocess.run(command, check=True, env=os.environ | {'VIVE_STDLIB': str(args.core/'std')})
        for program in ('ffmpeg', 'ffprobe'):
            shutil.copy2(sdk/mode/program, actor/program)
        link(study.source(args.sources,'port'),sdk/mode,port/'resident.c',actor/'resident',actor/'link.log')


def resident_observation(expected, path):
    report = json.loads(path.read_text())
    observed = {key:report[key] for key in expected}
    if observed != expected:
        raise ValueError(f'{path.name} reports {observed}, expected {expected}')
    return observed


def resident_time(path):
    return {'operation_ns':json.loads(path.read_text())['elapsed_ns']}


def jobs(study, products, work):
    port = study.source(products.sources, 'port')/'ports/ffmpeg/cyuv'
    decoder = source_module('cyuv_pixels', port/'pixels.py')
    actors = {name:study.exe(products,name) for name in study.manifest['arms']}
    reference = next(iter(actors.values())).with_name('ffprobe')
    media = products.inputs.get('media', products.cache/'historical/samples')
    result = []
    for codec, (relative, width, height, frames) in decoder.FILMS.items():
        film = products.inputs.get(codec) or fetch(media/relative,
                                                    'https://fate-suite.ffmpeg.org/'+relative)
        probe = subprocess.check_output([reference, '-v', 'error', '-f', 'avi', '-i', film, '-select_streams', 'v:0',
                                        '-show_packets', '-show_streams', '-show_data', '-show_entries',
                                        'stream=codec_name,width,height,pix_fmt:packet=size,data', '-of', 'json'])
        stream, packets = decoder.packet_bytes(json.loads(probe))
        if (stream['codec_name'], stream['width'], stream['height'], stream['pix_fmt']) != (codec,width,height,'yuv411p'):
            raise ValueError(f'{film} has the wrong video stream')
        if [len(p) for p in packets[frames:]] != ([13984] if codec=='aura' else []):
            raise ValueError(f'{film} has an unexpected truncated-packet history')
        pixels = b''.join(decoder.pixels(codec,width,height,p) for p in packets[:frames])
        golden = work/(codec+'.yuv411p')
        golden.write_bytes(pixels)
        expected = dict(packets=len(packets), frames=frames, invalid=len(packets)-frames, bytes=len(pixels), repeat=8)
        resident = {name:[exe.with_name('resident'), film, golden, 8, 'clock'] for name,exe in actors.items()}
        proof = {name:[*argv[:-1],'proof'] for name,argv in resident.items()}
        result.append(Job(codec+'-resident',resident,partial(resident_observation,expected),8*len(packets),
                          'source packet',inner_timer=resident_time,qualification=proof))
        for transport in ('file','stdin'):
            source = film if transport=='file' else 'pipe:0'
            args = ['-nostdin','-threads','1','-v','error','-f','avi','-i',source,'-map','0:v:0','-an','-fps_mode',
                    'passthrough','-threads','1','-c:v','rawvideo','-pix_fmt','yuv411p','-f','rawvideo','pipe:1']
            commands = {name:[exe,*args] for name,exe in actors.items()}
            stdin = {name:film for name in actors} if transport=='stdin' else None
            result.append(Job(codec+'-'+transport,commands,partial(exact,pixels),1,'complete FFmpeg command',stdin_files=stdin))
    return result
