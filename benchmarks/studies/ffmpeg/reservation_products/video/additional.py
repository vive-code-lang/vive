# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Registered VP6 and VC-3 callers using the original compressed films."""
from pathlib import Path
import subprocess
from urllib.request import urlopen

from model import Job
from reservation_products.video.receiver import program, requested

FATE = 'https://fate-suite.ffmpeg.org/'
SAMPLES = 'https://samples.ffmpeg.org/'
FILMS = {
    'ea-second': SAMPLES + 'game-formats/ea-vp6/MovieSkirmishGondor.vp6',
    'gondor': SAMPLES + 'game-formats/ea-vp6/MovieSkirmishGondor.vp6',
    'g36': FATE + 'ea-vp6/g36.vp6',
    'potter': FATE + 'vp5/potter512-400-partial.avi',
    'flash': FATE + 'flash-vp6/clip1024.flv',
    'casino': SAMPLES + 'archive/all/unknown+unknown+unknown+unknown+casinoroyale_210.viv',
    'alpha': FATE + 'flash-vp6/300x180-Scr-f8-056alpha.mov',
    'hr': FATE + 'dnxhd/dnxhr_cid1274.dnxhr',
    '444': FATE + 'dnxhd/dnxhr444_cid1270.mov',
    'interlace': FATE + 'dnxhd/dnxhd100_cid1260.mov',
    'tall': FATE + 'dnxhd/prefix-256x1536.dnxhr',
}


def film(products, name):
    if name in products.inputs:
        return products.inputs[name]
    media = products.cache / 'historical/video-media'
    media.mkdir(parents=True, exist_ok=True)
    dest = media / FILMS[name].rsplit('/', 1)[1]
    if not dest.is_file():
        with urlopen(FILMS[name], timeout=90) as response:
            dest.write_bytes(response.read())
    return dest


def output(path):
    body = path.read_bytes()
    if not body:
        raise ValueError('The registered client returned no active data')
    return body


def vp6_tape(study, products, directory, name):
    source = film(products, name)
    if source.suffix == '.pkt':
        return source
    if name == 'casino':
        avi = directory / 'casino.avi'
        remux = products.inputs.get('vividas-ffmpeg', 'ffmpeg')
        subprocess.run([remux, '-v','error','-nostdin','-y','-i', source, '-map','0:v:0',
                        '-c','copy', avi], check=True)
        source = avi
    tape = directory / (name + '.pkt')
    subprocess.run([program(study,products,'stock','registered'), 'dump',source,tape],
                   check=True, stdout=subprocess.DEVNULL)
    return tape


def packet_decodes(study, products, work, films, client='registered', prefix=''):
    jobs = []
    for name, frames in films:
        label = prefix + name + '-' + str(frames)
        if not requested(products, label):
            continue
        tape = vp6_tape(study, products, work, name)
        command, qualification = {}, {}
        for arm in study.manifest['arms']:
            exe = program(study,products,arm,client)
            args = [tape, '0', '0', str(frames), '-1']
            qualification[arm] = [exe, 'decode', *args]
            command[arm] = [exe, 'bench', *args, '2']
        def timer(path, expected=frames):
            repeats, count, elapsed = map(int, path.read_text().split())
            if (repeats, count) != (2, expected):
                raise ValueError('The registered decode did not consume every packet twice')
            return {'operation_ns': elapsed, 'frames': repeats * count}
        jobs.append(Job(label, command, output, 2*frames, 'frame', timer, qualification=qualification))
    return jobs



def vp6(study, products, work):
    return packet_decodes(study,products,work,[('ea-second',36),('casino',36),('alpha',36)])


def vp56(study, products, work):
    return packet_decodes(study,products,work,[(film,12) for film in ('g36','gondor','potter','alpha','casino','flash')])

def packet_reader(study, products, work):
    jobs = []
    for name in ('hr','444','tall'):
        for label, chunk, seekable in [('file',32768,1),('stream',47,0)]:
            job = name + '-' + label
            if not requested(products,job):
                continue
            media = film(products, name)
            commands, qualify, outputs = {}, {}, {}
            for arm in study.manifest['arms']:
                exe = program(study,products,arm,'registered')
                outputs[arm] = work / (job + '-' + arm + '.records')
                commands[arm] = [exe, media, str(chunk), str(seekable), '2', '-']
                qualify[arm] = [exe, media, str(chunk), str(seekable), '1', outputs[arm]]
            pilot = subprocess.check_output(commands['stock'], text=True).split()
            units = int(pilot[1])
            def timer(path, units=units):
                status, count, size, digest, wall, cpu = map(int,path.read_text().split())
                if count != units or not size or status >= 0:
                    raise ValueError('VC-3 packet reader did not reach the expected terminal packet')
                return {'operation_ns': wall, 'operation_cpu_ns': cpu, 'packets': count,
                        'packet_bytes': size, 'witness': digest}
            jobs.append(Job(job, commands, output, units, 'packet', timer,
                            qualification=qualify, output_files=outputs))
    return jobs


def decoder(study, products, work):
    jobs = []
    for name in ('hr','444','interlace','tall'):
        job = name + '-resident'
        if not requested(products,job):
            continue
        media = film(products,name)
        commands, qualify, outputs = {}, {}, {}
        for arm in study.manifest['arms']:
            exe = program(study,products,arm,'registered')
            outputs[arm] = work / (name + '-' + arm + '.pixels')
            commands[arm] = [exe, media, '3', '2', '-']
            qualify[arm] = [exe, media, '3', '1', outputs[arm]]
        warm, count, _ = map(int, subprocess.check_output(commands['stock'],text=True).split())
        def timer(path, expected=(warm, count)):
            warm, frames, elapsed = map(int,path.read_text().split())
            if (warm, frames) != expected:
                raise ValueError('Registered DNxHD decoder changed the frame count')
            return {'operation_ns': elapsed, 'warm_frames': warm, 'frames': frames}
        jobs.append(Job(job,commands,output,count,'frame',timer,qualification=qualify,output_files=outputs))
    return jobs


def jobs(study, products, work):
    if study.id == 'vp6':
        return vp6(study,products,work)
    if study.id == 'vc3-packet-reader':
        return packet_reader(study,products,work)
    return decoder(study,products,work)
