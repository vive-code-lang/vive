# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Run the original 4XM AVCodec receiver and bounded raw-video file and pipe commands."""
from pathlib import Path
import subprocess
from urllib.request import urlopen

from model import Job
from reservation_products.video.build import build
from reservation_products.video.receiver import program, requested


# Packet, frame and byte counts were independently observed with both original SDKs.
FILMS = {
    'version1': (27, 15, 9_216_000, 'rgb565le', -1),
    'version2': (174, 174, 9_354_240, 'bgr555le', -1),
    'dracula': (50, 26, 15_974_400, 'rgb565le', 49),
    'ifr2': (5, 5, 268_800, 'bgr555le', -1),
}


def film(study, products, name):
    if name in products.inputs:
        return products.inputs[name]
    root = products.cache / 'historical/video-media/fourxm'
    root.mkdir(parents=True, exist_ok=True)
    path = root / (name + '.4xm')
    if not path.is_file():
        with urlopen(study.manifest['inputs'][name], timeout=90) as response:
            path.write_bytes(response.read())
    return path


def whole(program_path, source, fmt, frames=None):
    command = [program_path, '-nostdin', '-v', 'error', '-threads', 1, '-i', source,
               '-map', '0:v:0', '-threads:v', 1, '-fps_mode', 'passthrough', '-pix_fmt', fmt]
    if frames is not None:
        command += ['-frames:v', frames]
    return command + ['-c:v', 'rawvideo', '-f', 'rawvideo', 'pipe:1']


def reference(study, products, work, name, movie):
    gold = work / (name + '.raw')
    if gold.is_file():
        return gold
    if name == 'ifr2':
        from reservation_products.video.fourxm.oracle import pixels

        dump = work / 'ifr2-packets'
        dump.mkdir()
        subprocess.run([program(study, products, 'stock', 'held'), movie], cwd=dump, check=True,
                       stdout=subprocess.DEVNULL, stderr=subprocess.PIPE)
        with (dump/'packets.bin').open('rb') as packets, gold.open('wb') as result:
            for line in (dump/'history.txt').read_text().splitlines():
                fields = line.split()
                if fields[0] == 'packet':
                    packet = packets.read(int(fields[3]))
                    if packet[:4] == b'ifr2':
                        raw, _ = pixels(packet, 240, 112)
                        result.write(raw)
    else:
        command = whole(study.exe(products, 'stock'), movie, FILMS[name][3])
        with gold.open('wb') as result:
            subprocess.run(list(map(str, command)), stdout=result, stderr=subprocess.PIPE, check=True)
    if gold.stat().st_size != FILMS[name][2]:
        raise ValueError('The stock reference did not emit the original complete 4XM frames')
    return gold


def result(path):
    fields = path.read_text().split()
    return {name: int(value) for name, value in zip(fields[::2], fields[1::2])}


def jobs(study, products, work):
    def selected(name):
        if products.all_jobs or products.requested_jobs:
            return requested(products, name)
        return name == 'registered-version1'

    rows = []
    for name, (packets, frames, size, fmt, bad_index) in FILMS.items():
        registered = 'registered-' + name
        modes = [mode for mode in ('file', 'pipe') if name != 'ifr2' and selected(mode+'-'+name)]
        if not modes and not selected(registered):
            continue
        movie = film(study, products, 'version2' if name == 'ifr2' else name)
        gold = reference(study, products, work, name, movie)
        if selected(registered):
            expected = (packets, frames, size, int(bad_index >= 0))

            def signature(path, expected=expected):
                counts = result(path)
                found = tuple(counts[key] for key in ('packets', 'frames', 'pixel_bytes', 'rejected'))
                if found != expected:
                    raise ValueError(f'4XM packet, frame, pixel or refusal count changed: {found}')
                return found

            def timer(path):
                counts = result(path)
                return {'operation_ns': counts['wall_ns'], 'operation_cpu_ns': counts['cpu_ns'],
                        'packets': counts['packets'], 'frames': counts['frames'],
                        'pixel_bytes': counts['pixel_bytes'], 'rejected': counts['rejected']}

            commands = {arm: [program(study, products, arm, 'resident'), movie,
                              'ifr2' if name == 'ifr2' else 'all', 1, gold, 'ordinary', bad_index]
                        for arm in study.manifest['arms']}
            rows.append(Job(registered, commands, signature, frames, 'frame', timer))
        for mode in modes:
            count = 4
            expected_pixels = gold.read_bytes()[:count*(size//frames)]

            def active_rows(path, expected=expected_pixels):
                data = path.read_bytes()
                if data != expected:
                    raise ValueError('The 4XM command changed a decoded pixel')
                return len(data)

            commands = {arm: whole(study.exe(products, arm), 'pipe:0' if mode == 'pipe' else movie, fmt, count)
                        for arm in study.manifest['arms']}
            inputs = {arm: movie for arm in commands} if mode == 'pipe' else None
            rows.append(Job(mode+'-'+name, commands, active_rows, count, 'frame', stdin_files=inputs))
    return rows
