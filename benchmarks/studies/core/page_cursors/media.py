"""PAM frame conversion and the fixed MP3 stream with its 383 hybrid calls."""
import gzip
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import tempfile
import time

import history
from pages import emit


def load(path, name):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def build_mp3(out, app, tools, args):
    port = app / 'ports/ffmpeg/mpaudio'
    builder = load(port / 'fixed_build.py', 'page_fixed_build')
    tables = out / 'fixed_tables.c'
    builder.emit_c(tables)
    products, emitted = {}, {}
    for role, (native, runtime) in tools.items():
        target = out / ('mp3-' + role); target.mkdir(exist_ok=True)
        units = []
        for module, names in builder.EXPORTS.items():
            for name in names:
                unit = target / (name + '.c')
                emit(native, port / (module + '.vive'), name, unit, app / 'core/std')
                units.append(unit)
        emitted[role] = units
        exe = target / 'timed-mp3'
        subprocess.run([args.cc, '-O2', '-I', runtime, port / 'fixed_probe.c', port / 'fixed.c', port / 'spectrum.c',
                        port / 'stream.c', tables, *units, history.HERE / 'hybrid_clock.c', '-Wl,--wrap=vive_mp3_hybrid_frame',
                        '-o', exe], check=True)
        products[role] = exe
    restored = [a.stem for a, b in zip(emitted['parent'], emitted['selected']) if a.read_bytes() == b.read_bytes()]
    return products, restored


def mp3_oracles(origins, args):
    inputs, expected = {}, {}
    for origin in origins:
        if args.packet:
            files = args.packet.resolve() / 'parent/media'
            inputs[origin] = files / (origin + '-input.mp3')
            expected[origin] = (files / (origin + '-mp3.pcm')).read_bytes()
        else:
            ffmpeg = {'official': args.official_ffmpeg, 'git': args.git_ffmpeg}[origin]
            if ffmpeg is None or args.sample is None:
                raise ValueError('The MP3 cells need --packet or --sample and the matching --official-ffmpeg/--git-ffmpeg executable.')
            inputs[origin] = args.sample.resolve()
            expected[origin] = subprocess.check_output([ffmpeg, '-v', 'error', '-c:a', 'mp3', '-f', 'mp3', '-i', inputs[origin],
                '-map', '0:a:0', '-c:a', 'pcm_s16le', '-f', 's16le', 'pipe:1'])
    return inputs, expected


def mp3_job(image, source, golden, mode):
    command = [image, '--raw', source if mode == 'file' else '-']
    with source.open('rb') as data, tempfile.TemporaryFile() as output, tempfile.TemporaryFile() as error:
        start = time.monotonic_ns()
        child = subprocess.Popen(command, stdin=data, stdout=output, stderr=error)
        _, status, usage = os.wait4(child.pid, 0)
        wall = time.monotonic_ns() - start
        child.returncode = os.waitstatus_to_exitcode(status)
        error.seek(0); lines = error.readlines(); output.seek(0)
        if child.returncode or output.read() != golden:
            raise ValueError(f'MP3 {mode} output differs from its {len(golden)}-byte PCM oracle: {lines[-1:]}')
        label, calls, hybrid = lines[-1].split()
        if label != b'HYBRID' or int(calls) != 383:
            raise ValueError(f'MP3 hybrid witness: {lines[-1]}')
        return dict(pid=child.pid, cpu=round((usage.ru_utime + usage.ru_stime) * 1e9), wall=wall,
                    hybrid=int(hybrid), calls=int(calls), reps=1, pcm_bytes=len(golden))


def build(out, tools, args, cells):
    app = out / 'application'
    media = {cell.split('/')[0] for cell in cells}
    paths = history.port_sources(args.repo) + ['ports/ffmpeg/' + {'mp3': 'mpaudio', 'pam': 'pam'}[job] for job in sorted(media)]
    history.archive(args.repo, history.PUBLIC, paths, app)
    products, frames, notes = {}, {}, {}
    if 'pam' in media:
        driver = out / 'pam-driver'
        subprocess.run([args.cc, '-O2', history.HERE / 'pam_driver.c', '-ldl', '-o', driver], check=True)
        units, images = {}, {}
        modes = {cell.split('/')[-1] for cell in cells if cell.startswith('pam/')}
        for role, (native, runtime) in tools.items():
            unit = out / ('pam-' + role + '.c')
            emit(native, app / 'ports/ffmpeg/pam/pam.vive', 'pam_decode', unit, app / 'core/std')
            units[role] = unit.read_bytes()
            for mode in modes:
                img = out / (role + '-' + mode + '.so')
                level = {'clang-speed': '-O2', 'clang-O3': '-O3'}[mode]
                subprocess.run([args.cc, level, '-fPIC', '-std=c11', '-shared', '-I', runtime, unit, '-o', img], check=True)
                images[role, mode] = img
        notes['pam_parent_matches_selected'] = units['parent'] == units['selected']
        notes['pam_parent_matches_broad'] = units['parent'] == units['broad']
        for cell in cells:
            job, name, mode = cell.split('/')
            if job == 'pam':
                frame = out / (name + '.frame')
                frame.write_bytes(gzip.decompress((history.HERE / 'tapes' / (name + '.frame.gz')).read_bytes()))
                frames[cell] = frame
                products[cell] = {'parent': images['parent', mode], 'broad': images['broad', mode], 'null': images['broad', mode]}
                subprocess.run([driver, frame, images['selected', mode], '1'], check=True, stdout=subprocess.DEVNULL)
    if 'mp3' in media:
        mp3, notes['mp3_selected_units_equal_parent'] = build_mp3(out, app, tools, args)
        origins = {cell.split('/')[1] for cell in cells if cell.startswith('mp3/')}
        inputs, golden = mp3_oracles(origins, args)
        notes['mp3_pcm_bytes'] = {origin: len(data) for origin, data in golden.items()}
        for cell in cells:
            job, origin, mode = cell.split('/')
            if job == 'mp3':
                products[cell] = {'parent': mp3['parent'], 'broad': mp3['broad'], 'null': mp3['broad']}
                mp3_job(mp3['selected'], inputs[origin], golden[origin], mode)

    def observe(cell, role, reps):
        job, origin, mode = cell.split('/')
        image = products[cell][role]
        if job == 'pam':
            return json.loads(subprocess.check_output([driver, frames[cell], image, str(reps)]))
        return mp3_job(image, inputs[origin], golden[origin], mode)

    return products, observe, notes
