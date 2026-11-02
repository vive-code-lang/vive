"""Registered AMR-NB/WB decoder and command clocks on separately encoded speech."""
from functools import partial
import json
from pathlib import Path

from model import HERE, Job

ASSETS = HERE / 'amr_decode'
MODES = tuple(path.stem for path in sorted((ASSETS / 'fixtures').glob('*.amr')))
MIXED = ('nb-mixed', 'wb-mixed')
ARMS = ('stock', 'external', 'embedded')
QUICK_FRAMES = 72
ORIGINAL_FRAMES = 276


def speech_file(work, mode, frames, copies=1):
    from amr_bits.check import MAGIC, WIDTHS

    wide = mode.startswith('wb-')
    header = MAGIC[wide]
    data = (ASSETS / 'fixtures' / (mode + '.amr')).read_bytes()
    cursor = len(header)
    for _ in range(frames):
        cursor += WIDTHS[wide][(data[cursor] >> 3) & 15]
    path = work / f'{mode}-{frames}x{copies}.amr'
    path.write_bytes(header + data[len(header):cursor] * copies)
    return path


def decode_command(exe, path, encoding):
    return [exe, '-hide_banner', '-loglevel', 'error', '-nostdin', '-threads', 1, '-i', path,
            '-map', '0:a:0', '-c:a', 'pcm_' + encoding, '-f', encoding, 'pipe:1']


def pcm(path, expected):
    data = path.read_bytes()
    if len(data) != expected:
        raise ValueError(f'{path.name}: expected {expected} PCM bytes, received {len(data)}')
    return data


def programs(products, arms, resident):
    players, clients = {}, {}
    for arm in arms:
        base = Path('historical/amr-decode') / arm
        if resident:
            clients[arm] = products.exe(arm, base / 'amr-client')
            players[arm] = products.exe(arm + '-ffmpeg', clients[arm].with_name('ffmpeg'))
        else:
            players[arm] = products.exe(arm, base / 'ffmpeg')
    return players, clients


def resident_job(mode, work, frames, passes, players, clients):
    path = speech_file(work, mode, frames)
    samples_per_frame = 320 if mode.startswith('wb-') else 160
    frame_bytes = samples_per_frame * 4
    first_samples = 0

    def observe(output):
        nonlocal first_samples
        data = pcm(output, frames * frame_bytes)
        first_samples = sum(int.from_bytes(data[at:at + 4], 'little')
                            for at in range(0, len(data), frame_bytes))
        return data

    def inner_timer(output):
        packets, loops, decoded, samples, size, selected, elapsed, *setup = map(int, output.read_text().split())
        expected = (frames, passes, frames * passes, frames * passes * samples_per_frame,
                    frames * passes * frame_bytes, first_samples * passes)
        if (packets, loops, decoded, samples, size, selected) != expected or elapsed <= 0:
            raise ValueError(f'{mode}: resident decoder disagrees with the complete qualified PCM stream')
        result = dict(operation_ns=elapsed, frames=decoded, pcm_bytes=size, first_samples=selected)
        if setup:  # The original archived clients report only their inner clock.
            result['packet_preload_ns'], result['warmup_ns'] = setup
        return result

    commands = {arm: [client, passes, path] for arm, client in clients.items()}
    qualification = {arm: decode_command(exe, path, 'f32le') for arm, exe in players.items()}
    return Job(mode, commands, observe, frames * passes, 'decoded speech frame',
               inner_timer=inner_timer, qualification=qualification)


def resident(products, work, *, modes=MIXED, frames=QUICK_FRAMES, passes=2, arms=ARMS):
    players, clients = programs(products, arms, True)
    jobs = [resident_job(mode, work, frames, passes, players, clients) for mode in modes]
    return jobs, ('Registered AMR decoder creation, packet send/receive, flush and close after one warm '
                  'decode. The client preloads demuxed packets before its inner clock. Complete mono float '
                  'PCM qualifies each arm, and the timed client checks the first sample of every frame. '
                  'The outer process clock also includes packet preload and warmup.')


def command(products, work, *, modes=MIXED, frames=QUICK_FRAMES, copies=(1,)):
    players, _ = programs(products, ARMS, False)
    jobs = []
    for mode in modes:
        samples = 320 if mode.startswith('wb-') else 160
        for repeats in copies:
            path = speech_file(work, mode, frames, repeats)
            count = frames * repeats
            name = mode if len(copies) == 1 else f'{mode.split("-")[0]}-{repeats}x'
            commands = {arm: decode_command(exe, path, 's16le') for arm, exe in players.items()}
            jobs.append(Job(name, commands, partial(pcm, expected=count * samples * 2),
                            count, 'decoded speech frame', discard_timed_stdout=True))
    return jobs, ('Whole FFmpeg process from registered AMR format admission and parsing through decoder '
                  'state, s16le conversion and PCM delivery to the null sink. Qualification captures and compares every output byte. '
                  'This clock includes process startup and excludes fixture construction.')


RECIPES = {
    'amr-decode': resident,
    'amr-decode-modes': partial(resident, modes=MODES),
    'amr-command': command,
    'amr-command-modes': partial(command, modes=MODES),
    'amr-command-full': partial(command, frames=ORIGINAL_FRAMES, copies=(1, 12)),
}


def historical(products, work, *, stage):
    cohort = json.loads((ASSETS / 'history.json').read_text())['decoder_stages'][stage]
    arms = ARMS if len(cohort['arms']) == 3 else ('stock', 'previous-external', 'external', 'previous-embedded', 'embedded')
    return resident(products, work, modes=cohort['modes'], frames=ORIGINAL_FRAMES,
                    passes=cohort['passes'], arms=arms)


for stage in ('fields', 'wb-pitch', 'nb-pitch', 'low-pulses', 'five-track', 'eight-pulse', 'gains'):
    RECIPES['amr-decode-' + stage + '-full'] = partial(historical, stage=stage)
