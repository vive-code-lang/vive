"""Inspect a linked FFmpeg protocol registry and exercise nested URL dispatch."""
import argparse
import base64
from contextlib import contextmanager
from functools import partial
import hashlib
from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer
import io
import json
from pathlib import Path
import re
import subprocess
import tempfile
from threading import Thread
import wave


def run(executable, *args):
    return subprocess.run([executable, '-hide_banner', '-v', 'error', *args],
                          check=True, stdout=subprocess.PIPE).stdout


def listing(executable):
    directions = {}
    for line in run(executable, '-protocols').decode().splitlines():
        if line in ('Input:', 'Output:'):
            names = directions[line[:-1].lower()] = []
        elif line.startswith('  '):
            names.append(line.strip())
    return directions


def inventory(build):
    public = listing(build / 'ffmpeg')
    if public != listing(build / 'ffprobe'):
        raise ValueError(f'{build}: ffmpeg and ffprobe enumerate different protocols')
    registrations = re.findall(r'&ff_(\w+)_protocol\b',
                               (build / 'libavformat/protocol_list.c').read_text())
    return {**public, 'unique': sorted(set(public['input']) | set(public['output'])),
            'registrations': registrations}


@contextmanager
def web(directory):
    class QuietHandler(SimpleHTTPRequestHandler):
        def log_message(self, *args):
            pass

    with ThreadingHTTPServer(('127.0.0.1', 0), partial(QuietHandler, directory=directory)) as server:
        worker = Thread(target=server.serve_forever)
        worker.start()
        try:
            yield f'http://127.0.0.1:{server.server_port}'
        finally:
            server.shutdown()
            worker.join()


def roundtrips(build, work):
    pcm = bytes(range(256)) * 89
    buf = io.BytesIO()
    with wave.open(buf, 'wb') as writer:
        writer.setparams((1, 2, 11025, 0, 'NONE', 'not compressed'))
        writer.writeframes(pcm)
    wav = buf.getvalue()
    (work / 'sample.wav').write_bytes(wav)
    child = work / 'branches'
    digest = work / 'digest'
    protocols = 'async,cache,http,tcp,data,pipe,tee,file,md5,subfile,concat'
    with web(work) as base:
        url = f'cache:async:{base}/sample.wav'
        record = json.loads(run(build / 'ffprobe', '-protocol_whitelist', protocols,
                                '-show_entries', 'stream=codec_name,sample_rate,channels',
                                '-of', 'json', url))['streams']
        assert record == [{'codec_name': 'pcm_s16le', 'sample_rate': '11025', 'channels': 1}], record
        assert run(build / 'ffmpeg', '-protocol_whitelist', protocols, '-i', url,
                   '-map', '0:a', '-c', 'copy', '-f', 's16le', 'pipe:1') == pcm

    data = 'data:audio/wav;base64,' + base64.b64encode(wav).decode()
    run(build / 'ffmpeg', '-y', '-protocol_whitelist', protocols, '-i', data,
        '-map', '0:a', '-c', 'copy', '-f', 's16le', '-protocol_whitelist', protocols,
        f'tee:{child}|md5:{digest}')
    assert child.read_bytes() == pcm
    assert digest.read_text().strip() == hashlib.md5(pcm).hexdigest()

    # The selected range starts inside one file and ends inside the next.
    split = len(pcm) // 2
    left, right = work / 'left', work / 'right'
    left.write_bytes(pcm[:split])
    right.write_bytes(pcm[split:])
    start, end = split - 13, split + 42
    url = f'subfile,,start,{start},end,{end},,:concat:{left}|{right}'
    assert run(build / 'ffmpeg', '-protocol_whitelist', protocols, '-f', 'data',
               '-i', url, '-map', '0:0', '-c', 'copy', '-f', 'data', 'pipe:1') == pcm[start:end]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('build', type=Path)
    parser.add_argument('--compare', type=Path, metavar='STOCK')
    parser.add_argument('--roundtrips', action='store_true', help='use the data, WAV and s16le formats')
    args = parser.parse_args()
    builds = [p.resolve() for p in (args.build, args.compare) if p is not None]
    report = inventory(builds[0])
    if len(builds) == 2 and inventory(builds[1]) != report:
        raise ValueError(f'{builds[0]} and {builds[1]} enumerate different protocols')
    if args.roundtrips:
        for build in builds:
            with tempfile.TemporaryDirectory() as work:
                roundtrips(build, Path(work))
    print(json.dumps({'counts': {k: len(v) for k, v in report.items()}, **report,
                      'roundtrips': [str(b) for b in builds] if args.roundtrips else []}, indent=2))


if __name__ == '__main__':
    main()
