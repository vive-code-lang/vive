"""Compare registered USAC decoding and all arithmetic and FAC/LPD transitions."""
import argparse
import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from upstream.avclient import client_link


def qualify_pair(stock, vive, link, samples, out):
    out.mkdir(parents=True, exist_ok=True)
    observations = {}
    inputs = sorted([*samples.glob('*.mp4'), *samples.glob('*.m4a')])
    if not inputs:
        raise ValueError(f'no USAC recordings under {samples}')
    for arm, target in (('stock', stock), ('vive', vive)):
        dest = out / arm
        dest.mkdir(exist_ok=True)
        report = {'streams': {}, 'frames': {}}
        for name, source in (('entropy', HERE / 'entropy.c'), ('spatial', HERE / 'spatial.c'),
                             ('frames', HERE / 'reconstruction/frames.c')):
            exe = dest / name
            command = client_link(target)
            command[command.index('ffprobe_g')] = str(exe)
            command[1:1] = ['-O2', '-DHAVE_AV_CONFIG_H', '-I', target, '-I', target / 'src',
                            '-I', target / 'src/libavcodec', '-I', target / 'src/libavcodec/aac',
                            '-I', link, '-I', link / 'provider-headers', source]
            subprocess.run(command, cwd=target, check=True)
            if name == 'frames':
                continue
            raw = subprocess.check_output([exe])
            (dest / (name + '.bin')).write_bytes(raw)
            if arm == 'vive' and raw != (out / 'stock' / (name + '.bin')).read_bytes():
                raise ValueError(f'{name} transitions differ')
            report[name + '_bytes'] = len(raw)
        for p in inputs:
            pcm = [target / 'ffmpeg', '-v', 'error', '-nostdin', '-c:a', 'aac', '-i', p,
                   '-map', '0:a:0', '-c:a', 'pcm_s16le', '-f', 's16le', '-']
            for key, suffix, command in (('frames', '.frames', [dest / 'frames', p]),
                                         ('streams', '.pcm', pcm)):
                name = p.stem + suffix
                run = subprocess.run(command, capture_output=True)
                (dest / name).write_bytes(run.stdout)
                (dest / (name + '.log')).write_bytes(run.stderr)
                report[key][p.name] = (run.returncode, len(run.stdout))
                if arm == 'vive' and (report[key][p.name] != observations['stock'][key][p.name]
                                      or run.stdout != (out / 'stock' / name).read_bytes()):
                    raise ValueError(f'USAC {key} mismatch: {p}')
        observations[arm] = report
    (out / 'results.json').write_text(json.dumps(observations, indent=2) + '\n')
    return observations


def qualify(build, samples, out):
    return qualify_pair(build / 'stock', build / 'vive', build / 'link', samples, out)


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--build', type=Path, help='parent of stock, vive and link')
    p.add_argument('--stock', type=Path)
    p.add_argument('--vive', type=Path)
    p.add_argument('--link', type=Path)
    p.add_argument('--samples', required=True, type=Path)
    p.add_argument('--out', required=True, type=Path)
    a = p.parse_args()
    paths = [getattr(a, name) or (a.build / name if a.build else None) for name in ('stock', 'vive', 'link')]
    if any(path is None for path in paths):
        p.error('provide --build or all of --stock, --vive and --link')
    print(json.dumps(qualify_pair(*(path.resolve() for path in paths), a.samples, a.out.resolve())['vive']))
