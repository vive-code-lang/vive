"""Compare registered frame delivery, metadata, summary logs and partial setup with stock FFmpeg."""
import argparse
import re
from pathlib import Path
import subprocess
import tempfile

from upstream.api_client import build_test_client

HERE = Path(__file__).resolve().parent



def frames_and_metadata(ffmpeg, name, work):
    metadata = Path(work) / 'metadata.txt'
    graph = f'[0:v]split=2[a][b];[a]vflip[m];[m][b]{name},metadata=print:file={metadata}'
    observation = subprocess.run(
        [ffmpeg, '-hide_banner', '-nostats', '-filter_complex_threads', '4', '-f', 'lavfi',
         '-i', 'testsrc2=size=38x14:rate=25:duration=0.2', '-filter_complex', graph,
         '-c:v', 'rawvideo', '-threads', '1', '-flags', '+bitexact', '-fflags', '+bitexact',
         '-f', 'framecrc', '-'], capture_output=True, check=True)
    summary, = re.findall(rb'\] (' + name.encode() + rb' Y:[^\n]+ average:[^\n]+)', observation.stderr)
    tags = metadata.read_bytes()
    metadata.unlink()
    if tags.count(b'frame:') != 5:
        raise ValueError(f'{name}: expected five per-frame metadata records')
    return observation.stdout, tags, summary


def compare(stock, candidate):
    with tempfile.TemporaryDirectory() as work:
        for name in ('identity', 'msad'):
            if frames_and_metadata(stock / 'ffmpeg', name, work) != frames_and_metadata(candidate / 'ffmpeg', name, work):
                raise ValueError(f'{name}: registered framecrc, metadata or summary differ')
            print(f'{name}: five matching output frames, metadata and summary')
        for stem in ('check_frames', 'check_setup'):
            observations = []
            for build in (stock, candidate):
                client = build_test_client(build, HERE / (stem + '.c'), Path(work) / stem)
                observations.append(subprocess.check_output([client]))
            if observations[0] != observations[1]:
                raise ValueError(f'{stem}: stock and candidate output differ')
            print(f'{stem}: {len(observations[0].splitlines())} matching lines')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('stock', type=Path, help='configured stock FFmpeg build')
    parser.add_argument('candidate', type=Path, help='configured checked FFmpeg build')
    args = parser.parse_args()
    compare(args.stock.resolve(), args.candidate.resolve())
