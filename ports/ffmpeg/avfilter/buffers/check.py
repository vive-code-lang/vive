"""Check video/audio ownership, refusal and parameter transactions through the public API."""
import argparse
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from upstream.avclient import client_link

CASES = ('queue', 'refusal', 'borrowed', 'samples', 'fixed', 'audio-refusal',
         'params-video', 'params-audio', 'params-refusal', 'params-hw')


def observe(build, exe):
    command = client_link(build)
    i = command.index('ffprobe_g')
    command[i:i + 1] = [exe, '-std=c17', '-I', build, '-I', (build / 'src').resolve(), HERE / 'probe.c']
    subprocess.run(command, cwd=build, check=True)
    return [subprocess.check_output([exe, case]) for case in CASES]


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('stock', type=Path)
    parser.add_argument('surface', type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as temp:
        work = Path(temp)
        expected = observe(args.stock.resolve(), work / 'stock')
        actual = observe(args.surface.resolve(), work / 'surface')
    for name, left, right in zip(CASES, expected, actual, strict=True):
        if left != right:
            raise ValueError(f'{name}: public queue or ownership transcript differs')
    print(f'{len(CASES)} public buffer scenarios, {sum(map(len, actual))} matching transcript bytes')
