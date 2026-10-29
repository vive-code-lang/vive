"""Replay the recorded native SubRip packet cases against an FFmpeg build."""
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from upstream.avclient import client_link


def run(build):
    cases = json.loads((HERE / 'reentry.json').read_text())
    with TemporaryDirectory() as tmp:
        exe = Path(tmp) / 'reentry'
        link = client_link(build)
        link[link.index('-o') + 1] = str(exe)
        link[1:1] = ['-I', build, '-I', (build / 'src').resolve(), HERE / 'reentry.c']
        subprocess.run(link, cwd=build, check=True)
        for name, case in cases.items():
            result = subprocess.run([exe, *case['argv']], check=True, capture_output=True)
            if result.stdout != case['stdout'].encode() or result.stderr:
                raise ValueError(f'{name}: unexpected registered callback output\n'
                                 + (result.stdout + result.stderr).decode(errors='replace'))
            print(name)


if __name__ == '__main__':
    run(Path(sys.argv[1]).resolve())
