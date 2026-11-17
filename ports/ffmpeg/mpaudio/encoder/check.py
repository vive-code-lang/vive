"""Compare public MPEG Layer II packets and statuses across the supported modes."""
import argparse
from collections import Counter
import json
from pathlib import Path
import shlex
import struct
import subprocess

HERE = Path(__file__).resolve().parent

def build_api(build, out, extra):
    text = subprocess.check_output(['make', '-snW', 'libavcodec/libavcodec.a', 'V=1', 'ffmpeg_g'], cwd=build, text=True)
    link = next(shlex.split(line) for line in text.splitlines() if ' -o ffmpeg_g ' in line)
    link = [arg for arg in link if not arg.startswith('fftools/')]
    obj = out.with_suffix('.o')
    subprocess.run([link[0], '-std=c11', '-O2', '-I', build, '-I', (build/'src').resolve(),
                    '-c', HERE/'check.c', '-o', obj], check=True)
    link[link.index('-o') + 1] = str(out)
    index = link.index('-lavcodec') if '-lavcodec' in link else link.index('libavcodec/libavcodec.a')
    link[index:index] = [str(obj), *map(str, extra)]
    subprocess.run(link, cwd=build, check=True)

def records(path):
    with path.open('rb') as data:
        while header := data.read(64):
            fields = struct.unpack('=8q', header)
            payload = data.read(fields[1]) if fields[0] in (5, 6) else b''
            yield fields, payload

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--stock', type=Path, required=True)
    p.add_argument('--checked', type=Path, required=True)
    p.add_argument('--work', type=Path, required=True)
    p.add_argument('--object', type=Path, action='append', default=[], help='locally built replacement object')
    a = p.parse_args()
    work = a.work.resolve(); work.mkdir(parents=True, exist_ok=True)
    files = []
    for name, build, objects in [('stock', a.stock, ()), ('checked', a.checked, a.object)]:
        exe = work / name
        build_api(build.resolve(), exe, [o.resolve() for o in objects])
        dest = exe.with_suffix('.bin')
        with dest.open('wb') as output:
            subprocess.run([exe], stdout=output, check=True)
        files.append(dest)
    totals = Counter()
    failures = []
    for (left, lp), (right, rp) in zip(*(records(f) for f in files), strict=True):
        kind = left[0]
        if kind == 1:
            case = left[1:]
            totals['contexts'] += 1
        elif kind == 2 and left[1] < 0:
            totals['open_refusals'] += 1
        elif kind == 3 and left[2] < 0:
            totals['send_refusals'] += 1
        elif kind == 5:
            totals['packets'] += 1
            totals['packet_bytes'] += len(lp)
        if left != right or lp != rp:
            failures.append(dict(case=case, stock=left, checked=right,
                                 first_byte=next((i for i,(x,y) in enumerate(zip(lp,rp)) if x!=y), None)))
    summary = dict(counts=dict(totals), differences=len(failures), first=failures[:10])
    print(json.dumps(summary))
    (work/'results.json').write_text(json.dumps(summary, indent=2)+'\n')
    return int(bool(failures) or not totals['packets'] or not totals['send_refusals'] or not totals['open_refusals'])

if __name__ == '__main__':
    raise SystemExit(main())
