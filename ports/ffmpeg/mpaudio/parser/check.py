"""Compare MPEG audio parser outputs, timing and buffer borrowing across input chunk sizes."""
import argparse
from collections import Counter
import json
from pathlib import Path
import struct
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[3]))
from ports.ffmpeg.upstream.avcodec_client import compile_client


def fixtures(work):
    def frame(header, size, fill):
        return header.to_bytes(4, 'big') + bytes([fill]) * (size-4)
    l1 = frame(0xffffc400, 384, 17)
    l2 = frame(0xfffd8400, 384, 32)
    l3 = frame(0xfffb9000, 417, 33)
    low = frame(0xfff38000, 208, 66)
    fast = frame(0xfffbb000, 626, 61)
    embedded = l3[:47] + l2[:4] + l3[51:]
    tag = b'TAG' + bytes(125)
    ape = b'APETAGEX' + bytes(24)
    cases = {'layers':l1*2+l2*5+l3*5+low*5, 'vbr':l3+fast+l3+fast+l3,
             'resync':b'Q\xff\xfb\x00\x00\xff\xeb\x90'+l3+l3[:31]+l2+l3+low,
             'embedded':embedded*3, 'truncated':l2*2+l2[:91], 'cross-sync':b'P'*263+l1+l1[:3],
             'tags':l3+tag, 'ape':ape, 'id3':tag, 'short-id3':tag[:-1], 'short-ape':ape[:-1]}
    for name, data in cases.items():
        path = work / (name+'.bin')
        path.write_bytes(data)
        yield path


def records(path):
    with path.open('rb') as stream:
        while header := stream.read(21*8):
            values = struct.unpack('=21q', header)
            yield values, stream.read(values[6])


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for name in ('stock','checked','work'):
        p.add_argument('--'+name, type=Path, required=True)
    p.add_argument('--object', type=Path, action='append', default=[])
    p.add_argument('--sample', type=Path, action='append', default=[])
    args = p.parse_args()
    work = args.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    names = [*fixtures(work), *(p.resolve() for p in args.sample)]
    responses = []
    for name, build, objects in [('stock',args.stock,()),('checked',args.checked,args.object)]:
        exe = compile_client(build, HERE/'check.c', work/name, flags=tuple(str(o.resolve()) for o in objects))
        response = exe.with_suffix('.trace')
        with response.open('wb') as out:
            subprocess.run([exe,*names], stdout=out, check=True)
        responses.append(response)
    counts = Counter()
    first = None
    for (ref, payload), (got, actual) in zip(*(records(p) for p in responses), strict=True):
        counts['calls'] += 1
        if ref[6]:
            counts['outputs'] += 1
            counts['bytes'] += len(payload)
            counts['input_borrows' if ref[7]>=0 else 'buffered_outputs'] += 1
        if ref[20]:
            counts['calls_after_adu_report'] += 1
        if ref!=got or payload!=actual:
            counts['differences'] += 1
            if first is None:
                first = dict(input=names[ref[0]-1].name, stock=ref, checked=got)
    report = dict(fixtures=len(names), counts=dict(counts), first=first)
    print(json.dumps(report))
    (work/'results.json').write_text(json.dumps(report,indent=2)+'\n')
    return int(bool(first) or not all(counts[k] for k in ('input_borrows','buffered_outputs','calls_after_adu_report')))


if __name__=='__main__':
    raise SystemExit(main())
