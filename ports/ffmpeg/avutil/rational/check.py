"""Compare public FFmpeg rational calls and physical packet/stream clocks."""
import argparse
from fractions import Fraction
from itertools import product
import json
import os
from pathlib import Path
import random
import subprocess

HERE = Path(__file__).resolve().parent
PIN = '239f2c733de417201d7ad3b3b8b0d9b63285b2b1'


def run(argv, data=None):
    proc = subprocess.run(argv, input=data, capture_output=True, timeout=60)
    if proc.returncode or b'AddressSanitizer' in proc.stderr or b'runtime error:' in proc.stderr:
        raise ValueError((argv, proc.returncode, proc.stderr[-2000:]))
    return proc.stdout


def probe(stock, directory, checked_dir, sanitize=False):
    directory.mkdir(parents=True, exist_ok=True)
    archive = checked_dir / 'libavutil.a' if checked_dir else stock / 'libavutil/libavutil.a'
    libs = [checked_dir / 'libvive_rational.a'] if checked_dir else []
    san = ['-fsanitize=address,undefined', '-fno-sanitize-recover=all', '-fno-omit-frame-pointer'] if sanitize else []
    exe = directory / 'api'
    run([os.environ.get('CC', 'cc'), '-O2', '-std=c11', *san, '-I', stock, '-I', stock / 'src',
         HERE / 'api.c', archive, *libs, '-lm', '-pthread', '-o', exe])
    return exe


def inputs():
    bounds = [1, 2, 127, 30000, 2**31-1]
    i64 = [-2**63, -2**63+1, -2**62, -2**32, -2**31, -1, 0, 1, 2, 3, 17,
           2**31-1, 2**32-1, 2**62, 2**63-1]
    i32 = [-2**31, -2**31+1, -1, 0, 1, 2, 2**31-1]
    rows = [('r', a, b, m, 0) for a, b, m in product(i64, i64, bounds)]
    rows.extend([('r', 1, 2, 1, 0), ('r', 3, 2, 2, 0), ('r', 30000, 1001, 2**31-1, 0)])
    rng = random.Random(4625223)
    rows.extend(('r', rng.randrange(-2**63, 2**63), rng.randrange(-2**63, 2**63), rng.choice(bounds), 0)
                for _ in range(20000))
    rows.extend(('q', *v) for v in product(i32, repeat=4))
    rows.extend(('q', *(rng.randrange(-2**31, 2**31) for _ in range(4))) for _ in range(10000))
    return rows


def direct(stock, checked):
    rows = inputs()
    data = ''.join(' '.join(map(str, r))+'\n' for r in rows).encode()
    expected = run([stock], data).splitlines()
    actual = run([checked], data).splitlines()
    if len(expected) != len(actual) or len(rows) != len(actual):
        raise ValueError((len(rows), len(expected), len(actual)))
    exact = 0
    for row, left, right in zip(rows, expected, actual):
        if left != right:
            raise ValueError((row, left, right))
        op, n, d, bound, _ = row
        if op == 'r' and n != -2**63 and d not in (0, -2**63):
            f = Fraction(n, d)
            if max(abs(f.numerator), f.denominator) <= bound:
                assert list(map(int, right.split())) == [f.numerator, f.denominator, 1], row
                exact += 1
    for n, d, bound, tie in ((1, 2, 1, b'0 1 0'), (3, 2, 2, b'1 1 0')):
        assert actual[rows.index(('r', n, d, bound, 0))] == tie
    return dict(reductions=sum(r[0]=='r' for r in rows), arithmetic_tuples=sum(r[0]=='q' for r in rows),
                exact_fractions_independently_checked=exact, seed=4625223)


def media(stock, checked, mutant, work):
    raw = bytes((i*23+1)%256 for i in range(8*8*7))
    f = work/'frames.raw'
    f.write_bytes(raw)

    def inspect(tools, rate, piped):
        name = 'pipe:0' if piped else str(f)
        args = ['-f', 'rawvideo', '-pixel_format', 'gray', '-video_size', '8x8', '-framerate', rate]
        data = raw if piped else None
        fields = run([tools/'ffprobe', '-v', 'error', *args, '-show_entries',
                      'stream=r_frame_rate,avg_frame_rate,time_base:packet=pts,dts,duration,pos,size',
                      '-of', 'json', name], data)
        framed = run([tools/'ffmpeg', '-v', 'error', *args, '-i', name, '-threads', '1',
                      '-c:v', 'rawvideo', '-f', 'framecrc', 'pipe:1'], data)
        return json.loads(fields), framed

    records = []
    for rate in ('30000:1001', '60000:2002', '24000/1001', '25', '1001:30000'):
        for piped in (False, True):
            expected = inspect(stock, rate, piped)
            actual = inspect(checked, rate, piped)
            assert expected == actual, (rate, piped, expected, actual)
            fields, framecrc = actual
            assert len(fields['packets']) == 7
            assert [(p['pts'], p['dts'], p['duration'], p['size']) for p in fields['packets']] == [(n,n,1,'64') for n in range(7)]
            records.append(dict(rate=rate, input='pipe' if piped else 'file', **fields['streams'][0],
                                packets=7, framecrc_bytes=len(framecrc)))
    change = None
    if mutant:
        before, expected = inspect(stock, '30000:1001', False)
        after, altered = inspect(mutant, '30000:1001', False)
        assert before['streams'][0]['time_base'] == '1001/30000'
        assert after['streams'][0]['time_base'] == '1001/30001'
        assert b'#tb 0: 1001/30000' in expected and b'#tb 0: 1001/30001' in altered
        change = dict(rate='30000:1001', stock_time_base='1001/30000', mutated_time_base='1001/30001',
                      ffprobe_field='time_base', ffmpeg_field='framecrc #tb')
    return records, change


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    for opt in ('stock', 'checked', 'work', 'report'):
        cli.add_argument('--'+opt, type=Path, required=True)
    cli.add_argument('--mutant', type=Path)
    cli.add_argument('--compiler-revision', required=True)
    cli.add_argument('--sanitize', action='store_true')
    a=cli.parse_args()
    stock, checked, work = (p.resolve() for p in (a.stock,a.checked,a.work))
    original = probe(stock, work/'stock-api', None)
    selected = probe(stock, work/'checked-api', checked, a.sanitize)
    api = direct(original, selected)
    cases, change = media(stock, checked, a.mutant.resolve() if a.mutant else None, work)
    imports = subprocess.check_output(['nm','-u',checked/'rational.o'], text=True).splitlines()
    names = [line.split()[-1].lstrip('_') for line in imports if 'vive_av_' in line]
    report = dict(ffmpeg_revision=PIN, core_revision=a.compiler_revision, sanitized_selected_objects=a.sanitize,
                  public_api=api, production_object_imports=sorted(names), commands=cases, source_mutation=change)
    a.report.write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(api),len(cases),'stock/checked command comparisons')
