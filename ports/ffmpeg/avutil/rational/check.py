"""Compare public FFmpeg rational calls and physical packet/stream clocks."""
import argparse
from fractions import Fraction
from itertools import product
import json
import platform
import os
from pathlib import Path
import random
import struct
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
    includes = ['-DCHECKED_RATIONAL', '-I', checked_dir] if checked_dir else []
    exe = directory / 'api'
    run([os.environ.get('CC', 'cc'), '-O2', '-std=c11', *san, '-I', stock, '-I', stock / 'src', *includes,
         HERE / 'api.c', archive, *libs, '-lm', '-pthread', '-o', exe])
    return exe


def inputs():
    bounds = [1, 2, 127, 30000, 2**31-1]
    i64 = [-2**63, -2**63+1, -2**62, -2**32, -2**31, -1, 0, 1, 2, 3, 17,
           2**31-1, 2**32-1, 2**62, 2**63-1]
    i32 = [-2**31, -2**31+1, -1, 0, 1, 2, 2**31-1]
    rows = [('r', a, b, m, 0) for a, b, m in product(i64, i64, bounds)]
    wide = [-2**63,-2**63+1,-2**32,-2**31,-1,0,1,2,2**31-1,2**31+1,2**32+1,2**63-1]
    rows.extend(('r',a,b,bound,0) for a,b,bound in product(wide,wide,(0,2**31,2**32-1,2**32,2**63-1)))
    rows.extend([('r', 1, 2, 1, 0), ('r', 3, 2, 2, 0), ('r', 30000, 1001, 2**31-1, 0)])
    rng = random.Random(4625223)
    rows.extend(('r', rng.randrange(-2**63, 2**63), rng.randrange(-2**63, 2**63), rng.choice(bounds), 0)
                for _ in range(20000))
    rows.extend(('q', *v) for v in product(i32, repeat=4))
    rows.extend(('q', *(rng.randrange(-2**31, 2**31) for _ in range(4))) for _ in range(10000))
    def word(bits):
        return bits - (1 << 64) if bits >> 63 else bits

    def double(x):
        return word(int.from_bytes(struct.pack('>d', x), 'big'))

    special = [double(x) for x in (0., -0., .5, -.5, 1., -1., 1.5, -1.5, 25., 30000/1001,
        2**-63, -2**-63, 2**-62, 2**-10, float(2**31 + 2), float(-(2**31 + 2)))]
    for exponent, mantissa, sign in product((0, 1, 959, 960, 1012, 1022, 1023, 1053, 1054, 2046, 2047),
                                            (0, 1, (1<<51)-1, 1<<51, (1<<52)-1), (0, 1<<63)):
        special.append(word(sign | exponent<<52 | mantissa))
    around = [word(bits+i) for bits in (0x41e0000000400000, 0x3fe0000000000000,
                                        0x3c00000000000000, 0x3f50000000000000) for i in range(-4,5)]
    for bits, bound, mode in product(special + around, (1, 31, 1001000, 2**31-1), range(4)):
        rows.append(('d', bits, bound, mode, 0))
    rows.extend(('d', rng.randrange(-2**63, 2**63), rng.choice(bounds), rng.randrange(4), 0)
                for _ in range(10000))
    rows.extend(('f', a, b, 0, 0) for a,b in product(i32, repeat=2))
    rows.extend(('f', rng.randrange(-2**31,2**31), rng.randrange(-2**31,2**31), 0, 0) for _ in range(20000))
    fractions = [(int(a),int(b)) for a,b in product((-2,-1,0,1,2), repeat=2)]
    for q,a,b in product(fractions, repeat=3):
        rows.append(('n', *q, *a, *b))
    rows.extend(('n', *(rng.randrange(-2**31,2**31) for _ in range(6))) for _ in range(5000))
    boundary = [(0,0),(1,0),(-1,0),(-2**31,-2**31),(2**31-1,-2**31),(-2**31,2**31-1),(2**31-1,2**31-1)]
    rows.extend(('n', *q, *a, *b) for q,a,b in product(boundary,repeat=3))

    rows.extend(('g', a,b,c,d,m,11,13) for a,b,c,d,m in product(i32,i32,i32,i32,(1,100,2**31-1)) if b or d)
    for _ in range(1000):
        choices = [(rng.randrange(-500, 500), rng.choice((-127, -1, 1, 3, 7, 127))) for _ in range(rng.randrange(12))]
        rows.append(('l',rng.randrange(-500,500),rng.randrange(1,500),len(choices),0,
                     *(y for pair in choices for y in pair)))
    rows.extend([('l',1,2,0,0), ('l',1,2,3,0, 1,3,2,3,1,3)])
    return rows


def direct(stock, checked):
    rows = inputs()
    data = ''.join(' '.join(map(str, r))+'\n' for r in rows).encode()
    expected = run([stock], data).splitlines()
    actual = run([checked], data).splitlines()
    if len(expected) != len(actual) or len(rows) != len(actual):
        raise ValueError((len(rows), len(expected), len(actual)))
    exact = distances = 0
    # Negating a signed INT_MIN in the upstream C is undefined. Compute the
    # selected word from wide magnitudes and the normalized int32 sign.
    def overflow_word(n, d):
        if not n:
            return 0
        if not d:
            return 0x7f800000
        num = (-n if d < 0 else n) & 0xffffffff
        magnitude = abs(n) / abs(d)
        return int.from_bytes(struct.pack('>f', -magnitude if num >> 31 else magnitude), 'big')

    signed_edges = {(row[1], row[2]): overflow_word(row[1], row[2]) for row in rows
                    if row[0] == 'f' and -(2**31) in row[1:3]}
    stock_edges = []
    for row, left, right in zip(rows, expected, actual):
        if left != right:
            if row[0] != 'f' or row[1:3] not in signed_edges:
                raise ValueError((row, left, right))
            stock_edges.append(dict(numerator=row[1], denominator=row[2],
                                    stock_bits=int(left), checked_bits=int(right)))
        op, n, d, bound, _ = row[:5]
        if op == 'r' and n != -2**63 and d not in (0, -2**63):
            f = Fraction(n, d)
            if max(abs(f.numerator), f.denominator) <= min(bound,2**31-1):
                assert list(map(int, right.split())) == [f.numerator, f.denominator, 1], row
                exact += 1
        if op == 'n':
            _, qn, qd, an, ad, bn, bd = row
            if qd > 0 and ad > 0 and bd > 0:
                q = Fraction(qn,qd)
                first, second = abs(q-Fraction(an,ad)), abs(q-Fraction(bn,bd))
                if max(abs(qn),abs(qd),abs(an),abs(ad),abs(bn),abs(bd)) <= 2:
                    assert int(right) == (first < second) - (first > second), row
                    distances += 1
    for n, d, bound, tie in ((1, 2, 1, b'0 1 0'), (3, 2, 2, b'1 1 0')):
        assert actual[rows.index(('r', n, d, bound, 0))] == tie
    known = {(0,0): 0xffc00000, (0,1): 0, (1,0): 0x7f800000, (-1,0): 0x7f800000,
             (-2**31,0): 0x7f800000, (1,2): 0x3f000000, (-1,2): 0xbf000000}
    known.update(signed_edges)
    for (n,d), bits in known.items():
        assert int(actual[rows.index(('f',n,d,0,0))]) == bits
    # Upstream divides by zero for two zero denominators. Only the checked
    # implementation has a defined answer on this input.
    assert run([checked],b'g 6 0 8 0 13 11 13\n') == b'11 13\n'
    counts = {name:sum(r[0]==code for r in rows) for code,name in [
        ('r','reductions'),('q','arithmetic_tuples'),('d','binary64_conversions'),
        ('f','binary32_encodings'),('n','nearest_comparisons'),('l','terminated_lists'),('g','rational_gcds')]}
    return dict(**counts, exact_fractions_independently_checked=exact, exact_distance_comparisons=distances,
                checked_gcd_both_denominators_zero=[11,13],
                stock_binary32_signed_overflow_differences=stock_edges, seed=4625223)


def environments(stock, checked, float_mutant):
    rows = inputs()
    binary64 = [r for r in rows if r[0]=='d']
    lists = [r for r in rows if r[0]=='l']
    def queries(exe, query):
        return run([exe], ''.join(' '.join(map(str,r))+'\n' for r in query).encode()).splitlines()
    flags = [('e',*r[1:]) for r in binary64]
    assert queries(stock, flags) == queries(checked, flags)
    modes = range(11 if platform.machine() == 'x86_64' else 4)
    labels = ['nearest','down','up','toward zero','flush-to-zero','denormals-are-zero','both flush modes',
              'x87-only downward','MXCSR-only downward','x87 invalid trap unmasked','MXCSR invalid trap unmasked']
    bits = int.from_bytes(struct.pack('>d',1.5),'big')
    status = []
    for mode in modes:
        args = (bits, 2147483647, mode, 0)
        direct, = queries(checked,[('x',*args)])
        assert direct == b'1 3 2', (mode,direct)
        original, = queries(stock,[('s',*args)])
        admitted, = queries(checked,[('s',*args)])
        assert original == admitted and original.startswith(b'3 2 1 '), (mode,original,admitted)
        float_bits = [('j',a,b,mode,0) for a,b in ((0,0),(1,0),(-1,0),(1,3),(-1,7),(-2**31,0))]
        assert queries(stock,float_bits)==queries(checked,float_bits)
        if float_mutant:
            mutated, = queries(float_mutant,[('d',*args)])
            assert mutated == b'1 1 1', (mode,mutated)
        status.append(dict(environment=labels[mode], checked_export_accepted=True,
                           cleared_or_preserved_flags_match=True))
    stock_indices = queries(stock,lists)
    for order in ('B','L'):
        assert stock_indices == queries(checked,[(order,*r[1:]) for r in lists])
    return dict(binary64_sticky_flag_comparisons=len(flags), native_thread_modes=status,
                little_and_big_endian_list_cases=len(lists))

def media(stock, checked, mutant, work, float_mutant=None):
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
    for rate in ('30000:1001', '60000:2002', '24000/1001', '25', '1001:30000', '1.5'):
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
    if float_mutant:
        before, normal = inspect(stock, '1.5', False)
        after, altered = inspect(float_mutant, '1.5', False)
        assert before['streams'][0]['time_base'] == '2/3'
        assert after['streams'][0]['time_base'] == '1/1'
        assert b'#tb 0: 2/3' in normal and b'#tb 0: 1/1' in altered
        change = dict(integer=change, binary64=dict(rate='1.5', stock_time_base='2/3', mutated_time_base='1/1'))
    return records, change


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    for opt in ('stock', 'checked', 'work', 'report'):
        cli.add_argument('--'+opt, type=Path, required=True)
    cli.add_argument('--mutant', type=Path)
    cli.add_argument('--float-mutant', type=Path)
    cli.add_argument('--ieee-revision', required=True)
    cli.add_argument('--compiler-revision', required=True)
    cli.add_argument('--sanitize', action='store_true')
    a=cli.parse_args()
    stock, checked, work = (p.resolve() for p in (a.stock,a.checked,a.work))
    original = probe(stock, work/'stock-api', None)
    selected = probe(stock, work/'checked-api', checked, a.sanitize)
    api = direct(original, selected)
    cases, change = media(stock, checked, a.mutant.resolve() if a.mutant else None, work, a.float_mutant.resolve() if a.float_mutant else None)
    float_binary = probe(stock, work/'float-mutant-api', a.float_mutant.resolve()) if a.float_mutant else None
    environment = environments(original, selected, float_binary)
    imports = subprocess.check_output(['nm','-u',checked/'rational.o'], text=True).splitlines()
    names = [line.split()[-1].lstrip('_') for line in imports if 'vive_av_' in line]
    report = dict(ffmpeg_revision=PIN, core_revision=a.compiler_revision, ieee_revision=a.ieee_revision, sanitized_selected_objects=a.sanitize,
                  public_api=api, floating_environment=environment, production_object_imports=sorted(names), commands=cases, source_mutation=change)
    a.report.write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(api),len(cases),'stock/checked command comparisons')
