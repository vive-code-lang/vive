"""Compare five public MPEG decoders under native FP modes, including packet results and PCM."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from itertools import product
import os
from pathlib import Path
import platform
import struct
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[4]))
from ports.ffmpeg.mpaudio.adu.check import asc, link, member, packets
from ports.ffmpeg.mpaudio.layers.check import frame


def write_inputs(work, sample):
    stream = packets(sample)[1:5]
    inputs = {
        'mp1float': [frame(1, n, 1, n) for n in range(4)],
        'mp2float': [frame(2, n, 1, n) for n in range(4)],
        'mp3float': [raw for raw, _ in stream],
        'mp3adufloat': [adu for _, adu in stream],
        'mp3on4float': [member(adu) for _, adu in stream],
    }
    for codec, chunks in inputs.items():
        (work / (codec + '.packets')).write_bytes(b''.join(struct.pack('<I', len(p)) + p for p in chunks))
    return inputs.keys()


def clients(stock, checked, work, cc):
    programs = []
    for build, name in ((stock, 'stock'), (checked, 'checked')):
        exe = work / name
        link(build, exe, cc, [], [], main=HERE / 'decoder_probe.c')
        programs.append(exe)
    if platform.machine() == 'x86_64':
        from ports.ffmpeg.mpaudio.synth_dsp.padding_control import padding_object
        exe = work / 'initialized-stock'
        link(stock, exe, cc, [padding_object(stock, work)], [], main=HERE / 'decoder_probe.c')
        programs.append(exe)
    return programs


def compare(programs, sample, work):
    codecs = write_inputs(work, sample)
    envs = 16 if platform.machine() in ('aarch64', 'arm64') else 4

    def session(case):
        codec, rounding, environment, scalar, packed = case
        name = '-'.join(map(str, case))
        env = os.environ | {'VIVE_MPA_TEST_ROUND': str(rounding), 'VIVE_TEST_ENV': str(environment)}
        if scalar:
            env['VIVE_MPA_TEST_SCALAR'] = '1'
        cfg = asc(2).hex() if codec == 'mp3on4float' else ''
        outputs = []
        for index, exe in enumerate(programs):
            pcm = work / f'{name}.{index}.pcm'
            result = subprocess.run([exe, codec, '1', '48000', str(packed), cfg,
                                     work / (codec + '.packets'), pcm], env=env, capture_output=True, check=True)
            trace, last = result.stdout.rsplit(b'fenv ', 1)
            rounding_value, exceptions = map(int, last.split())
            outputs.append((trace, rounding_value, result.stderr, pcm.read_bytes(), exceptions))
            pcm.unlink()
        stock, candidate = outputs[:2]
        control = outputs[-1] if len(outputs) == 3 else stock
        assert candidate == control, f'{name}: packet state, PCM or defined FP status differ'
        assert stock[:4] == candidate[:4] and stock[3], f'{name}: raw stock differs'
        return len(stock[3]), stock[-1] != candidate[-1]

    cases = product(codecs, range(4), range(envs), (False, True), (False, True))
    counts = Counter()
    with ThreadPoolExecutor() as pool:
        for count, raw_status_differs in pool.map(session, cases):
            counts.update(contexts=1, pcm_bytes=count, raw_stock_flag_differences=raw_status_differs)
    return dict(counts)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    for option in ('sample', 'work'):
        parser.add_argument('--' + option, type=Path, required=True)
    parser.add_argument('--stock', type=Path)
    parser.add_argument('--checked', type=Path)
    parser.add_argument('--cc', default=os.environ.get('CC', 'cc'))
    parser.add_argument('--probes', type=Path, nargs='+', help='prelinked stock, checked and optional initialized-stock clients')
    args = parser.parse_args()
    out = args.work.resolve()
    out.mkdir(exist_ok=True, parents=True)
    if args.probes:
        probes = [exe.resolve() for exe in args.probes]
    else:
        if args.stock is None or args.checked is None:
            parser.error("provide --stock and --checked, or --probes")
        probes = clients(args.stock.resolve(), args.checked.resolve(), out, args.cc)
    print(compare(probes, args.sample.resolve(), out))
