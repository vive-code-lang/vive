"""Compare decoded PCM and the persistent state of the two HE-AACv2 reconstruction profiles."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2]))
from upstream.avcodec_client import compile_client


def compare_frames(stock, checked, directory, cc):
    for kind in ('float', 'fixed'):
        drivers = [compile_client(build, HERE / 'client.c', directory / f'{name}-{kind}',
                                  cc=cc, flags=[f'-DUSE_FIXED={int(kind == "fixed")}'])
                   for name, build in [('stock', stock), ('checked', checked)]]
        for scalar in (0, 1):
            data = []
            for driver in drivers:
                archive = driver.with_suffix('.frames')
                with archive.open('wb') as stream:
                    subprocess.run([driver, str(scalar)], stdout=stream, check=True)
                data.append(archive)
            fields = size = 0
            with data[0].open('rb') as a, data[1].open('rb') as b:
                while header := a.readline():
                    assert b.readline() == header, (kind, scalar, header)
                    n = int(header.split()[-1])
                    x, y = a.read(n), b.read(n)
                    if x != y:
                        at = next(i for i, (left, right) in enumerate(zip(x, y)) if left != right)
                        raise ValueError((kind, scalar, header.decode().strip(), at))
                    fields += 1
                    size += n
                assert not b.read(1)
            print(f'{kind}, scalar={scalar}: {fields} matching frame fields, {size} bytes', flush=True)


def media(builds, samples):
    sources = sorted([*samples.glob('al_sbr_*.mp4'), *(samples / 'CT_DecoderCheck').glob('sbr_*')])
    if not sources:
        raise ValueError(f'No SBR media in {samples}')

    def compare(task):
        source, codec, scalar = task
        fmt = 's32le' if codec == 'aac_fixed' else 'f32le'
        flags = ['-cpuflags', '0'] if scalar else []
        args = ['-nostdin', '-v', 'error', *flags, '-c:a', codec, '-i', source,
                '-map', '0:a:0', '-c:a', 'pcm_' + fmt, '-f', fmt, '-']
        original, checked = [subprocess.check_output([d / 'ffmpeg', *args]) for d in builds]
        if not original or original != checked:
            raise ValueError((source.name, codec, scalar))
        return len(original)

    with ThreadPoolExecutor() as pool:
        sizes = list(pool.map(compare, [(s, c, flag) for s in sources
                                       for c in ('aac', 'aac_fixed') for flag in (False, True)]))
    print(f'{len(sizes)} PCM comparisons across {len(sources)} original samples: {sum(sizes)} bytes', flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('stock', type=Path)
    parser.add_argument('checked', type=Path)
    parser.add_argument('samples', type=Path, help='FFmpeg FATE samples directory')
    parser.add_argument('--cc')
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as work:
        compare_frames(args.stock.resolve(), args.checked.resolve(), Path(work), args.cc)
    media([args.stock.resolve(), args.checked.resolve()], args.samples.resolve() / 'aac')
