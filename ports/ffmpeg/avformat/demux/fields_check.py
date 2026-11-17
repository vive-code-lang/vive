"""Compare the packet-field state machine and public packet traces against FFmpeg 8.1.1."""
import argparse
from pathlib import Path
import shlex
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / 'upstream'))
from avclient import client_link


def fields_adapter(source):
    first = source.index('static void compute_frame_duration(')
    following = source.index('static int parse_packet(', first)
    source = source[:first] + '#include "fields_host.h"\n\n' + source[following:]
    first = source.index('static int64_t ts_to_samples(')
    following = source.index('\n}\n', first) + 3
    return source[:first] + source[following:]


def compile_probe(build, work, archives, *, adapt=fields_adapter, test_source='fields_probe.c'):
    work.mkdir(exist_ok=True, parents=True)
    original = (build / 'src/libavformat/demux.c').resolve()
    source = original.read_text()
    if archives:
        source = adapt(source)
    local_source, obj = work / 'demux.c', work / 'demux.o'
    local_source.write_text(source + f'\n#include "{test_source}"\n')
    recipe = subprocess.check_output(['make', '-snW', 'src/libavformat/demux.c', 'V=1', 'libavformat/demux.o'], cwd=build, text=True)
    cc, = [shlex.split(line) for line in recipe.splitlines() if ' -c ' in line and 'demux.c' in line]
    cc[1:1] = ['-I', str(original.parent), '-I', str(HERE)]
    for option, value in (('-MT', obj), ('-MF', obj.with_suffix('.d')), ('-o', obj)):
        cc[cc.index(option) + 1] = str(value)
    cc[-1] = str(local_source)
    subprocess.run(cc, cwd=build, check=True)
    link = client_link(build)
    name = work / 'probe'
    i = link.index('ffprobe_g')
    link[i:i + 1] = [name, obj, *archives]
    subprocess.run(link, cwd=build, check=True)
    return name


def compare(probes, output, args):
    traces = []
    for exe in probes:
        dest = exe.parent / ('public.trace' if args else 'fields.trace')
        with dest.open('wb') as f:
            subprocess.run([exe, *args], stdout=f, check=True)
        traces.append(dest)
    from itertools import zip_longest
    counts = {}
    with traces[0].open('rb') as stock, traces[1].open('rb') as vive:
        for i, (a, b) in enumerate(zip_longest(stock, vive), 1):
            if a != b:
                raise ValueError(f'field record {i} differs: stock={a!r}, Vive={b!r}; see {output}')
            key = a.split(maxsplit=1)[0].decode()
            counts[key] = counts.get(key, 0) + 1
    print(' '.join(f'{n} {key}' for key, n in counts.items()))


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--stock', type=Path, required=True)
    p.add_argument('--archive', type=Path, required=True, action='append', help='checked fields and queue workers')
    p.add_argument('--out', type=Path, required=True)
    p.add_argument('media', type=Path, nargs='*')
    args = p.parse_args()
    out = args.out.resolve(); build = args.stock.resolve()
    probes = [compile_probe(build, out / name, archives) for name, archives in
              (('stock', ()), ('surface', [x.resolve() for x in args.archive]))]
    compare(probes, out, ())
    if args.media:
        compare(probes, out, [x.resolve() for x in args.media])
