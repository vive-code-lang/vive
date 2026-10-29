"""Replace the packet reader in a real FFprobe and inspect the last packet."""
import argparse
import json
import os
from pathlib import Path
import shlex
import subprocess
import sys

HERE = Path(__file__).resolve().parent
PORT = HERE.parent
sys.path.insert(0, str(PORT))
from native_exports import export_sources


def relink(build, native, cc, work):
    target = build / 'vive'
    module = work / 'source/aptx/demux.vive'
    module.parent.mkdir(parents=True, exist_ok=True)
    packet = work / 'source/avformat'
    if not packet.exists():
        packet.symlink_to(PORT / 'avformat', target_is_directory=True)
    original = (HERE / 'demux.vive').read_text()
    grant = packet / 'packet/read.vive'
    entry = 'aptx_read_packet'
    args = ['--trust-foreign-module', module, '--trust-foreign-module', grant]

    # Dropping the obligation to consume the newly read AVPacket must fail.
    module.write_text(original.replace('call finish pending block corrupt status ?', 'set status 0'))
    refused = subprocess.run([native, 'export', module, entry, 'vive_' + entry, *args], capture_output=True)
    (work / 'abandoned.log').write_bytes(refused.stderr)
    assert refused.returncode and b"'pending' must be vacant" in refused.stderr, refused.stderr

    # Retain ownership, but omit clearing the native corrupt flag on whole blocks.
    module.write_text(original.replace('eq remainder 0 -> clean success', 'jump success'))
    generated, = export_sources(native, work, [(module, (entry,))], grants=args)
    obj = generated.with_suffix('.o')
    subprocess.run([cc, '-std=c11', '-O2', '-fPIC', '-I', PORT.parents[1] / 'core/runtime',
                    '-include', HERE / 'aptx_demux.h', '-c', generated, '-o', obj], check=True)
    lines = subprocess.check_output(['make', '-snW', 'libavformat/libavformat.a', 'V=1', 'ffprobe_g'],
                                    cwd=target, text=True).splitlines()
    link, = [shlex.split(line) for line in lines if ' -o ffprobe_g ' in line]
    changed = work / 'ffprobe'
    link[link.index('ffprobe_g')] = str(changed)
    link.insert(1, str(obj))
    subprocess.run(link, cwd=target, check=True)
    return changed


def packets(program, kind, media, pipe):
    argv = [program, '-v', 'error', '-f', kind, '-i', 'pipe:0' if pipe else media,
            '-show_packets', '-show_data', '-of', 'json']
    body = media.read_bytes() if pipe else None
    return json.loads(subprocess.run(argv, input=body, capture_output=True, check=True).stdout)['packets']


def compare(build, native, cc, observed, work):
    changed = relink(build, native, cc, work)
    rows = []
    for kind, ext in [('aptx', 'aptx'), ('aptx_hd', 'aptxhd')]:
        for suffix in ('short-aligned', 'short-corrupt'):
            media = observed / kind / (suffix + '.' + ext)
            for pipe in (False, True):
                old = packets(build / 'stock/ffprobe', kind, media, pipe)
                assert old == packets(build / 'vive/ffprobe', kind, media, pipe)
                new = packets(changed, kind, media, pipe)
                assert old[:-1] == new[:-1] and len(old) == len(new) == 3
                before, after = old[-1].pop('flags'), new[-1].pop('flags')
                assert old[-1] == new[-1] and (before != after) == (suffix == 'short-aligned')
                assert 'C' in after
                rows.append(dict(format=kind, film=suffix, pipe=pipe, before=before, after=after))
    (work / 'results.json').write_text(json.dumps(rows, indent=2) + '\n')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    for flag in ('build', 'native', 'observed', 'work'):
        parser.add_argument('--' + flag, type=Path, required=True)
    parser.add_argument('--cc', default=os.environ.get('CC', 'clang'))
    opts = parser.parse_args()
    compare(opts.build.resolve(), opts.native.resolve(), opts.cc, opts.observed.resolve(), opts.work.resolve())
