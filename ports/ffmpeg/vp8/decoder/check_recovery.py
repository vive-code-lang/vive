"""Compare AVFrame ownership, field pitch, decoder refusals and VP8 recovery with stock."""
import argparse
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from upstream.avclient import client_link


def observer(build, output):
    cmd = client_link(build)
    cmd[cmd.index('-o') + 1] = str(output)
    subprocess.run([cmd[0], '-std=c17', '-I.', '-Isrc', HERE / 'observe.c', *cmd[1:]],
                   cwd=build, check=True)


def read_ivf(path):
    data = path.read_bytes()
    at = int.from_bytes(data[6:8], 'little')
    header = data[:at]
    packets = []
    while at < len(data):
        size, = struct.unpack_from('<I', data, at)
        packets.append(data[at + 12:at + 12 + size])
        at += 12 + size
    return header, packets


def recovery_inputs(vectors, work):
    normal = vectors / 'vp80-00-comprehensive-002.ivf'
    yield 'allocator', normal, (2, 1, 0, 0)
    yield 'format', normal, (0, 1, 1, 0)
    yield 'negative-pitch', normal, (0, 1, 0, 1)
    for sample, label, n in [('002', 'key-zero-run', 128), ('010', 'inter-zero-run', 75)]:
        header, packets = read_ivf(vectors / f'vp80-00-comprehensive-{sample}.ivf')
        key, inter, following = packets[:3]
        is_key = label.startswith('key')
        unit = key if is_key else inter
        header_bytes = int.from_bytes(unit[:3], 'little') >> 5
        start = (10 if is_key else 3) + header_bytes
        cut = unit[:start + n]
        sequence = [cut, inter, key, inter] if is_key else [key, cut, following, key, inter]
        tape = work / (label + '.ivf')
        tape.write_bytes(header + b''.join(struct.pack('<IQ', len(packet), i) + packet
                                           for i, packet in enumerate(sequence)))
        yield label, tape, (0, 1, 0, 0)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    for flag in ('stock', 'checked', 'vectors'):
        cli.add_argument('--' + flag, type=Path, required=True)
    args = cli.parse_args()
    with tempfile.TemporaryDirectory() as folder:
        work = Path(folder)
        for build, tag in [(args.stock, 'stock'), (args.checked, 'checked')]:
            observer(build.resolve(), work / tag)
        for label, path, options in recovery_inputs(args.vectors.resolve(), work):
            expected = None
            for tag, decoder in [('stock', 'vp8'), ('checked', 'vp8'), ('checked', 'vp8_vive')]:
                pixels = work / f'{tag}-{decoder}.raw'
                trace = subprocess.check_output([work / tag, decoder, path, *map(str, options), pixels])
                actual = trace, pixels.read_bytes()
                if expected is None:
                    expected = actual
                elif actual != expected:
                    raise ValueError(f'{label}: {decoder} frame pixels or ownership trace differ')
            print(label, 'matched')


if __name__ == '__main__':
    main()
