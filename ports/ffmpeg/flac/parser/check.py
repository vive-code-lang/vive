"""Compare consumed input, packet bytes, timestamps and channel layout at every public FLAC parser call."""
import argparse
from dataclasses import dataclass
import filecmp
import json
from pathlib import Path
import random
import struct
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from flac_framing_check import header

SEEK, REOPEN = 0xfffffffe, 0xffffffff


def build_client(build, directory):
    """Use the configured build's compiler, dependency archives and platform libraries."""
    directory.mkdir(parents=True, exist_ok=True)
    target, obj = directory / 'parser-client', directory / 'client.o'
    rules = directory / 'client.mk'
    source = HERE / 'client.c'
    rules.write_text(f'{target}: {source} $(FF_DEP_LIBS)\n'
                     f'\t$(CC) $(CPPFLAGS) $(CFLAGS) -I. -I"$(SRC_PATH)" -c "{source}" -o "{obj}"\n'
                     f'\t$(call LINK,$(LDFLAGS) $(LDEXEFLAGS) $(LD_O) "{obj}" $(FF_EXTRALIBS))\n')
    subprocess.run(['make', '-f', 'Makefile', '-f', rules, target], cwd=build, check=True)
    return target


def chunks(data, size):
    return [data[i:i + size] for i in range(0, len(data), size)]


def audio_offset(flac):
    assert flac[:4] == b'fLaC'
    at = 4
    while True:
        kind = flac[at]
        at += 4 + int.from_bytes(flac[at + 1:at + 4], 'big')
        if kind & 128:
            return at


def encode(build, out, block, depth, samples):
    data = random.Random(89 + depth).randbytes(samples * 2 * (depth // 8))
    path = out / f'input-{depth}.flac'
    args = ['-f', f's{depth}le', '-ar', '44100', '-ac', '2', '-i', 'pipe:0',
            '-c:a', 'flac', '-compression_level', '0', '-frame_size', str(block),
            '-bits_per_raw_sample', str(depth), '-bitexact', '-strict', 'experimental']
    subprocess.run([build / 'ffmpeg', '-v', 'error', '-y', *args, path], input=data, check=True)
    return path, path.read_bytes()


def reference_packets(build, path, data):
    rows = json.loads(subprocess.check_output([
        build / 'ffprobe', '-v', 'error', '-show_packets', '-show_entries', 'packet=pos,size',
        '-of', 'json', path]))['packets']
    return [data[int(row['pos']):int(row['pos']) + int(row['size'])] for row in rows]


def frame(index, samples, rate, variable):
    """Generate a mono constant frame, including its independent header and frame CRCs."""
    raw = header(0x60 | rate, 8, chr(index).encode(), bytes([samples - 1]), variable)
    raw += b'\0' + struct.pack('>h', index)
    crc = 0
    for byte in raw:
        crc ^= byte << 8
        for _ in range(8):
            crc = ((crc << 1) ^ (0x8005 if crc & 0x8000 else 0)) & 0xffff
    return raw + struct.pack('>H', crc)


@dataclass
class Case:
    name: str
    modes: int
    records: list
    expected: bytes | None = None


def cases(build, out, samples):
    path, file = encode(build, out, 192, 16, 23 * 192 + 31)
    packets = reference_packets(build, path, file)
    raw = b''.join(packets)
    assert len(packets) == 24 and raw == file[audio_offset(file):]
    for mode in (0, 2):
        for size in (1, 7, 16, 257, 4096, len(raw)):
            yield Case(f'pcm16-chunk-{size}-flags-{mode}', mode, chunks(raw, size), raw)
        yield Case(f'native-metadata-{mode}', mode, chunks(file, 2051), file)
    for mode in (1, 3):
        yield Case(f'complete-frames-{mode}', mode, packets, raw)
        yield Case(f'complete-invalid-{mode}', mode, [b'not a frame', *packets[:3]], b'not a frame' + b''.join(packets[:3]))
    yield Case('preserve-stereo-downmix', 6, chunks(raw, 2051), raw)
    yield Case('resolve-unspecified-stereo', 10, chunks(raw, 2051), raw)
    yield Case('complete-with-caller-rate', 7, packets, raw)

    counted, start = [], 0
    for i in range(23):
        n = 16 + i % 4
        counted.append(frame(start, n, 9, True))
        start += n
    stream = b''.join(counted)
    yield Case('variable-number', 2, chunks(stream, 17), stream)
    yield Case('replace-stereo-with-mono', 6, chunks(stream, 17), stream)
    yield Case('variable-complete', 3, counted, stream)
    # A CRC-8-valid false header inside a frame competes with the originals
    # on either side. Corrupt the true frame footer as well to change scores.
    damaged = counted.copy()
    damaged[4] = counted[4][:-2] + counted[19] + counted[4][-2:]
    damaged[11] = counted[11][:-1] + bytes([counted[11][-1] ^ 1])
    damaged[15] = frame(2, 32, 10, False)
    payload = b'\xff\xf8junk' + b''.join(damaged) + b'tail'
    for size in (5, 512):
        yield Case(f'competing-headers-{size}', 2, chunks(payload, size))
    # Five consecutive bad footers exceed the parser's four-header lookahead.
    # A selected link then reports a CRC failure even with clean frames on
    # both sides. Changing rates within the run also exercises score penalties.
    corrupt = []
    for i in range(48):
        damaged = 8 <= i < 13
        packet = frame(i, 16, 10 if damaged and i % 2 else 9, False)
        corrupt.append(packet[:-1] + bytes([packet[-1] ^ damaged]))
    yield Case('selected-crc-warning', 2, [b''.join(corrupt)])
    yield Case('truncated-final-frame', 0, chunks(stream[:-4], 23))
    yield Case('drain-and-reopen', 2, [*chunks(raw, 239), b'', SEEK, *chunks(stream, 31),
                                        b'', REOPEN, *chunks(raw, 1023)], raw + stream + raw)
    yield Case('seek-with-buffered-input', 0, [raw[:300], SEEK, *chunks(stream, 289)], stream)
    yield Case('empty-stream', 0, [], b'')

    # A single actual, uncompressed 32-bit frame exceeds the initial parser
    # FIFO. av_parser_parse2 can discard sparse inputs that AVCodec decodes.
    _, wide = encode(build, out, 65535, 32, 65536)
    wide = wide[audio_offset(wide):]
    for size in (8192, 106496, len(wide)):
        yield Case(f'sparse-65535-{size}', 0, chunks(wide, size))
    if samples:
        for sample in ('filter/hdcd.flac', 'filter/seq-3341-7_seq-3342-5-24bit.flac',
                       'cover_art/cover_art.flac'):
            file = (samples / sample).read_bytes()
            raw = file[audio_offset(file):]
            yield Case(f'fate-{Path(sample).stem}', 2, chunks(raw, 32749), raw)


def check(case, programs, out):
    source = out / 'fragments.bin'
    with source.open('wb') as sink:
        for record in [*case.records, b'', b'']:
            if isinstance(record, int):
                sink.write(struct.pack('>I', record))
            else:
                sink.write(struct.pack('>I', len(record)))
                sink.write(record)
    for role, program in programs.items():
        with (out / f'{role}.trace').open('wb') as trace, (out / f'{role}.diagnostics').open('wb') as diagnostics:
            subprocess.run([program, str(case.modes), source, out / f'{role}.packets'],
                           stdout=trace, stderr=diagnostics, check=True)
    if case.expected is not None and (out / 'stock.packets').read_bytes() != case.expected:
        raise ValueError(f'{case.name}: stock packet payload differs from the original stream')
    if 'candidate' in programs:
        for kind in ('trace', 'packets', 'diagnostics'):
            if not filecmp.cmp(out / f'stock.{kind}', out / f'candidate.{kind}', shallow=False):
                raise ValueError(f'{case.name}: {kind} mismatch; inputs and both results are in {out}')
    rows = [line.split() for line in (out / 'stock.trace').read_text().splitlines()
            if line not in ('reopen', 'seek')]
    messages = (out / 'stock.diagnostics').read_text().splitlines()
    return dict(case=case.name, calls=len(rows), packets=sum(int(r[3]) > 0 for r in rows),
                output_bytes=sum(int(r[3]) for r in rows), diagnostics=messages)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--stock', type=Path, required=True)
    cli.add_argument('--candidate', type=Path)
    cli.add_argument('--candidate-client', type=Path)
    cli.add_argument('--samples', type=Path, help='official FATE sample tree')
    cli.add_argument('--out', required=True, type=Path)
    args = cli.parse_args()
    out, stock = args.out.resolve(), args.stock.resolve()
    out.mkdir(parents=True, exist_ok=True)
    programs = {'stock': build_client(stock, out / 'stock-client')}
    if args.candidate_client:
        programs['candidate'] = args.candidate_client.resolve()
    elif args.candidate:
        programs['candidate'] = build_client(args.candidate.resolve(), out / 'candidate-client')
    rows = [check(case, programs, out) for case in cases(stock, out, args.samples)]
    (out / 'result.json').write_text(json.dumps(dict(programs={k: str(v) for k, v in programs.items()},
                                                     cases=rows), indent=2) + '\n')
    print(f'{len(rows)} cases, {sum(r["calls"] for r in rows)} parser calls per build; '
          + ', '.join(programs))


if __name__ == '__main__':
    main()
