"""Compare seekable and nonseekable sources, cache hit counts and read-ahead behavior."""
import argparse
import os
from pathlib import Path
import re
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2]))
from avformat.protocols.cache.build import ROOTS
from avformat.protocols.check import capture, observer, verify_callbacks


def histories(exe, work):
    file = work / 'source'
    data = bytes(range(251)) * 600
    # The data URL supplies deterministic source read boundaries. Pipe read
    # sizes may depend on how the kernel schedules the writer and reader.
    streamed = ('0123456789abcdef' * 4590).encode()
    file.write_bytes(data)
    cases = [
        ('cache:' + str(file), [], ['r7', 's0', 'r4', 'c2', 'r2', 'r7', 's0', 'r17', 'z']),
        ('cache:' + str(file), [], ['s130001', 'r9', 's3', 'r9', 's130005', 'r6', 's6', 'r6', 'e-2', 'r9']),
        ('cache:' + str(file), [], ['z', 's123456', 'r1', 's250000', 'r1', 's123456', 'r1', 'e-20', 'r4']),
        ('cache:pipe:0', [], ['r9', 's0', 'r7', 's150', 'r4', 's3', 'r8', 'z']),
        ('cache:pipe:0', ['opt:read_ahead_limit=7'], ['r4', 's10', 'r3', 's25', 'r2', 's1', 'r1']),
        ('cache:data:,' + streamed.decode(), ['opt:read_ahead_limit=-1'],
         ['r5', 's42000', 'r6', 'e-7', 'r9', 'r1', 's0', 'r6']),
        ('cache:data:,abcdefg', [], ['r3', 's0', 'r2', 's6', 'r9', 'r1', 'e-2', 'r4']),
        ('cache:' + str(work / 'missing'), [], ['r1']),
    ]
    env = os.environ | {'VIVE_PROTOCOL_TEST_LOG': '1'}
    results = []
    for i, (url, opts, ops) in enumerate(cases):
        status, out, err = capture([exe, url, 'opt:protocol_whitelist=cache,file,pipe,data', *opts, *ops],
                                   env=env, input=data[:200] if 'pipe:' in url else None)
        assert status == 0, (url, status, err)
        messages = re.sub(rb'0x[0-9a-f]+', b'<address>', err)
        results.append((out, messages))
        if i < len(cases) - 1:
            match = re.search(rb'Statistics, cache hits:(\d+) cache misses:(\d+)', messages)
            assert match and int(match[1]) > 0 and int(match[2]) > 0, (url, out, err)
    assert b'seek 42000\n' in results[5][0] and streamed[-7:].hex().encode() in results[5][0]
    return results


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('build', type=Path)
    parser.add_argument('--cc', default=os.environ.get('CC', 'clang'))
    args = parser.parse_args()
    build = args.build.resolve()
    verify_callbacks(build, {'cache': ROOTS})
    with tempfile.TemporaryDirectory() as temp:
        work = Path(temp)
        records = []
        for mode in ('stock', 'vive'):
            exe = observer(build / mode, work / mode, build / 'link', args.cc)
            records.append(histories(exe, work))
            data = bytes(range(251)) * 280
            result = capture([build / mode / 'ffmpeg', '-v', 'error', '-protocol_whitelist', 'cache,pipe',
                              '-f', 'data', '-i', 'cache:pipe:0', '-map', '0', '-c', 'copy', '-f', 'data', 'pipe:1'], input=data)
            assert result[0:2] == (0, data), (mode, result[0], result[2])
            records[-1].append(re.sub(rb'0x[0-9a-f]+', b'<address>', result[2]))
        for i, (stock, vive) in enumerate(zip(*records)):
            assert stock == vive, (i, stock, vive)
        print(f'{len(records[0]) - 1} cache callback histories matched bytes, positions, hit/miss counts and errors; both pipe-to-pipe commands matched.')


if __name__ == '__main__':
    main()
