"""Compare tee child state and MD5 URL callbacks with the original FFmpeg registrations."""
import argparse
import hashlib
import os
from pathlib import Path
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2]))
from avformat.protocols.check import capture, observer


def histories(exe, work):
    observations = []
    a, b, named, escaped = (work / name for name in ('a', 'b', 'digest', 'with|separator'))
    cases = [
        ('md5:', [], ['wabc', 'w', 'wdef']),
        (f'md5:{named}', [], ['wabc', 'wdef']),
        (f'md5:{work}/missing/out', [], ['wabc']),
        ('tee:', [], ['wabc']),
        (f'tee:[truncate=0]{a}|[pkt_size=7:blocksize=2]{b}', [], ['w0123456789', 'wA']),
        (f'tee:[]\'{escaped}\'|{b}', [], ['wescaped']),
        (f'tee:{a}|{work}/missing/out', [], ['wnever']),
        (f'tee:{a}||{b}', [], ['wnever']),
        (f'tee:[=]{a}', [], []),
        (f'tee:[bad]{a}', [], []),
        (f'tee:{a}|md5:{named}', ['opt:protocol_whitelist=tee,file,md5'], ['wabc', 'wdef']),
        (f'tee:[pkt_size=77]{a}|[pkt_size=9]{b}', [], ['w'])]
    for uri, options, writes in cases:
        a.write_bytes(b'preserve-in-tail')
        for path in (b, named, escaped):
            path.unlink(missing_ok=True)
        obs = capture([exe, uri, *options, 'write', *writes])
        assert obs[0] == 0, (uri, obs)
        outputs = {path.name: path.read_bytes() for path in (a, b, named, escaped) if path.exists()}
        observations.append((obs, outputs))
    digest = hashlib.md5(b'abcdef').hexdigest().encode() + b'\n'
    assert digest in observations[0][0][1]
    assert observations[1][1]['digest'] == digest
    assert observations[4][1]['a'] == b'0123456789A-tail'
    assert observations[5][1]['with|separator'] == b'escaped'
    assert observations[10][1]['digest'] == digest
    assert b'packet 0/9' in observations[11][0][1]
    return observations


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('build', type=Path)
    parser.add_argument('--cc', default=os.environ.get('CC', 'clang'))
    args = parser.parse_args()
    build = args.build.resolve()
    with tempfile.TemporaryDirectory() as temp:
        work = Path(temp)
        modes = ('stock', 'vive')
        observations = [histories(observer(build / mode, work / mode, build / 'link', args.cc), work)
                        for mode in modes]
        for i, (stock, vive) in enumerate(zip(*observations)):
            assert stock == vive, (i, stock, vive)
        payload = bytes(range(251)) * 17 + b'\0end'
        media, left, right = (work / name for name in ('media', 'left', 'right'))
        media.write_bytes(payload)
        for mode in modes:
            command = [build / mode / 'ffmpeg', '-v', 'error', '-y', '-f', 'data', '-i', media,
                       '-map', '0', '-c', 'copy', '-f', 'data']
            status, out, err = capture([*command, 'md5:'])
            assert (status, out, err) == (0, hashlib.md5(payload).hexdigest().encode() + b'\n', b''), (mode, status, out, err)
            assert capture([*command, f'tee:{left}|{right}']) == (0, b'', b'')
            assert left.read_bytes() == right.read_bytes() == payload
            left.unlink()
            right.unlink()
        print(f'{len(observations[0])} registered URL write/close histories matched; both binaries produced the expected digest and files.')


if __name__ == '__main__':
    main()
