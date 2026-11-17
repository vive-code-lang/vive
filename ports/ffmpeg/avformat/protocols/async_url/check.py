"""Compare prefetch, retained history and worker seek/cancel/close on original FFmpeg URLs."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import socket
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2]))
from avformat.protocols.async_url.build import ROOTS
from avformat.protocols.check import capture, observer, verify_callbacks


def blocked_transport(exe):
    with socket.create_server(('127.0.0.1', 0)) as listener, ThreadPoolExecutor(1) as pool:
        listener.settimeout(15)
        def peer():
            conn, _ = listener.accept()
            with conn:
                conn.settimeout(15)
                conn.sendall(b'!' + bytes(4095))
                return conn.recv(1)
        closed = pool.submit(peer)
        uri = f'async:tcp://127.0.0.1:{listener.getsockname()[1]}'
        result = capture([exe, uri, 'opt:protocol_whitelist=async,tcp', 'r1', 'abort', 'r1', 'allow', 'r1'], timeout=15)
        assert closed.result() == b'' and b'read 1 21\nread -' in result[1], result
        return result


def histories(exe, work):
    large = work / 'large'
    high = 12 * 1024 * 1024
    with large.open('wb') as stream:
        stream.write(bytes(range(251)) * 3)
        stream.seek(4 * 1024 * 1024)
        stream.write(b'readback-boundary')
        stream.seek(high)
        stream.write(b'worker-seek')
        stream.truncate(high + 512)
    tiny = work / 'small'
    tiny.write_bytes(b'0123456789abcdef')
    whitelist = 'opt:protocol_whitelist=async,file,pipe,data,tcp'
    cases = [
        ('async:' + str(large), ['z', 'r1', 'R17', 's3', 'R7', f's{high}', 'R11', 'c-9', 'R5']),
        ('async:' + str(large), ['D4194336', 's0', 'R8', 's4194304', 'R17', 's0', 'R5']),
        ('async:' + str(tiny), ['r0', 's0', 'R7', 'c-5', 'R2', 's30', 'r1', 'e0', 's-1', 's2', 'R4']),
        ('async:pipe:0', ['z', 'r1', 's14', 'r1', 'c-6', 'R4', 's550', 'r1', 's2', 'R2']),
        ('async:data:,abcdef', ['R5', 's1', 'R3', 's300000', 'r1']),
        ('async:' + str(tiny), ['r1', 'abort', 'r1', 'allow', 'r1']),
        ('async:' + str(work / 'missing'), ['r1']),
    ]
    out = []
    for uri, ops in cases:
        rec = capture([exe, uri, whitelist, *ops], input=b'0123456789abcdef' if 'pipe:' in uri else None, timeout=15)
        assert rec[0] == 0, (uri, rec)
        out.append(rec)
    assert b'read 11 776f726b65722d7365656b' in out[0][1]
    assert b'read 17 726561646261636b2d626f756e64617279' in out[1][1]
    assert b'seek 16\nread -' in out[2][1] and b'seek 16\nread -' in out[3][1]
    assert b'read 1 30\nread -' in out[5][1]
    out.append(blocked_transport(exe))
    return out


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('build', type=Path)
    parser.add_argument('--cc', default=os.environ.get('CC', 'clang'))
    args = parser.parse_args()
    build = args.build.resolve()
    verify_callbacks(build, {'async': ROOTS})
    with tempfile.TemporaryDirectory() as temp:
        work = Path(temp)
        outputs = []
        for mode in ('stock', 'vive'):
            exe = observer(build / mode, work / mode, build / 'link', args.cc)
            outputs.append(histories(exe, work))
            data = bytes(range(251)) * 570
            result = capture([build / mode / 'ffmpeg', '-v', 'error', '-protocol_whitelist', 'async,pipe',
                              '-f', 'data', '-i', 'async:pipe:0', '-map', '0', '-c', 'copy', '-f', 'data', 'pipe:1'], input=data)
            assert result == (0, data, b''), (mode, result[0], result[2])
        for i, (stock, vive) in enumerate(zip(*outputs)):
            assert stock == vive, (i, stock, vive)
        print(f'{len(outputs[0])} async callback histories matched, including retained and worker seeks, interruption during TCP IO and joined close; both ffmpeg streams matched.')


if __name__ == '__main__':
    main()
