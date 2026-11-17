"""Exercise FFmpeg's shared socket system and proxy matching with real loopback peers."""
import argparse
import errno
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[3]))
from avformat.protocols.rtp.check import build_client


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('build', type=Path)
    args = parser.parse_args()
    patterns = ['<null>', '', ',', ' , ', '.', '*', '.example', '*.example', '*example', '*.', 'a, b',
                'a ,', 'MiXeD', 'strip, *Example.com', 'one.test two.test', 'x.example.', 'a\tb']
    hosts = ['<null>', '', '.', 'example', 'EXAMPLE', 'x.example', 'x.y.example', 'notexample',
             'example.', 'x.example.', 'MiXeD', 'mixed', 'a', 'b', 'two.test', 'example:8080', 'a\tb']
    cases = ''.join(p + chr(31) + h + '\n' for p in patterns for h in hosts).encode()
    runs = []
    with tempfile.TemporaryDirectory() as tmp:
        for mode in ['stock', 'vive']:
            target = (args.build / mode).resolve()
            client = build_client(target, HERE / 'observe.c', Path(tmp) / mode)
            fate = build_client(target, target / 'src/libavformat/tests/noproxy.c', Path(tmp) / (mode + '-fate'))
            assert subprocess.check_output([fate]) == (target / 'src/tests/ref/fate/noproxy').read_bytes()
            proxies = subprocess.check_output([client, 'proxy'], input=cases).splitlines()
            results = subprocess.check_output([client], timeout=15).splitlines()
            assert b'wait-empty %d' % -errno.EAGAIN in results
            assert b'wait-expire %d' % -errno.ETIMEDOUT in results
            assert results.count(b'accept-data 1 v') == 2 and results.count(b'listen-bind 1 x') == 2, results
            assert b'multicast 223.255.255.255 0' in results and b'multicast ff00:: 1' in results
            assert any(line.startswith(b'race 4446664 1 0 6 0 0314256 ') and line.endswith(b' q') for line in results)
            pending, = [line for line in results if line.startswith(b'staggered ')]
            if pending == b'staggered 0 2 2 1':
                cancel = next(line.split()[1] for line in results if line.startswith(b'wait-cancel '))
                assert b'race-cancel ' + cancel + b' 1' in results
            else:
                assert pending == b'staggered kernel did not retain a pending SYN', pending
            assert any(line.startswith(b'race 4444 3 2 -1 %d' % -errno.EACCES) for line in results)
            runs.append((proxies, results))
            print(f'{mode}: upstream no_proxy FATE, {len(proxies)} host patterns, and {len(results)} real '
                  'socket, listener, timeout, cancellation and ordered address-race observations passed. ' +
                  ('Two connections were pending together.' if pending == b'staggered 0 2 2 1' else pending.decode() + '.'), flush=True)
        assert runs[0] == runs[1], (runs[0][1], runs[1][1])


if __name__ == '__main__':
    main()
