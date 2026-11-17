"""Exercise IPFS and IPNS through FFmpeg and a local, range-aware HTTP gateway."""
import argparse
from contextlib import contextmanager
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
import os
from pathlib import Path
import sys
import tempfile
from threading import Thread

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2]))
from avformat.protocols.check import capture, observer

PAYLOAD = b'gateway\x00payload\xff12345'


@contextmanager
def gateway():
    seen = []
    class Server(BaseHTTPRequestHandler):
        def log_message(self, *args):
            pass

        def do_GET(self):
            seen.append(self.path)
            if self.path.endswith('/missing'):
                self.send_error(404)
                return
            field = self.headers.get('Range')
            start = int(field[6:].partition('-')[0]) if field else 0
            self.send_response(206 if field else 200)
            self.send_header('Content-Length', str(len(PAYLOAD) - start))
            self.send_header('Accept-Ranges', 'bytes')
            if field:
                self.send_header('Content-Range', f'bytes {start}-{len(PAYLOAD) - 1}/{len(PAYLOAD)}')
            self.end_headers()
            self.wfile.write(PAYLOAD[start:])

    with ThreadingHTTPServer(('127.0.0.1', 0), Server) as server:
        thread = Thread(target=server.serve_forever)
        thread.start()
        try:
            yield f'http://127.0.0.1:{server.server_port}', seen
        finally:
            server.shutdown()
            thread.join()


def histories(exe, work, endpoint, paths):
    user_home = work / 'gateway-user'
    config = user_home / '.ipfs'
    config.mkdir(parents=True, exist_ok=True)
    settings = config / 'gateway'
    # Isolate the child program's documented HOME-based discovery. The user's
    # home directory and the parent process environment are untouched.
    env = dict(os.environ, HOME=str(user_home))
    env.pop('IPFS_GATEWAY', None)
    env.pop('IPFS_PATH', None)
    results = []
    def observe(uri, options=(), overrides=None, expected=None, *, valid=False):
        before = len(paths)
        p = capture([exe, uri, *options, *(['r3', 'z', 's5', 'r3'] if valid else [])], env=env | (overrides or {}))
        actual = paths[before:]
        assert p[0] == 0, p
        if valid:
            assert b'read 3 676174' in p[1] and b'seek 5\nread 3 617900' in p[1], p
        else:
            assert b'open -' in p[1], p
        assert (set(actual) == {expected} if expected else not actual), (uri, actual, expected)
        results.append((p, actual))
    observe('ipfs://bafy/path?part=3', ['opt:gateway=' + endpoint + '/api'], expected='/api/ipfs/bafy/path?part=3', valid=True)
    observe('ipns://example/name', ['opt:gateway=' + endpoint + '/'], expected='/ipns/example/name', valid=True)
    observe('ipfs://cid', ['opt:gateway=' + endpoint], {'IPFS_GATEWAY': 'bad'}, '/ipfs/cid', valid=True)
    observe('ipfs://cid', overrides={'IPFS_GATEWAY': endpoint + '/env/'}, expected='/env/ipfs/cid', valid=True)
    settings.write_text(endpoint + '/cfg\r\nignored\n')
    observe('ipns://name', overrides={'IPFS_PATH': str(config) + '/'}, expected='/cfg/ipns/name', valid=True)
    observe('ipfs://from-home', expected='/cfg/ipfs/from-home', valid=True)
    for bad in ('ipfs:', 'ipns://', 'ipfs://'):
        observe(bad, ['opt:gateway=' + endpoint])
    observe('ipfs://cid', ['opt:gateway=file://invalid'])
    observe('ipfs://missing', ['opt:gateway=' + endpoint], expected='/ipfs/missing')
    observe('ipfs://cid', overrides={'IPFS_PATH': str(config)})
    observe('ipfs://cid', overrides={'IPFS_GATEWAY': ''})
    observe('ipfs://cid', overrides={'IPFS_GATEWAY': 'z' * 10000})
    observe('ipfs://cid', ['opt:gateway=' + 'z' * 10000])
    settings.write_bytes(b'\r\n')
    observe('ipfs://cid')
    settings.write_bytes(b'')
    observe('ipfs://cid')
    settings.unlink()
    observe('ipfs://cid')
    return results


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('build', type=Path)
    parser.add_argument('--cc', default=os.environ.get('CC', 'clang'))
    args = parser.parse_args()
    build = args.build.resolve()
    with tempfile.TemporaryDirectory() as temp, gateway() as (endpoint, paths):
        work = Path(temp)
        states = []
        for mode in ('stock', 'vive'):
            exe = observer(build / mode, work / mode, build / 'link', args.cc)
            states.append(histories(exe, work, endpoint, paths))
            result = capture([build / mode / 'ffmpeg', '-v', 'error', '-gateway', endpoint, '-f', 'data',
                              '-i', 'ipfs://cli', '-map', '0', '-c', 'copy', '-f', 'data', 'pipe:1'])
            assert result == (0, PAYLOAD, b''), result
        for i, (stock, vive) in enumerate(zip(*states)):
            assert stock == vive, (i, stock, vive)
        print(f'{len(states[0])} resolved gateway URL histories matched; both ffmpeg commands copied the expected local response body.')


if __name__ == '__main__':
    main()
