"""Exercise the registered Icecast protocol against a local HTTP source receiver."""
import argparse
from base64 import b64encode
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import re
import socket
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2]))
from avformat.protocols.check import capture, observer, verify_callbacks
from avformat.protocols.icecast.build import ROOTS
from avformat.protocols.network.check import certificates


def source(run, auth, options, payloads, *, context=None, denied=False):
    """Save exactly the command, headers and unchunked media the receiver saw."""
    with socket.create_server(('127.0.0.1', 0)) as server, ThreadPoolExecutor(1) as pool:
        server.settimeout(12)
        def receive():
            connection, _ = server.accept()
            with connection:
                connection.settimeout(12)
                with context.wrap_socket(connection, server_side=True) if context else connection as wire:
                    with wire.makefile('rb') as stream:
                        request = stream.readline().rstrip(b'\r\n')
                        headers = []
                        while True:
                            field = stream.readline()
                            if field in (b'\r\n', b''):
                                break
                            key, value = field.rstrip(b'\r\n').split(b':', 1)
                            if key.lower() == b'host':
                                value = b' localhost'
                            headers.append((key.lower(), value.strip()))
                        if denied:
                            wire.sendall(b'HTTP/1.1 403 Denied\r\nContent-Length: 0\r\n\r\n')
                            return request, headers, b''
                        if (b'expect', b'100-continue') in headers:
                            wire.sendall(b'HTTP/1.1 100 Continue\r\n\r\n')
                        data = stream.read(sum(map(len, payloads)))
                        try:
                            wire.sendall(b'HTTP/1.1 200 OK\r\nContent-Length: 0\r\n\r\n')
                        except (ConnectionResetError, BrokenPipeError):
                            pass
                        return request, headers, data
        result = pool.submit(receive)
        port = server.getsockname()[1]
        uri = f'icecast://{auth}127.0.0.1:{port}/live.ogg?station=1'
        proc = run(uri, options, payloads, context is not None)
        observed = result.result()
        cleaned = re.sub(rb'0x[0-9a-fA-F]+', b'ADDRESS', proc[2]).replace(str(port).encode(), b'PORT')
        return (proc[0], proc[1], cleaned), observed


def exercise(exe, cli, tls):
    whitelist = 'icecast,http,https,tls,tcp'
    env = os.environ | {'VIVE_PROTOCOL_TEST_LOG': '1'}
    def callbacks(uri, options, blocks, secure):
        return capture([exe, uri, 'opt:protocol_whitelist=' + whitelist,
                        *['opt:' + option for option in options], *(['opt:tls=1'] if secure else []),
                        'write', *['w' + body.decode('ascii') for body in blocks]], env=env, timeout=12)
    def command(uri, options, blocks, secure):
        argv = [cli, '-v', 'warning', '-f', 'data', '-i', 'pipe:0', '-map', '0', '-c', 'copy', '-f', 'data']
        for opt in options:
            k, v = opt.split('=', 1)
            argv.extend(['-' + k, v])
        return capture([*argv, *(['-tls', '1'] if secure else []), '-protocol_whitelist', whitelist, uri],
                       input=b''.join(blocks), timeout=12)
    cases = [
        ('', [], [b'OggSexample', b'OpusHeadsecond'], b'source:', b'application/ogg'),
        ('writer@', ['password=opt', 'ice_name=Demo', 'ice_description=sample',
                    'ice_genre=one', 'ice_url=https://example.invalid/live', 'ice_public=1',
                    'user_agent=station'], [b'OpusHeadstream'], b'writer:opt', b'audio/ogg'),
        ('writer:uri@', ['password=other', 'content_type=audio/ogg'], [b'OggSexample'], b'writer:uri', None),
        (':@', ['content_type='], [b'unknown first'], b':', None),
        ('', ['legacy_icecast=1'], [b'a', b'OggSexample'], b'source:', None),
        ('', [], [b'unknown first'], b'source:', b'unsupported format'),
    ]
    output = []
    for auth, opts, blocks, basic, notice in cases:
        result, wire = source(callbacks, auth, opts, blocks)
        assert result[0] == 0 and b'open 0\n' in result[1], result
        request, fields, received = wire
        method = b'SOURCE' if 'legacy_icecast=1' in opts else b'PUT'
        assert request == method + b' /live.ogg?station=1 HTTP/1.1' and received == b''.join(blocks), wire
        headers = dict(fields)
        assert headers[b'authorization'] == b'Basic ' + b64encode(basic), headers
        assert headers[b'ice-public'] == (b'1' if 'ice_public=1' in opts else b'0'), headers
        assert headers[b'content-type'] == (b'audio/ogg' if 'content_type=audio/ogg' in opts else b'audio/mpeg')
        if 'ice_name=Demo' in opts:
            assert [v for k, v in fields if k.startswith(b'ice-')] == [
                b'Demo', b'sample', b'https://example.invalid/live', b'one', b'1']
            assert headers[b'user-agent'] == b'station'
        if notice:
            assert notice in result[2], result
        else:
            assert b'NOT set!' not in result[2] and b'unsupported format' not in result[2], result
        output.append((result, wire))
    result, wire = source(callbacks, '', [], [], denied=True)
    assert b'open -' in result[1] and wire[2] == b'', (result, wire)
    output.append((result, wire))
    for path, args in [('/mount', []), ('', ['write']), ('/', ['write']),
                       ('/mount', ['opt:ice_description=' + 'x' * 4000, 'write']),
                       ('/mount', ['opt:protocol_whitelist=icecast', 'write'])]:
        result = capture([exe, 'icecast://127.0.0.1:1' + path, *args], env=env, timeout=12)
        assert b'open -' in result[1], result
        output.append((result[0], result[1], re.sub(rb'0x[0-9a-fA-F]+', b'ADDRESS', result[2])))
    for context in ([None, tls] if tls else [None]):
        blocks = [b'\x1a\x45\xdf\xa3' + bytes(range(256)) * 73]
        result, wire = source(command, 'station:p@', [], blocks, context=context)
        assert result[0] == 0 and b'video/webm' in result[2] and wire[2] == blocks[0], (result, wire[:2])
        output.append((result, wire))
    return output


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('build', type=Path)
    p.add_argument('--cc', default=os.environ.get('CC', 'clang'))
    args = p.parse_args()
    root = args.build.resolve()
    verify_callbacks(root, {'icecast': ROOTS})
    with tempfile.TemporaryDirectory() as scratch:
        work = Path(scratch)
        tls = certificates(work) if '#define CONFIG_HTTPS_PROTOCOL 1' in (root/'vive/config_components.h').read_text() else None
        results = [exercise(observer(root/mode, work/mode, root/'link', args.cc), root/mode/'ffmpeg', tls)
                   for mode in ('stock', 'vive')]
        for i, (ref, got) in enumerate(zip(*results)):
            assert ref == got, (i, ref, got)
        print(f'{len(results[0])} Icecast source histories matched across wire headers, credentials, payloads and diagnostics, including real ffmpeg uploads.')


if __name__ == '__main__':
    main()
