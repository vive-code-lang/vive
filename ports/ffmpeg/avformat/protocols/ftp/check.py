"""Compare FFmpeg's FTP URL callbacks and commands against a local passive server."""
import argparse
from contextlib import contextmanager
import os
from pathlib import Path
import socket
import socketserver
import sys
import tempfile
import threading

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2]))
from avformat.protocols.check import capture, observer, verify_callbacks
from avformat.protocols.ftp.build import ROOTS

DATA = bytes(range(1, 96))
LISTING = (b'type=cdir; .\r\ntype=pdir; ..\r\ntype=dir; children\r\n'
           b'type=file;size=95;modify=20260203040506;UNIX.mode=640;UNIX.uid=12;UNIX.gid=13; demo.bin\r\n'
           b'type=OS.unix=slink:; link\r\n')


class Peer(socketserver.StreamRequestHandler):
    def reply(self, text):
        self.wfile.write(text.encode() + b'\r\n')

    def handle(self):
        self.connection.settimeout(8)
        state = self.server
        mode = state.mode
        data = None
        restart = 0
        try:
            if mode == 'bad-greeting':
                self.reply('530 rejected')
                return
            if mode == 'long-greeting':
                self.reply('120 ' + 'x' * 2600 + '\r\n220-' + 'y' * 1200 + '\r\n220 Welcome')
            else:
                self.reply('120 wait\r\n220-test\r\n123-x\r\n220 Welcome')
            while line := self.rfile.readline():
                cmd, _, param = line.rstrip(b'\r\n').decode().partition(' ')
                state.commands.append((cmd, param))
                if cmd == 'USER':
                    self.reply('230 no password' if mode == 'no-pass-needed' else '331 password required')
                elif cmd == 'PASS':
                    self.reply('530 no' if mode == 'wrong-pass' else '230 welcome')
                elif cmd == 'TYPE':
                    self.reply('500 no' if mode == 'no-binary' else '200 binary')
                elif cmd == 'FEAT':
                    if mode == 'no-feat':
                        self.reply('500 no features')
                    else:
                        self.reply('123 junk\r\n211-Features\r\n UTF8\r\n123 junk\r\n211 done')
                elif cmd == 'OPTS':
                    self.reply('202 enabled')
                elif cmd == 'PWD':
                    self.reply('257 missing quotes' if mode == 'bad-pwd' else '257 "/base" here')
                elif cmd == 'REST':
                    restart = int(param)
                    self.reply('500 unsupported' if mode == 'stream' else '350 rest')
                elif cmd == 'SIZE':
                    self.reply('550 failed' if mode == 'unknown-size' else f'213 {len(DATA)}')
                elif cmd in ('EPSV', 'PASV'):
                    if cmd == 'EPSV' and mode in ('pasv','bad-passive'):
                        self.reply('229 invalid (||12|)')
                        continue
                    if mode == 'bad-passive':
                        self.reply('227 no endpoint (1,2,3,4)')
                        continue
                    if data: data.close()
                    data = socket.create_server(('127.0.0.1', 0))
                    data.settimeout(8)
                    port = data.getsockname()[1]
                    self.reply(f'229 endpoint (|||{port}|)' if cmd == 'EPSV' else
                               f'227 endpoint (192,,0,2,1,{port // 256},{port % 256})')
                elif cmd in ('RETR', 'STOR', 'NLST', 'MLSD'):
                    if cmd == 'MLSD' and mode == 'nlst':
                        self.reply('500 unsupported')
                        continue
                    if mode == 'bad-retr':
                        self.reply('550 failed')
                        continue
                    self.reply('150 transfer')
                    with data.accept()[0] as stream:
                        stream.settimeout(8)
                        if cmd == 'STOR':
                            parts = []
                            while part := stream.recv(65536):
                                parts.append(part)
                            state.upload.extend(b''.join(parts))
                        else:
                            payload = {'RETR': DATA[restart:], 'MLSD': (b'type=file; ' + b'x' * 4500 + b'\r\n') if mode == 'long-entry' else LISTING, 'NLST': b'a\r\nb\r\n'}[cmd]
                            stream.sendall(payload)
                    data.close()
                    data = None
                    self.reply('426 interrupted' if mode == 'bad-final' else '226 done')
                    restart = 0
                elif cmd == 'ABOR':
                    if data:
                        data.close()
                        data = None
                    if mode == 'reconnect-control' and not state.dropped:
                        state.dropped = True
                        return
                    self.reply('225 aborted')
                elif cmd == 'CWD':
                    self.reply('250 directory')
                elif cmd == 'DELE':
                    self.reply('550 use directory removal' if mode == 'rmd' else '250 removed')
                elif cmd == 'RMD':
                    self.reply('250 removed')
                elif cmd == 'RNFR':
                    self.reply('350 rename')
                elif cmd == 'RNTO':
                    self.reply('250 renamed')
                else:
                    raise AssertionError((cmd, param))
        except (ConnectionResetError, BrokenPipeError):
            pass
        finally:
            if data: data.close()
            state.done.set()


@contextmanager
def serve(mode):
    class Server(socketserver.ThreadingTCPServer):
        allow_reuse_address = True
    with Server(('127.0.0.1', 0), Peer) as server:
        server.mode, server.commands, server.upload = mode, [], bytearray()
        server.dropped = False
        server.done = threading.Event()
        thread = threading.Thread(target=server.serve_forever, kwargs={'poll_interval': 0.005})
        thread.start()
        try:
            yield server, f'127.0.0.1:{server.server_address[1]}'
        finally:
            server.shutdown()
            thread.join()


def histories(exe, cli):
    runs = [
        ('epsv', '', ['r7', 'c-2', 'r4', 'e-3', 'r9', 'r5', 'r1', 's0', 'r4']),
        ('pasv', 'user%2Btest:pw%40fixture@', ['z', 's18', 'r5', 'r0']),
        ('stream', '', ['z', 's5', 'r3', 'e-5']),
        ('unknown-size', '', ['z', 'e-1', 'r4']),
        ('bad-pwd', '', []), ('bad-greeting', '', []), ('wrong-pass', '', []),
        ('no-binary', '', []), ('no-pass-needed', 'named@', ['r1']),
        ('no-feat', '', ['r1']), ('bad-passive', '', ['r3']), ('bad-retr', '', ['r3']),
        ('bad-final', '', ['R95', 'r1']), ('epsv', 'line%0abreak@', []),
        ('epsv', 'named@', []), ('epsv', '', ['opt:ftp-user=option', 'opt:ftp-password=x', 'r1']),
        ('epsv', '', ['write', 'wwriter', 'w data', 'z', 's0']),
        ('epsv', '', ['opt:ftp-write-seekable=1','write','wedit','z']),
        ('epsv', '', ['@dir']), ('nlst', '', ['@dir']), ('epsv', '', ['@move']),
        ('rmd', '', ['@delete']), ('epsv', '', ['@delete']),
        ('epsv', '', ['cli-read']), ('epsv', '', ['cli-write']),
        ('long-greeting', '', ['r2']), ('long-entry', '', ['@dir']),
        ('epsv', '', ['opt:ftp-user='+'x'*1018]), ('epsv', '', ['opt:ftp-user=u','opt:ftp-password='+('p'*1018)]),
        ('reconnect-control', '', ['s18','r3','s4','r2']), ('epsv', '', ['shutdown-write','r1','shutdown-write'])
    ]
    result = []
    for mode, auth, ops in runs:
        with serve(mode) as (server, address):
            uri = f'ftp://{auth}{address}/demo.bin'
            if ops == ['cli-read']:
                ret = capture([cli,'-v','error','-f','data','-i',uri,'-map','0','-c','copy','-f','data','pipe:1'], timeout=12)
                assert ret == (0, DATA, b''), ret
            elif ops == ['cli-write']:
                ret = capture([cli,'-v','error','-f','data','-i','pipe:0','-map','0','-c','copy','-f','data',uri],
                              input=DATA, timeout=12)
                assert ret[0] == 0, ret
            elif ops and ops[0].startswith('@'):
                ret = capture([exe, ops[0], uri, *([f'ftp://{address}/dest.dat'] if ops == ['@move'] else [])], timeout=12)
            else:
                ret = capture([exe,uri,*ops],timeout=12)
            assert ret[0] == 0 and server.done.wait(8), (mode, ops, ret, server.commands)
        commands = server.commands
        if mode == 'pasv':
            assert ('USER','user+test') in commands and ('PASS','pw@fixture') in commands and ('PASV','') in commands
        if ops == ['@dir'] and mode != 'long-entry':
            assert b'entry demo.bin' in ret[1] if mode != 'nlst' else b'entry a' in ret[1], ret
        if ops == ['cli-write']: assert server.upload == DATA
        if ops == ['@move']: assert ('RNTO','/dest.dat') in commands, commands
        result.append((ret, commands, bytes(server.upload)))
    return result


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('build',type=Path)
    p.add_argument('--cc', default=os.environ.get('CC','clang'))
    args=p.parse_args()
    root=args.build.resolve()
    verify_callbacks(root,{'ftp':ROOTS})
    with tempfile.TemporaryDirectory() as work:
        both=[histories(observer(root/mode,Path(work)/mode,root/'link',args.cc),root/mode/'ffmpeg')
              for mode in ('stock','vive')]
        for i,(stock,vive) in enumerate(zip(*both)):
            assert stock==vive,(i,stock,vive)
        print(f'{len(both[0])} FTP callback and CLI histories matched, including wire commands, endpoint negotiation, credentials, seek, directory metadata and payloads.')


if __name__=='__main__':
    main()
