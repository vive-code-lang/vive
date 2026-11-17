"""Compare RTMP tunneling at FFmpeg's URL and command boundaries."""
import argparse
from contextlib import contextmanager
from pathlib import Path
import socketserver
import sys
import tempfile
from threading import Thread

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2]))
from avformat.protocols.check import capture, observer, verify_callbacks
from avformat.protocols.network.check import certificates
from avformat.protocols.rtmp.build import MODULES
from avformat.protocols.rtmp.live import compare


@contextmanager
def tunnel(client_id=b'client \t\r\n', *, secure=None, reject=None):
    events = []
    class Peer(socketserver.StreamRequestHandler):
        def handle(self):
            while first := self.rfile.readline():
                method,path,version = first.strip().split()
                fields = {}
                while (row := self.rfile.readline()) not in (b'\r\n',b''):
                    k, _, v = row.partition(b':'); fields[k.lower()] = v.strip()
                data = self.rfile.read(int(fields.get(b'content-length',0)))
                events.append((method,path,fields.get(b'user-agent'),fields.get(b'content-type'),data))
                command = path.split(b'/')[1]
                body = {b'open':client_id,b'send':b'\x01reply',b'idle':b'\x02ready',b'close':b'\x00'}.get(command,b'')
                status = b'HTTP/1.1 403 denied' if command == reject else b'HTTP/1.1 200 OK'
                self.wfile.write(status+b'\r\nContent-Length: '+str(len(body)).encode()+b'\r\n\r\n'+body)
    class Server(socketserver.ThreadingTCPServer):
        daemon_threads=True
        def handle_error(self,request,client_address):
            if not isinstance(sys.exc_info()[1],(BrokenPipeError,ConnectionResetError)):
                super().handle_error(request,client_address)
    with Server(('127.0.0.1',0), Peer) as server:
        if secure:server.socket = secure.wrap_socket(server.socket,server_side=True)
        t=Thread(target=server.serve_forever,daemon=True);t.start()
        try:yield f'ffrtmphttp://127.0.0.1:{server.server_address[1]}',events
        finally:server.shutdown();t.join()


def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('build',type=Path);p.add_argument('--cc',default='clang')
    args=p.parse_args(); build=args.build.resolve()
    verify_callbacks(build,{'rtmphttp': MODULES['tunnel'][:-1], 'rtmpproto': tuple(n for key,roots in MODULES.items() if key != 'tunnel' for n in roots)})
    profiles=[]
    with tempfile.TemporaryDirectory() as scratch:
        work=Path(scratch);tls=certificates(work)
        compare(build,work)
        for mode in ('stock','vive'):
            exe=observer(build/mode,work/mode,build/'link',args.cc)
            results=[]
            cases=[(b'client \r\n',None,None,('both','wone','wtwo','r5','r5')),
                   (b'id',None,None,('both','nonblock','r3','r3')),
                   (b'0123',None,b'send',('both','wfail','r4')),
                   (b'x'*63,None,None,()),(b'x'*64,None,None,()),(b'',None,None,()),
                   (b'tls',tls,None,('opt:ffrtmphttp_tls=1','r3'))]
            for client_id,secure,reject,ops in cases:
                with tunnel(client_id,secure=secure,reject=reject) as (url,events):
                    ret,out,err=capture([exe,url,*ops],timeout=15)
                assert ret==0 and not err,(mode,ops,ret,out,err)
                results.append((out,events))
            with tunnel() as (url,events):
                proc=capture([build/mode/'ffprobe','-v','quiet','-f','data','-show_entries','stream=codec_type',
                              '-of','default=nw=1',url],timeout=15)
            assert proc==(0,b'codec_type=data\n',b''),(mode,proc)
            assert b'read 5 7265706c79' in results[0][0] and b'read 5 7265616479' in results[0][0],results[0]
            assert [e[1] for e in results[0][1]]==[b'/open/1',b'/send/client/0',b'/idle/client/1',b'/close/client/2']
            assert results[0][1][1][-1]==b'onetwo'
            assert all(row[2:4]==(b'Shockwave Flash',b'application/x-fcs') for row in results[0][1])
            assert results[4][0].startswith(b'open -'),results[4]
            profiles.append(results)
    assert profiles[0]==profiles[1],[(i,a,b) for i,(a,b) in enumerate(zip(*profiles)) if a!=b]
    print(f'{len(cases)} RTMP tunnel histories and registered ffprobe input matched; four crossed RTMP send/receive sessions delivered the exact PCM, including TLS and rejected requests.')


if __name__=='__main__':
    main()
