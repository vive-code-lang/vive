"""Run SRT callers and listeners against independent libsrt peers."""
import argparse
from contextlib import ExitStack
import errno
import os
from pathlib import Path
from select import select
import socket
import subprocess
import sys
import tempfile
import time

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parents[2]))
from avformat.protocols.rist.check import driver,available_port
from avformat.protocols.rtp.check import line,request,session

PASS='a local transport test'


def endpoint(exe, native, listener, writing, ip, port, encrypted, nonblocking=False):
    role='listen' if listener else 'call'
    direction=('w' if writing else 'r')+('n' if nonblocking else '')
    if native:
        return session(exe,'native',direction,role,ip,str(port),PASS if encrypted else '', '' if listener else 'from-native')
    host=f'[{ip}]' if ':' in ip else ip
    opts='mode='+('listener' if listener else 'caller')+'&latency=30000&timeout=2500000&listen_timeout=3000000'
    opts+='&maxbw=0&oheadbw=30&inputbw=12000000&nakreport=1&pkt_size=1200&linger=0'
    if not listener: opts+='&streamid=cam%2Fwest'
    if encrypted: opts+='&pbkeylen=16&passphrase=a+local+transport+test&enforced_encryption=1'
    return session(exe,'ff',direction,role,f'srt://{host}:{port}?'+opts)


def exchange(exe, ff_writes, ff_listens, encrypted, ip='127.0.0.1', nonblocking=False):
    port=available_port()
    with ExitStack() as stack:
        acceptor=stack.enter_context(endpoint(exe,not ff_listens,True,ff_writes==ff_listens,ip,port,encrypted,
                                              nonblocking and ff_listens and not ff_writes))
        assert line(acceptor)==['listening']
        caller=stack.enter_context(endpoint(exe,ff_listens,False,ff_writes!=ff_listens,ip,port,encrypted,
                                            nonblocking and not ff_listens and not ff_writes))
        client=line(caller); server=line(acceptor)
        assert client[:2]==server[:2]==['open','0'],(client,server)
        assert server[-1]==('from-native' if ff_listens else 'cam/west'),server
        selected=server if ff_listens else client
        if ff_writes: assert selected[2]=='1200',selected
        sender,receiver=(acceptor,caller) if ff_writes==ff_listens else (caller,acceptor)
        if nonblocking:
            assert request(receiver,'r1500')==['read',str(-errno.EAGAIN)]
        packets = [bytes((n+i*53)&255 for i in range(n)) for n in (1,188,417,1177)]
        for pkt in packets:
            assert request(sender,'w'+pkt.hex())==['write',str(len(pkt))]
        for pkt in packets:
            n = len(pkt)
            until=time.monotonic()+3
            while True:
                data=request(receiver,'r1500')
                if data!=['read',str(-errno.EAGAIN)] or time.monotonic()>=until:break
            assert data==['read',str(n),pkt.hex()],(n,ff_writes,ff_listens,encrypted,data)
        if not ff_writes and not nonblocking:
            assert request(receiver,'i')==['interrupt']
            assert request(receiver,'r1500')==['read','-1414092869']
        assert request(sender,'q')==['close','0']
        assert request(receiver,'q')==['close','0']


def failures(exe):
    out=[]
    cases=[('caller','srt://127.0.0.1'),('caller','srt://127.0.0.1:65536'),
           ('caller','srt://127.0.0.1:7777?not_an_option=1'),
           ('caller','srt://127.0.0.1:7777?mode=wrong'),('caller','srt://127.0.0.1:7777?latency=foo'),
           ('caller','srt://127.0.0.1:7777?passphrase=short'),
           ('listen',f'srt://127.0.0.1:{available_port()}?mode=listener&listen_timeout=1000')]
    with socket.socket(socket.AF_INET,socket.SOCK_DGRAM) as occupied:
        occupied.bind(('127.0.0.1',0))
        cases.append(('caller',f'srt://127.0.0.1:{occupied.getsockname()[1]}?mode=rendezvous&connect_timeout=100'))
        for role,uri in cases:
            with session(exe,'ff','r',role,uri) as p:
                event=line(p)
                if event==['listening']:event=line(p)
                assert event[0]=='open' and int(event[1])<0,(uri,event)
                out.append(event[1])
    return out


def rendezvous(exe, local='127.0.0.1', remote='127.0.0.2', native_prefix=()):
    port=available_port()
    with ExitStack() as stack:
        native=stack.enter_context(session(*native_prefix,exe,'native','r','call',local,str(port),'','',remote))
        assert line(native)==['bound']
        uri=f'srt://{remote}:{port}?mode=rendezvous&connect_timeout=2000&timeout=2500000'
        ff=stack.enter_context(session(exe,'ff','w','call',uri))
        assert line(ff)[:2]==['open','0'] and line(native)[:2]==['open','0']
        data=[bytes([i])*n for i,n in enumerate([1,2,188,1316])]
        for pkt in data:
            assert request(ff,'w'+pkt.hex())==['write',str(len(pkt))]
        for pkt in data:
            assert request(native,'r1500')==['read',str(len(pkt)),pkt.hex()]
        assert request(ff,'q')==request(native,'q')==['close','0']


def two_loopback_addresses():
    with socket.socket(socket.AF_INET,socket.SOCK_DGRAM) as s:
        try:
            s.bind(('127.0.0.2',0))
        except OSError as err:
            if err.errno==errno.EADDRNOTAVAIL:
                return False
            raise
        return True


def cli_receive(ffmpeg, exe):
    port=available_port()
    uri=f'srt://127.0.0.1:{port}?mode=listener&latency=30000&listen_timeout=3000000'
    command=[ffmpeg,'-nostdin','-v','error','-probesize','32','-analyzeduration','1','-f','data',
             '-raw_packet_size','188','-i',uri,'-map','0:0','-c','copy','-frames:d','3','-flush_packets','1','-f','data','pipe:1']
    client=subprocess.Popen(command,stdout=subprocess.PIPE,stderr=subprocess.PIPE)
    try:
        with endpoint(exe,True,False,True,'127.0.0.1',port,False) as sender:
            assert line(sender)[:2]==['open','0']
            payloads=[bytes([i])*188 for i in range(1,10)]
            for item in payloads:
                assert request(sender,'w'+item.hex())==['write','188']
            # FFmpeg's input thread can still be reading after the muxer emits its last frame.
            expected = b''.join(payloads[:3])
            received = bytearray()
            while len(received) < len(expected):
                assert select([client.stdout], [], [], 6)[0], (len(received), len(expected))
                part = os.read(client.stdout.fileno(), len(expected) - len(received))
                if not part:
                    break
                received.extend(part)
            assert received == expected, len(received)
            assert request(sender,'q')==['close','0']
            extra, errors = client.communicate(timeout=6)
            assert client.returncode == 0 and not extra, (extra, errors)
    finally:
        if client.poll() is None:client.kill()
        client.wait()


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('build',type=Path)
    args=ap.parse_args()
    histories=[]
    with tempfile.TemporaryDirectory() as tmp:
        for mode in ('stock','vive'):
            exe=driver((args.build/mode).resolve(),HERE/'observe.c',Path(tmp)/mode,'srt')
            for ff_writes in (False,True):
                for ff_listens in (False,True):
                    exchange(exe,ff_writes,ff_listens,ff_writes!=ff_listens)
            exchange(exe,False,False,False,'::1',True)
            histories.append(failures(exe))
            cli_receive((args.build/mode/'ffmpeg').resolve(),exe)
            if mode=='vive' and two_loopback_addresses():
                rendezvous(exe)
                print('Rendezvous peers exchanged four messages on separate local addresses.',flush=True)
            print(f'{mode}: four FFmpeg/native SRT caller and listener directions, encryption, stream IDs, '
                  'IPv6 nonblocking I/O, interrupts, and eight refusal or timeout histories passed.',flush=True)
    assert histories[0]==histories[1],histories


if __name__=='__main__':
    main()
