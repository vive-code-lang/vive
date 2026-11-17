"""Exchange RIST datagrams with librist peers through FFmpeg's registered callbacks."""
import argparse
from contextlib import ExitStack
import errno
from pathlib import Path
import shlex
import socket
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2]))
from avformat.protocols.rtp.check import line, request, session
from upstream.avclient import client_link


def driver(target, source, output, package):
    cmd = client_link(target)
    cmd[cmd.index('-o')+1] = output
    flags = shlex.split(subprocess.check_output(['pkg-config','--cflags',package],text=True))
    cmd[1:1] = ['-I.','-Isrc',*flags,str(source)]
    cmd += shlex.split(subprocess.check_output(['pkg-config','--libs',package],text=True))
    subprocess.run(cmd,cwd=target,check=True)
    return output


def available_port():
    with socket.socket(socket.AF_INET,socket.SOCK_DGRAM) as reservation:
        reservation.bind(('127.0.0.1',0))
        return reservation.getsockname()[1]


def transfer(exe, mode, ff_writes, encrypted, profile=1):
    port = available_port()
    if profile == 0:
        while port % 2 or port == 65535:
            port = available_port()
    suffix = '?buffer=60' + ('&aes-type=128&secret=fixture-passphrase' if encrypted else '')
    listener = f'rist://@127.0.0.1:{port}'+suffix
    caller = f'rist://127.0.0.1:{port}'+suffix
    with ExitStack() as stack:
        receiver = stack.enter_context(session(exe,'native' if ff_writes else 'ff','r',listener,str(profile)))
        assert line(receiver)[1] == '0'
        options = []
        if ff_writes and encrypted:
            caller = caller.split('&aes-type=')[0]
            options = ['encryption=128', 'secret=fixture-passphrase']
        writer = stack.enter_context(session(exe,'ff' if ff_writes else 'native','w',caller,str(profile),*options))
        assert line(writer)[1] == '0'
        assert request(writer if not ff_writes else receiver, 'p') == ['ready','1']
        payloads = [bytes((i + j*13) & 255 for j in range(x)) for i,x in enumerate([1,188,300,1316,55])]
        for data in payloads:
            assert request(writer,'w'+data.hex()) == ['write', str(len(data))]
        for i,data in enumerate(payloads):
            size = 13 if not ff_writes and i == 3 and mode == 'vive' else 1500
            until = time.monotonic()+4
            while True:
                got = request(receiver,'r'+str(size))
                if got[1] != str(-errno.EAGAIN) or time.monotonic() >= until:
                    break
            expected = data[:size]
            assert got == ['read',str(len(expected)),'a5',expected.hex()], (ff_writes,encrypted,i,got)
        for p,native in [(writer,not ff_writes),(receiver,ff_writes)]:
            closed = request(p,'q')
            assert closed[0] == 'close'
            if native or mode == 'vive': assert closed[1] == '0'
            else: assert int(closed[1]) < 0


def cli_receive(ffmpeg, exe):
    port = available_port()
    listener = f'rist://@127.0.0.1:{port}?buffer=50'
    args = [ffmpeg,'-nostdin','-v','error','-probesize','32','-analyzeduration','1','-f','data',
            '-raw_packet_size','188','-i',listener,'-map','0:0','-c','copy','-frames:d','3','-f','data','pipe:1']
    client = subprocess.Popen(args,stdout=subprocess.PIPE,stderr=subprocess.PIPE)
    try:
        with session(exe,'native','w',f'rist://127.0.0.1:{port}?buffer=50','1') as sender:
            assert line(sender)[1] == '0'
            assert request(sender,'p') == ['ready','1']
            packets = [bytes([i])*188 for i in range(1,19)]
            for pkt in packets:
                assert request(sender,'w'+pkt.hex()) == ['write','188']
            out,err = client.communicate(timeout=6)
            assert out == b''.join(packets[:3]),(len(out),err)
            assert request(sender,'q') == ['close','0']
    finally:
        if client.poll() is None:
            client.kill()
        client.wait()


def run():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('build',type=Path)
    args=ap.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        for mode in ['stock','vive']:
            exe = driver((args.build/mode).resolve(), HERE/'observe.c',Path(tmp)/mode,'librist')
            for direction in (False,True):
                for secured in (False,True): transfer(exe,mode,direction,secured)
            transfer(exe, mode, True, False, profile=0)
            for flags,opts in [('rw',[]),('r',['encryption=128']),('w',['encryption=256'])]:
                with session(exe,'ff',flags,'rist://127.0.0.1:22000','1',*opts) as p:
                    assert line(p)[:2] == ['open',str(-errno.EINVAL)]
            cli_receive((args.build/mode/'ffmpeg').resolve(),exe)
            print(f'{mode}: FFmpeg sent and received with independent librist peers, clear and AES-128, '
                  'including packet boundaries and refusal of invalid open options.',flush=True)


if __name__ == '__main__':
    run()
