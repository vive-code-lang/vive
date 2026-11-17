"""Pair FFmpeg's registered ZeroMQ URL with native XPUB/SUB peers."""
import argparse
import os
from pathlib import Path
import shlex
import subprocess
import sys
import tempfile

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parents[2]))
from avformat.protocols.check import capture, observer, verify_callbacks
from avformat.protocols.zmq.build import ROOTS


def executable(target,out,link,cc):
    cfg=dict(line.split('=',1) for line in (target/'ffbuild/config.mak').read_text().splitlines() if '=' in line)
    # Discover the installed libzmq headers selected by the actual native build.
    includes=[x for x in shlex.split(cfg['CFLAGS']) if x.startswith('-I/')]
    return observer(target,out,link,cc,HERE/'peer.c',cflags=includes)


def cli(ffmpeg,peer):
    with subprocess.Popen([peer,'cli'],stdout=subprocess.PIPE,stderr=subprocess.PIPE) as source:
        url=source.stdout.readline().decode().strip()
        assert url.startswith('zmq:tcp://127.0.0.1:'),url
        ret=capture([ffmpeg,'-nostdin','-v','quiet','-probesize','32','-analyzeduration','1',
                     '-f','data','-raw_packet_size','128','-i',url,'-map','0','-frames:d','1',
                     '-c','copy','-f','data','pipe:1'],timeout=6)
        _,err=source.communicate(timeout=6)
        assert source.returncode==0,(source.returncode,err)
    assert ret==(0,bytes((i*17+3)&255 for i in range(128)),b''),(ret[0],len(ret[1]),ret[2])
    return ret


def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('build',type=Path)
    p.add_argument('--cc',default=os.environ.get('CC','clang'));args=p.parse_args();root=args.build.resolve()
    verify_callbacks(root,{'libzmq':ROOTS})
    with tempfile.TemporaryDirectory() as temp:
        both=[]
        for mode in ('stock','vive'):
            path=root/mode;exe=executable(path,Path(temp)/mode,root/'link',args.cc)
            incoming=capture([exe,'input'],timeout=7)
            outgoing=capture([exe,'output'],timeout=7)
            assert incoming[0]==outgoing[0]==0,(incoming,outgoing)
            assert b'open 0 max 19 stream 1' in incoming[1] and incoming[1].count(b'read 4 00070e15')==3 and b'read 0 \n' in incoming[1],incoming
            assert b'cancel -' in incoming[1] and b'timeout -' in incoming[1],incoming
            assert b'delivered 4 0023ff07' in outgoing[1] and b'write 4 too-large -' in outgoing[1],outgoing
            rows=[incoming,outgoing,cli(path/'ffmpeg',exe)]
            for url in ('zmq:missing://unsupported','zmq:tcp://','zmq:'):
                ret=capture([path/'ffmpeg','-v','quiet','-f','data','-i',url,'-map','0','-c','copy','-f','data','pipe:1'],timeout=6)
                assert ret[0]!=0,ret
                rows.append(ret)
            if mode=='vive':
                duplex=capture([exe,'duplex'],timeout=7)
                assert duplex==outgoing,(duplex,outgoing)
            both.append(rows)
        assert both[0]==both[1],(both[0],both[1])
        print('Native ZeroMQ publishers and subscribers matched stock on records, truncation, timeout, interrupt and rejected URLs. FFmpeg copied the selected frame; the checked duplex socket published, received and closed.')
if __name__=='__main__':main()
