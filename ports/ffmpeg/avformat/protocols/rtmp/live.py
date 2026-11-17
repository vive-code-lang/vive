"""Play a known FLV audio stream through an FFmpeg RTMP listener."""
from pathlib import Path
import socket
import struct
import subprocess
import time


def sample():
    data=bytearray(b'FLV\x01\x04\x00\x00\x00\x09\0\0\0\0')
    for index in range(15):
        # Little-endian 16-bit mono PCM at 44.1 kHz.
        payload=b'\x3e'+b''.join(struct.pack('<h',(j*233+index*1901)%65536-32768) for j in range(441))
        time=index*10
        data.extend(b'\x08'+len(payload).to_bytes(3,'big')+time.to_bytes(3,'big')+b'\0\0\0\0'+payload+(11+len(payload)).to_bytes(4,'big'))
    return bytes(data)


def exchange(sender,receiver,source,work):
    with socket.socket() as slot:
        slot.bind(('127.0.0.1',0));port=slot.getsockname()[1]
    url=f'rtmp://127.0.0.1:{port}/live/audio'
    server=[receiver,'-v','error','-listen','1','-timeout','8','-f','flv','-i',url,'-map','0:a','-c','copy','-f','data','pipe:1']
    client=[sender,'-v','error','-f','flv','-i',source,'-map','0:a','-c','copy','-f','flv',url]
    with subprocess.Popen(server,stdout=subprocess.PIPE,stderr=subprocess.PIPE) as peer:
        try:
            # Trying a real publisher also avoids taking a listener connection
            # away from single-client RTMP with a separate readiness probe.
            deadline=time.monotonic()+10
            while True:
                result=subprocess.run(client,capture_output=True,timeout=15)
                if result.returncode==0 or b'Connection refused' not in result.stderr:break
                if time.monotonic()>deadline or peer.poll() is not None:break
                time.sleep(.02)
            out,err=peer.communicate(timeout=15)
            if result.returncode!=0 or peer.returncode!=0:
                raise AssertionError((client,result.returncode,result.stderr,peer.returncode,err,len(out)))
            return out
        finally:
            if peer.poll() is None:peer.kill()


def compare(build,work):
    source=work/'audio.flv';source.write_bytes(sample())
    reference=subprocess.run([build/'stock/ffmpeg','-v','error','-f','flv','-i',source,'-map','0:a','-c','copy','-f','data','pipe:1'],capture_output=True,check=True).stdout
    assert len(reference)==15*441*2
    for tx,rx in [('stock','stock'),('vive','stock'),('stock','vive'),('vive','vive')]:
        observed=exchange(build/tx/'ffmpeg',build/rx/'ffmpeg',source,work)
        assert observed==reference,(tx,rx,len(observed),len(reference))
